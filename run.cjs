'use strict';
const fs = require('fs');
require('node:v8').setFlagsFromString('--no-incremental-marking --liftoff-only --no-concurrent-recompilation');

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const PAGE = 65536;
const mem = new WebAssembly.Memory({ initial: 104 });
const X = new WebAssembly.Instance(new WebAssembly.Module(require('./wasm-bin.cjs')), { env: { mem } }).exports;
let u8 = new Uint8Array(mem.buffer);
let i32 = new Int32Array(mem.buffer);
const ensure = (bytes) => {
  const need = Math.ceil(bytes / PAGE) - mem.buffer.byteLength / PAGE;
  if (need > 0) {
    mem.grow(need);
    u8 = new Uint8Array(mem.buffer);
    i32 = new Int32Array(mem.buffer);
  }
};
const al = (x) => (x + 15) & ~15;

const MORE = new Error('more input');
const BAD = new Error('fallback');
let fd = -1;
let outFd = -1;
let cap = 3 << 20;
const CHUNK = 512 << 10;
let fill = 0;
let cur = 0;
let eof = false;

function readMore() {
  if (fill < cap && !eof) {
    const got = fs.readSync(fd, u8, fill, Math.min(CHUNK, cap - fill), null);
    if (got === 0) eof = true;
    else fill += got;
  }
}
function refill() {
  if (cur > 0) {
    u8.copyWithin(0, cur, fill);
    fill -= cur;
    cur = 0;
  }
  if (fill === cap) {
    cap *= 2;
    ensure(cap + PAGE);
  }
  readMore();
}
function step(parse) {
  for (;;) {
    try {
      return parse();
    } catch (e) {
      if (e !== MORE) throw e;
      refill();
    }
  }
}

const at = (p) => {
  if (p >= fill) throw eof ? BAD : MORE;
  return u8[p];
};
const ws = (p) => {
  for (;;) {
    const c = at(p);
    if (c === 32 || c === 10 || c === 13 || c === 9) p++;
    else return p;
  }
};
const strEnd = (p) => {
  const e = X.find_json_str_end(p + 1, fill);
  if (e < 0) throw eof ? BAD : MORE;
  return e;
};
const isDelim = (c) => c === 44 || c === 125 || c === 93 || c === 32 || c === 10 || c === 13 || c === 9;

function skipValue(p) {
  let depth = 0;
  for (;;) {
    const c = at(p);
    if (c === 34) p = strEnd(p) + 1;
    else if (c === 123 || c === 91) {
      depth++;
      p++;
    } else if (c === 125 || c === 93) {
      if (--depth < 0) throw BAD;
      p++;
    } else {
      if (depth === 0) {
        if (isDelim(c) || c === 58) throw BAD;
        while (!isDelim(at(p))) p++;
        return p;
      }
      p++;
      continue;
    }
    if (depth === 0) return p;
  }
}

function keyOf(p, e) {
  for (let q = p + 1; q < e; q++) if (u8[q] === 92) return JSON.parse(Buffer.from(mem.buffer, p, e - p + 1).toString());
  return Buffer.from(mem.buffer, p + 1, e - p - 1).toString();
}

function parseObject(p, onKey) {
  p = ws(p + 1);
  if (at(p) === 125) return p + 1;
  for (;;) {
    if (at(p) !== 34) throw BAD;
    const e = strEnd(p);
    const key = keyOf(p, e);
    p = ws(e + 1);
    if (at(p) !== 58) throw BAD;
    p = onKey(key, ws(p + 1));
    p = ws(p);
    const c = at(p);
    if (c === 125) return p + 1;
    if (c !== 44) throw BAD;
    p = ws(p + 1);
  }
}

function parseCase(p) {
  if (at(p) !== 123) throw BAD;
  let input = null;
  const end = parseObject(p, (key, v) => {
    if (key !== 'input') return skipValue(v);
    if (at(v) !== 123) {
      input = null;
      return skipValue(v);
    }
    const spans = { old: null, new: null };
    const r = parseObject(v, (k, q) => {
      if (k !== 'old' && k !== 'new') return skipValue(q);
      if (at(q) !== 34) {
        spans[k] = null;
        return skipValue(q);
      }
      const e = strEnd(q);
      spans[k] = [q + 1, e];
      return e + 1;
    });
    input = spans;
    return r;
  });
  if (input === null || input.old === null || input.new === null) throw BAD;
  return { end, a: input.old, b: input.new };
}

let top = 0;
const take = (bytes) => {
  const p = top;
  top = al(top + bytes);
  ensure(top + 64);
  return p;
};

function tokenize(src, len) {
  let lax = 0;
  for (;;) {
    let r;
    let maxL = Math.min((len >> 1) + 2, (len >> 4) + 1024);
    for (;;) {
      const mark = top;
      const off = take(4 * maxL);
      const lens = take(4 * maxL);
      r = X.tokenize_json(src, len, off, lens, maxL, lax);
      if (r >= 0) return { src, len, n: r >> 1, bare: r & 1, off, lens };
      top = mark;
      if (r !== -2) break;
      maxL = Math.min((len >> 1) + 2, maxL * 2);
    }
    if (r === -3) {
      lax = require('buffer').isUtf8(u8.subarray(src, src + len)) ? 2 : 1;
      continue;
    }
    if (lax === 1) throw BAD;
    const text = JSON.parse('"' + Buffer.from(mem.buffer, src, len).toString() + '"');
    const enc = Buffer.from(JSON.stringify(text).slice(1, -1));
    src = take(enc.length + 16);
    len = enc.length;
    u8.set(enc, src);
    lax = 1;
  }
}

function solveCase(span, sep) {
  top = al(cap + 64);
  ensure(top + PAGE);
  const A = tokenize(span[0], span[1] - span[0]);
  const B = tokenize(span[2], span[3] - span[2]);
  const { n } = A;
  const { n: m } = B;
  let slots = 65536;
  while (slots * 2 < n * 3) slots *= 2;
  const meta = take(64);
  const idA = take(4 * (n + 1));
  const idB = take(4 * (m + 1));
  const cntA = take(4 * (n + 1));
  const posA = take(4 * (n + 1));
  const cntB = take(4 * (n + 1));
  const posB = take(4 * (n + 1));
  const work = top;
  for (;;) {
    top = work;
    const ht = take(8 * slots);
    const r = X.trim_and_intern(A.off, A.lens, n, A.bare, B.off, B.lens, m, B.bare, ht, slots - 1, meta,
      idA, idB, cntA, posA, cntB, posB);
    if (r >= 0) break;
    if (r !== -4) throw BAD;
    slots *= 2;
  }
  top = work;
  const mi = meta >> 2;
  const pre = i32[mi], suf = i32[mi + 1], N = i32[mi + 2], M = i32[mi + 3];
  let chgCap = Math.min(N, M) + 2;
  let scratchBytes = 16 * (N + M + 64) + PAGE;
  let nc;
  let chg;
  let dmeta;
  for (;;) {
    top = work;
    chg = take(16 * chgCap);
    dmeta = take(16);
    const scratch = take(scratchBytes);
    nc = X.diff_ids(idA, idB, N, M, cntA, cntB, posB, pre, suf, n, m, chg, chgCap, scratch, top, dmeta);
    if (nc >= 0) break;
    if (nc !== -2 || scratchBytes > (256 << 20)) throw BAD;
    chgCap *= 2;
    scratchBytes *= 2;
  }
  const deleted = i32[dmeta >> 2], inserted = i32[(dmeta >> 2) + 1];
  u8.copyWithin(meta, chg, chg + 16 * nc);
  chg = meta;
  const outStart = al(meta + 16 * nc);
  let outCap = Math.min(A.len + B.len + 4096, 768 << 10);
  for (;;) {
    top = outStart;
    const out = take(outCap + 1);
    const len = X.emit_patch(A.off, A.lens, n, A.bare, B.off, B.lens, m, B.bare, chg, nc, deleted, inserted, out + 1, outCap);
    if (len >= 0) {
      u8[out] = sep;
      fs.writeSync(outFd, u8, out, len + 1);
      return;
    }
    if (len !== -2) throw BAD;
    outCap *= 2;
  }
}

function streamAll() {
  ensure(cap + PAGE);
  fd = fs.openSync(`${INPUT_DIR}/cases.json`, 'r');
  outFd = fs.openSync(`${OUTPUT_DIR}/answers.json`, 'w');
  readMore();
  cur = step(() => {
    const q = ws(cur);
    if (at(q) !== 91) throw BAD;
    return q + 1;
  });
  let first = true;
  for (;;) {
    const c = step(() => {
      let q = ws(cur);
      if (at(q) === 93) return null;
      if (!first) {
        if (at(q) !== 44) throw BAD;
        q = ws(q + 1);
      }
      return parseCase(q);
    });
    if (c === null) break;
    solveCase([c.a[0], c.a[1], c.b[0], c.b[1]], first ? 91 : 44);
    cur = c.end;
    first = false;
  }
  fs.writeSync(outFd, first ? '[]' : ']');
}

function fallback() {
  const { run } = require('./solve.js');
  const cases = JSON.parse(fs.readFileSync(`${INPUT_DIR}/cases.json`, 'utf8'));
  const answers = [];
  for (const c of cases) answers.push(run(c.input));
  fs.writeFileSync(`${OUTPUT_DIR}/answers.json`, JSON.stringify(answers));
}

try {
  streamAll();
  fs.closeSync(outFd);
  fs.closeSync(fd);
} catch (e) {
  if (e !== BAD) throw e;
  if (outFd >= 0) fs.closeSync(outFd);
  if (fd >= 0) fs.closeSync(fd);
  fallback();
}
