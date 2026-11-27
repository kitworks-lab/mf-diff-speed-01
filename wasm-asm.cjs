'use strict';
const I32 = 0x7f, I64 = 0x7e, V128 = 0x7b, VOID = 0x40;

function u32(n) {
  const out = [];
  n >>>= 0;
  do { let b = n & 0x7f; n >>>= 7; if (n) b |= 0x80; out.push(b); } while (n);
  return out;
}
function s32(n) {
  const out = [];
  n |= 0;
  for (;;) {
    const b = n & 0x7f; n >>= 7;
    if ((n === 0 && !(b & 0x40)) || (n === -1 && (b & 0x40))) { out.push(b); return out; }
    out.push(b | 0x80);
  }
}
function s64(v) {
  let n = BigInt.asIntN(64, BigInt(v));
  const out = [];
  for (;;) {
    const b = Number(n & 0x7fn); n >>= 7n;
    if ((n === 0n && !(b & 0x40)) || (n === -1n && (b & 0x40))) { out.push(b); return out; }
    out.push(b | 0x80);
  }
}
function cat(...parts) {
  const out = [];
  for (const p of parts) for (let i = 0; i < p.length; i++) out.push(p[i]);
  return out;
}
const str = (s) => { const b = Buffer.from(s, 'utf8'); return cat(u32(b.length), b); };
const vec = (items) => cat(u32(items.length), ...items);
const section = (id, bytes) => cat([id], u32(bytes.length), bytes);

class Fn {
  constructor(name, params, results) {
    this.name = name; this.params = params; this.results = results;
    this.locals = []; this.b = [];
  }
  local(t) { this.locals.push(t); return this.params.length + this.locals.length - 1; }
  i32() { return this.local(I32); }
  i64() { return this.local(I64); }
  v128() { return this.local(V128); }
  op(...xs) { for (const x of xs) this.b.push(x); return this; }
  get(i) { return this.op(0x20, ...u32(i)); }
  set(i) { return this.op(0x21, ...u32(i)); }
  tee(i) { return this.op(0x22, ...u32(i)); }
  i32c(n) { return this.op(0x41, ...s32(n)); }
  i64c(n) { return this.op(0x42, ...s64(n)); }
  block(t = VOID) { return this.op(0x02, t); }
  loop(t = VOID) { return this.op(0x03, t); }
  if_(t = VOID) { return this.op(0x04, t); }
  else_() { return this.op(0x05); }
  end() { return this.op(0x0b); }
  br(d) { return this.op(0x0c, ...u32(d)); }
  br_if(d) { return this.op(0x0d, ...u32(d)); }
  ret() { return this.op(0x0f); }
  call(f) { return this.op(0x10, ...u32(typeof f === 'number' ? f : f.index)); }
  mem(code, align, off = 0) { return this.op(code, ...u32(align), ...u32(off)); }
  i32_load(off = 0) { return this.mem(0x28, 2, off); }
  i64_load(off = 0) { return this.mem(0x29, 3, off); }
  i32_load8_u(off = 0) { return this.mem(0x2d, 0, off); }
  i32_store(off = 0) { return this.mem(0x36, 2, off); }
  i64_store(off = 0) { return this.mem(0x37, 3, off); }
  i32_store8(off = 0) { return this.mem(0x3a, 0, off); }
  memory_size() { return this.op(0x3f, 0x00); }
  memory_grow() { return this.op(0x40, 0x00); }
  memory_copy() { return this.op(0xfc, ...u32(10), 0x00, 0x00); }
  memory_fill() { return this.op(0xfc, ...u32(11), 0x00); }
  simd(code, ...rest) { return this.op(0xfd, ...u32(code), ...rest); }
  v128_load(off = 0) { return this.simd(0, ...u32(4), ...u32(off)); }
  v128_store(off = 0) { return this.simd(11, ...u32(4), ...u32(off)); }
  body() {
    const groups = [];
    for (const t of this.locals) {
      const last = groups[groups.length - 1];
      if (last && last[1] === t) last[0]++; else groups.push([1, t]);
    }
    const code = cat(vec(groups.map(([n, t]) => cat(u32(n), [t]))), this.b, [0x0b]);
    return cat(u32(code.length), code);
  }
}

const OPS = {
  drop: 0x1a, select: 0x1b,
  i32_eqz: 0x45, i32_eq: 0x46, i32_ne: 0x47, i32_lt_s: 0x48, i32_lt_u: 0x49, i32_gt_s: 0x4a,
  i32_gt_u: 0x4b, i32_le_s: 0x4c, i32_le_u: 0x4d, i32_ge_s: 0x4e, i32_ge_u: 0x4f,
  i64_eqz: 0x50, i64_eq: 0x51, i64_ne: 0x52, i64_lt_s: 0x53, i64_lt_u: 0x54, i64_gt_s: 0x55,
  i64_gt_u: 0x56, i64_le_s: 0x57, i64_le_u: 0x58, i64_ge_s: 0x59, i64_ge_u: 0x5a,
  i32_clz: 0x67, i32_ctz: 0x68, i32_popcnt: 0x69, i32_add: 0x6a, i32_sub: 0x6b, i32_mul: 0x6c,
  i32_div_s: 0x6d, i32_div_u: 0x6e, i32_rem_s: 0x6f, i32_rem_u: 0x70, i32_and: 0x71, i32_or: 0x72,
  i32_xor: 0x73, i32_shl: 0x74, i32_shr_s: 0x75, i32_shr_u: 0x76, i32_rotl: 0x77, i32_rotr: 0x78,
  i64_clz: 0x79, i64_ctz: 0x7a, i64_popcnt: 0x7b, i64_add: 0x7c, i64_sub: 0x7d, i64_mul: 0x7e,
  i64_div_s: 0x7f, i64_div_u: 0x80, i64_rem_s: 0x81, i64_rem_u: 0x82, i64_and: 0x83, i64_or: 0x84,
  i64_xor: 0x85, i64_shl: 0x86, i64_shr_s: 0x87, i64_shr_u: 0x88,
  i32_wrap_i64: 0xa7, i64_extend_i32_s: 0xac, i64_extend_i32_u: 0xad,
};
for (const [k, v] of Object.entries(OPS)) Fn.prototype[k] = function () { return this.op(v); };
const SIMD = {
  i8x16_splat: 15, i8x16_eq: 35, i8x16_lt_u: 38, v128_not: 77, v128_and: 78, v128_or: 80,
  v128_any_true: 83, i8x16_all_true: 99, i8x16_bitmask: 100,
};
for (const [k, v] of Object.entries(SIMD)) Fn.prototype[k] = function () { return this.simd(v); };

class Module {
  constructor() { this.types = []; this.typeIdx = new Map(); this.fns = []; this.exports = []; this.mem = null; }
  importMemory(min = 1, mod = 'env', name = 'mem') { this.mem = { min, mod, name }; return this; }
  type(params, results) {
    const key = params.join(',') + '>' + results.join(',');
    let i = this.typeIdx.get(key);
    if (i === undefined) {
      i = this.types.length; this.typeIdx.set(key, i);
      this.types.push(cat([0x60], vec(params.map((t) => [t])), vec(results.map((t) => [t]))));
    }
    return i;
  }
  func(name, params = [], results = [], exported = true) {
    const f = new Fn(name, params, results);
    f.index = this.fns.length; f.typeIndex = this.type(params, results);
    this.fns.push(f);
    if (exported) this.exports.push([name, f.index]);
    return f;
  }
  bytes() {
    const out = [[0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00], section(1, vec(this.types))];
    if (this.mem) out.push(section(2, vec([cat(str(this.mem.mod), str(this.mem.name), [0x02, 0x00], u32(this.mem.min))])));
    out.push(section(3, vec(this.fns.map((f) => u32(f.typeIndex)))));
    out.push(section(7, vec(this.exports.map(([n, i]) => cat(str(n), [0x00], u32(i))))));
    out.push(section(10, vec(this.fns.map((f) => f.body()))));
    return Uint8Array.from(cat(...out));
  }
  compile() { return new WebAssembly.Module(this.bytes()); }
}

module.exports = { I32, I64, V128, VOID, u32, s32, s64, str, vec, section, cat, Fn, Module };