'use strict';
const { I32, I64, Module } = require('./wasm-asm.cjs');

const P = (k) => Array(k).fill(I32);
const push = (f, x) => (typeof x === 'function' ? x() : f.get(x));
const addr = (f, base, idx) => push(f, idx).i32c(2).i32_shl().get(base).i32_add();
const ld = (f, base, idx) => addr(f, base, idx).i32_load();
const inc = (f, l, by = 1) => f.get(l).i32c(by).i32_add().set(l);
const isLast = (f, idx, cnt, bare) => f.get(idx).get(cnt).i32c(1).i32_sub().i32_eq().get(bare).i32_and();

function forRange(f, i, from, end, body) {
  push(f, from); f.set(i);
  f.block().loop();
  f.get(i); push(f, end); f.i32_ge_s().br_if(1);
  body();
  inc(f, i); f.br(0).end().end();
}

function addEqBytes(mod) {
  const f = mod.func('eq_bytes', P(3), [I32]);
  const [p1, p2, len] = [0, 1, 2];
  const step = (width, load, cmp) => {
    f.block().loop();
    f.get(len).i32c(width).i32_lt_u().br_if(1);
    load(p1); load(p2); cmp(); f.if_().i32c(0).ret().end();
    inc(f, p1, width); inc(f, p2, width); inc(f, len, -width);
    f.br(0).end().end();
  };
  step(16, (p) => f.get(p).v128_load(), () => f.i8x16_eq().i8x16_all_true().i32_eqz());
  step(4, (p) => f.get(p).i32_load(), () => f.i32_ne());
  step(1, (p) => f.get(p).i32_load8_u(), () => f.i32_ne());
  f.i32c(1);
  return f;
}

function addHashBytes(mod) {
  const f = mod.func('hash_bytes', P(2), [I32]);
  const [ptr, len] = [0, 1];
  const h = f.i64();
  const K = 0x9e3779b97f4a7c15n, K2 = 0xff51afd7ed558ccdn;
  f.get(len).i64_extend_i32_u().i64c(K).i64_xor().set(h);
  f.block().loop();
  f.get(len).i32c(8).i32_lt_u().br_if(1);
  f.get(h).get(ptr).i64_load().i64_xor().i64c(K).i64_mul().set(h);
  f.get(h).get(h).i64c(29).i64_shr_u().i64_xor().set(h);
  inc(f, ptr, 8); inc(f, len, -8);
  f.br(0).end().end();
  f.get(len).if_();
  f.get(h);
  f.get(len).i32c(4).i32_ge_u().if_(I64);
  f.get(ptr).i32_load().i64_extend_i32_u().i64c(32).i64_shl();
  f.get(ptr).get(len).i32_add().i32c(4).i32_sub().i32_load().i64_extend_i32_u().i64_or();
  f.else_();
  f.get(ptr).i32_load8_u().i64_extend_i32_u().i64c(16).i64_shl();
  f.get(ptr).get(len).i32c(1).i32_shr_u().i32_add().i32_load8_u().i64_extend_i32_u().i64c(8).i64_shl().i64_or();
  f.get(ptr).get(len).i32_add().i32c(1).i32_sub().i32_load8_u().i64_extend_i32_u().i64_or();
  f.end();
  f.i64_xor().i64c(K2).i64_mul().set(h);
  f.end();
  f.get(h).get(h).i64c(32).i64_shr_u().i64_xor().i64c(K2).i64_mul().set(h);
  f.get(h).get(h).i64c(32).i64_shr_u().i64_xor().i32_wrap_i64();
  f.i32c(1).i32_or();
  return f;
}

function addFindStrEnd(mod) {
  const f = mod.func('find_json_str_end', P(2), [I32]);
  const [p, end] = [0, 1];
  const c = f.i32(), mask = f.i32(), vq = f.v128(), vb = f.v128(), v = f.v128();
  f.i32c(0x22).i8x16_splat().set(vq);
  f.i32c(0x5c).i8x16_splat().set(vb);
  f.block().loop();
  f.block().loop();
  f.get(p).i32c(16).i32_add().get(end).i32_gt_u().br_if(1);
  f.get(p).v128_load().tee(v).get(vq).i8x16_eq().get(v).get(vb).i8x16_eq().v128_or().i8x16_bitmask().tee(mask);
  f.if_().get(p).get(mask).i32_ctz().i32_add().set(p).br(2).end();
  inc(f, p, 16); f.br(0).end().end();
  f.block().loop();
  f.get(p).get(end).i32_ge_u().if_().i32c(-1).ret().end();
  f.get(p).i32_load8_u().tee(c).i32c(0x22).i32_eq().get(c).i32c(0x5c).i32_eq().i32_or().br_if(1);
  inc(f, p); f.br(0).end().end();
  f.get(p).i32_load8_u().i32c(0x22).i32_eq().if_().get(p).ret().end();
  f.get(p).i32c(2).i32_add().tee(p).get(end).i32_gt_u().if_().i32c(-1).ret().end();
  f.br(0).end().end();
  f.i32c(-1);
  return f;
}

function addTokenizeJson(mod) {
  const f = mod.func('tokenize_json', P(6), [I32]);
  const [src, slen, offP, lenP, maxL, lax] = [0, 1, 2, 3, 4, 5];
  const p = f.i32(), end = f.i32(), ls = f.i32(), count = f.i32(), mask = f.i32(), b1 = f.i32(), bare = f.i32();
  const vb = f.v128(), vc = f.v128(), v = f.v128();
  const record = (endPos) => {
    f.get(count).get(maxL).i32_ge_s().if_().i32c(-2).ret().end();
    addr(f, offP, count).get(ls).i32_store();
    addr(f, lenP, count); endPos(); f.get(ls).i32_sub().i32_store();
    inc(f, count);
  };
  f.get(src).get(slen).i32_add().set(end);
  f.get(src).tee(p).set(ls);
  f.i32c(0x5c).i8x16_splat().set(vb);
  f.i32c(0x20).i8x16_splat().set(vc);
  f.block().loop();
  f.block().loop();
  f.get(p).i32c(16).i32_add().get(end).i32_gt_u().br_if(1);
  f.get(p).v128_load().set(v);
  f.get(lax).i32_eqz().if_().get(v).i8x16_bitmask().if_().i32c(-3).ret().end().end();
  f.get(v).get(vb).i8x16_eq().get(v).get(vc).i8x16_lt_u().v128_or().i8x16_bitmask().tee(mask);
  f.if_().get(p).get(mask).i32_ctz().i32_add().set(p).br(2).end();
  inc(f, p, 16); f.br(0).end().end();
  f.get(p).get(end).i32_ge_u().br_if(1);
  f.get(p).i32_load8_u().i32c(0x5c).i32_eq().if_();
  f.get(p).i32c(1).i32_add().get(end).i32_ge_u().if_().i32c(-1).ret().end();
  f.get(p).i32_load8_u(1).set(b1);
  inc(f, p, 2);
  f.get(b1).i32c(0x6e).i32_eq().if_();
  record(() => f.get(p));
  f.get(p).set(ls);
  f.else_();
  f.get(b1).i32c(0x72).i32_eq().get(b1).i32c(0x74).i32_eq().i32_or()
    .get(b1).i32c(0x22).i32_eq().i32_or().get(b1).i32c(0x5c).i32_eq().i32_or()
    .i32_eqz().get(lax).i32c(1).i32_and().i32_eqz().i32_and().if_().i32c(-1).ret().end();
  f.end();
  f.br(1).end();
  f.get(p).i32_load8_u().i32c(0x20).i32_lt_u().if_().i32c(-1).ret().end();
  f.get(p).i32_load8_u().i32c(0x80).i32_ge_u().get(lax).i32_eqz().i32_and().if_().i32c(-3).ret().end();
  inc(f, p); f.br(0).end().end();
  f.get(ls).get(end).i32_lt_u().if_();
  record(() => f.get(end));
  f.i32c(1).set(bare);
  f.end();
  f.get(count).i32c(1).i32_shl().get(bare).i32_or();
  return f;
}

function addTrimAndIntern(mod, eq, hash) {
  const f = mod.func('trim_and_intern', P(17), [I32]);
  const [aOff, aLen, n, aBare, bOff, bLen, m, bBare, ht, htMask, meta, idA, idB, cntA, posA, cntB, posB] =
    Array.from({ length: 17 }, (_, k) => k);
  const pre = f.i32(), suf = f.i32(), N = f.i32(), M = f.i32(), i = f.i32(), j = f.i32(), li = f.i32(), lj = f.i32();
  const h = f.i32(), slot = f.i32(), sp = f.i32(), id = f.i32(), nextId = f.i32(), bareId = f.i32(), la = f.i32();
  const hint = f.i32(), hl = f.i32(), sh = f.i32();
  f.get(aBare).i32_eqz().i32_eqz().set(aBare);
  f.get(bBare).i32_eqz().i32_eqz().set(bBare);

  const sameLine = (ia, jb) => {
    ld(f, aLen, ia).tee(la); ld(f, bLen, jb); f.i32_ne().br_if(1);
    isLast(f, ia, n, aBare); isLast(f, jb, m, bBare); f.i32_ne().br_if(1);
    ld(f, aOff, ia); ld(f, bOff, jb); f.get(la).call(eq).i32_eqz().br_if(1);
  };
  f.block().loop();
  f.get(pre).get(n).i32_ge_s().br_if(1);
  f.get(pre).get(m).i32_ge_s().br_if(1);
  sameLine(pre, pre);
  inc(f, pre); f.br(0).end().end();

  f.block().loop();
  f.get(suf).get(n).get(pre).i32_sub().i32_ge_s().br_if(1);
  f.get(suf).get(m).get(pre).i32_sub().i32_ge_s().br_if(1);
  f.get(n).i32c(1).i32_sub().get(suf).i32_sub().set(i);
  f.get(m).i32c(1).i32_sub().get(suf).i32_sub().set(j);
  sameLine(i, j);
  inc(f, suf); f.br(0).end().end();

  f.get(n).get(pre).i32_sub().get(suf).i32_sub().set(N);
  f.get(m).get(pre).i32_sub().get(suf).i32_sub().set(M);
  f.get(meta).get(pre).i32_store(0);
  f.get(meta).get(suf).i32_store(4);
  f.get(meta).get(N).i32_store(8);
  f.get(meta).get(M).i32_store(12);
  f.get(N).get(N).i32c(1).i32_shr_u().i32_add().get(htMask).i32_gt_u().if_().i32c(-4).ret().end();
  f.get(ht).i32c(0).get(htMask).i32c(1).i32_add().i32c(3).i32_shl().memory_fill();

  const slotAddr = () => f.get(slot).i32c(3).i32_shl().get(ht).i32_add().set(sp);
  const nextSlot = () => f.get(slot).i32c(1).i32_add().get(htMask).i32_and().set(slot);
  const slotLine = () => { f.get(pre); ld(f, posA, () => f.get(sp).i32_load(4)); return f.i32_add(); };
  const hashLine = (off, len, idx) => {
    ld(f, off, idx); ld(f, len, idx); f.call(hash).tee(h).get(htMask).i32_and().set(slot);
  };

  f.i32c(-1).set(bareId);
  forRange(f, i, () => f.i32c(0), N, () => {
    f.get(pre).get(i).i32_add().set(li);
    isLast(f, li, n, aBare).if_();
    f.get(nextId).tee(id).set(bareId);
    inc(f, nextId);
    addr(f, cntA, id).i32c(1).i32_store();
    addr(f, posA, id).get(i).i32_store();
    f.else_();
    hashLine(aOff, aLen, li);
    f.block().loop();
    slotAddr();
    f.get(sp).i32_load().tee(sh).i32_eqz().if_();
    f.get(sp).get(h).i32_store(0);
    f.get(sp).get(nextId).tee(id).i32_store(4);
    inc(f, nextId);
    addr(f, cntA, id).i32c(1).i32_store();
    addr(f, posA, id).get(i).i32_store();
    f.br(2).end();
    f.get(sh).get(h).i32_eq().if_();
    ld(f, aLen, slotLine); ld(f, aLen, li); f.i32_eq().if_();
    ld(f, aOff, slotLine); ld(f, aOff, li); ld(f, aLen, li); f.call(eq).if_();
    f.get(sp).i32_load(4).set(id);
    addr(f, cntA, id); ld(f, cntA, id); f.i32c(1).i32_add().i32_store();
    f.br(4).end().end().end();
    nextSlot(); f.br(0).end().end();
    f.end();
    addr(f, idA, i).get(id).i32_store();
  });

  f.get(cntB).i32c(0).get(nextId).i32c(2).i32_shl().memory_fill();

  const found = () => {
    addr(f, cntB, id); ld(f, cntB, id); f.i32c(1).i32_add().i32_store();
    addr(f, posB, id).get(j).i32_store();
  };
  forRange(f, j, () => f.i32c(0), M, () => {
    f.get(pre).get(j).i32_add().set(lj);
    isLast(f, lj, m, bBare).if_();
    f.i32c(-3).set(id);
    f.get(bareId).i32c(0).i32_ge_s().if_();
    ld(f, aLen, () => f.get(n).i32c(1).i32_sub()); ld(f, bLen, lj); f.i32_eq().if_();
    ld(f, aOff, () => f.get(n).i32c(1).i32_sub()); ld(f, bOff, lj); ld(f, bLen, lj); f.call(eq).if_();
    f.get(bareId).set(id);
    addr(f, cntB, id).i32c(1).i32_store();
    addr(f, posB, id).get(j).i32_store();
    f.end().end().end();
    f.else_();
    f.block();
    f.get(hint).get(N).i32_lt_s().if_();
    f.get(pre).get(hint).i32_add().set(hl);
    isLast(f, hl, n, aBare).i32_eqz().if_();
    ld(f, aLen, hl); ld(f, bLen, lj); f.i32_eq().if_();
    ld(f, aOff, hl); ld(f, bOff, lj); ld(f, bLen, lj); f.call(eq).if_();
    ld(f, idA, hint).set(id);
    found();
    inc(f, hint);
    f.br(4).end().end().end().end();
    hashLine(bOff, bLen, lj);
    f.block().loop();
    slotAddr();
    f.get(sp).i32_load().tee(sh).i32_eqz().if_().i32c(-2).set(id).br(2).end();
    f.get(sh).get(h).i32_eq().if_();
    ld(f, aLen, slotLine); ld(f, bLen, lj); f.i32_eq().if_();
    ld(f, aOff, slotLine); ld(f, bOff, lj); ld(f, bLen, lj); f.call(eq).if_();
    f.get(sp).i32_load(4).set(id);
    found();
    ld(f, cntA, id).i32c(1).i32_eq().if_();
    ld(f, posA, id).i32c(1).i32_add().set(hint);
    f.end();
    f.br(4).end().end().end();
    nextSlot(); f.br(0).end().end();
    f.end();
    f.end();
    addr(f, idB, j).get(id).i32_store();
  });

  f.get(meta).get(nextId).i32_store(16);
  f.get(nextId);
  return f;
}

function addWriteU32(mod) {
  const f = mod.func('write_u32', P(2), [I32], false);
  const [ptr, val] = [0, 1];
  const nd = f.i32(), t = f.i32(), e = f.i32();
  f.i32c(1).set(nd);
  f.get(val).set(t);
  f.block().loop();
  f.get(t).i32c(10).i32_lt_u().br_if(1);
  f.get(t).i32c(10).i32_div_u().set(t);
  inc(f, nd); f.br(0).end().end();
  f.get(ptr).get(nd).i32_add().tee(e).set(t);
  f.loop();
  f.get(t).i32c(1).i32_sub().tee(t).get(val).i32c(10).i32_rem_u().i32c(48).i32_add().i32_store8();
  f.get(val).i32c(10).i32_div_u().set(val);
  f.get(t).get(ptr).i32_gt_u().br_if(0);
  f.end();
  f.get(e);
  return f;
}

function addEmitPatch(mod, writeU32) {
  const f = mod.func('emit_patch', P(14), [I32]);
  const [aOff, aLen, n, aBare, bOff, bLen, m, bBare, chg, nCh, deleted, inserted, out, cap] =
    Array.from({ length: 14 }, (_, k) => k);
  const pos = f.i32(), outEnd = f.i32(), hunks = f.i32(), c = f.i32(), first = f.i32(), lastC = f.i32();
  const oldStart = f.i32(), newStart = f.i32(), after = f.i32(), oldEnd = f.i32(), newEnd = f.i32();
  const at = f.i32(), cc = f.i32(), k = f.i32(), kEnd = f.i32(), lp = f.i32(), ll = f.i32();
  f.get(aBare).i32_eqz().i32_eqz().set(aBare);
  f.get(bBare).i32_eqz().i32_eqz().set(bBare);
  f.get(out).get(cap).i32_add().set(outEnd);
  f.get(out).set(pos);

  const field = (idx, fld, back = 0) => {
    push(f, idx); if (back) f.i32c(back).i32_sub();
    f.i32c(4).i32_shl().get(chg).i32_add().i32_load(fld * 4);
  };
  const [CO, CP, CD, CI] = [0, 1, 2, 3];
  const isNewHunk = () => {
    f.get(c).i32_eqz().if_(I32).i32c(1).else_();
    field(c, CO); field(c, CO, 1); field(c, CD, 1); f.i32_add().i32_sub().i32c(6).i32_gt_s();
    f.end();
  };
  const need = (bytes) => {
    f.get(pos); bytes(); f.i32_add().get(outEnd).i32_gt_u().if_().i32c(-2).ret().end();
  };
  const lit = (s) => {
    const b = Buffer.from(s, 'latin1');
    for (let x = 0; x < b.length; x++) f.get(pos).i32c(b[x]).i32_store8(x);
    inc(f, pos, b.length);
  };
  const num = (value) => { f.get(pos); value(); f.call(writeU32).set(pos); };
  const emitLine = (ch, off, len, cnt, bare, idx) => {
    ld(f, len, idx).set(ll);
    ld(f, off, idx).set(lp);
    need(() => f.get(ll).i32c(8).i32_add());
    lit(ch);
    f.get(pos).get(lp).get(ll).memory_copy();
    inc(f, pos); f.get(pos).get(ll).i32_add().i32c(1).i32_sub().set(pos);
    isLast(f, idx, cnt, bare).if_(); lit('\\n%\\n'); f.end();
  };

  forRange(f, c, () => f.i32c(0), nCh, () => { isNewHunk(); f.if_(); inc(f, hunks); f.end(); });

  need(() => f.i32c(128));
  lit('"makefun-diff/1 old='); num(() => f.get(n));
  lit(' new='); num(() => f.get(m));
  lit(' hunks='); num(() => f.get(hunks));
  lit(' deleted='); num(() => f.get(deleted));
  lit(' inserted='); num(() => f.get(inserted));
  lit('\\n');

  f.i32c(0).set(c);
  f.block().loop();
  f.get(c).get(nCh).i32_ge_s().br_if(1);
  f.get(c).set(first);
  inc(f, c);
  f.block().loop();
  f.get(c).get(nCh).i32_ge_s().br_if(1);
  isNewHunk(); f.br_if(1);
  inc(f, c); f.br(0).end().end();
  f.get(c).i32c(1).i32_sub().set(lastC);

  field(first, CO); f.i32c(3).i32_sub().tee(oldStart).i32c(0).i32_lt_s().if_().i32c(0).set(oldStart).end();
  field(first, CP); field(first, CO); f.get(oldStart).i32_sub().i32_sub().set(newStart);
  field(lastC, CO); field(lastC, CD); f.i32_add().set(kEnd);
  f.get(n).get(kEnd).i32_sub().tee(after).i32c(3).i32_gt_s().if_().i32c(3).set(after).end();
  f.get(kEnd).get(after).i32_add().set(oldEnd);
  field(lastC, CP); field(lastC, CI); f.i32_add().get(after).i32_add().set(newEnd);

  need(() => f.i32c(64));
  lit('@ '); num(() => f.get(oldStart).i32c(1).i32_add());
  lit(' '); num(() => f.get(oldEnd).get(oldStart).i32_sub());
  lit(' '); num(() => f.get(newStart).i32c(1).i32_add());
  lit(' '); num(() => f.get(newEnd).get(newStart).i32_sub());
  lit('\\n');

  f.get(oldStart).set(at);
  forRange(f, cc, first, () => f.get(lastC).i32c(1).i32_add(), () => {
    f.block().loop();
    f.get(at); field(cc, CO); f.i32_ge_s().br_if(1);
    emitLine('=', aOff, aLen, n, aBare, at);
    inc(f, at); f.br(0).end().end();
    field(cc, CO); f.set(k);
    field(cc, CO); field(cc, CD); f.i32_add().set(kEnd);
    forRange(f, k, k, kEnd, () => emitLine('-', aOff, aLen, n, aBare, k));
    field(cc, CP); f.set(k);
    field(cc, CP); field(cc, CI); f.i32_add().set(kEnd);
    forRange(f, k, k, kEnd, () => emitLine('+', bOff, bLen, m, bBare, k));
    field(cc, CO); field(cc, CD); f.i32_add().set(at);
  });
  forRange(f, at, at, oldEnd, () => emitLine('=', aOff, aLen, n, aBare, at));
  f.br(0).end().end();

  need(() => f.i32c(1));
  lit('"');
  f.get(pos).get(out).i32_sub();
  return f;
}

function addIoFns(mod) {
  const eq = addEqBytes(mod);
  const hash = addHashBytes(mod);
  const tokenize = addTokenizeJson(mod);
  const strEnd = addFindStrEnd(mod);
  const trim = addTrimAndIntern(mod, eq, hash);
  const writeU32 = addWriteU32(mod);
  const emit = addEmitPatch(mod, writeU32);
  return { eq_bytes: eq, hash_bytes: hash, tokenize_json: tokenize, find_json_str_end: strEnd, trim_and_intern: trim, write_u32: writeU32, emit_patch: emit };
}

module.exports = { addIoFns, Module };