'use strict';
const { I32, Module } = require('./wasm-asm.cjs');

const P = (k) => Array(k).fill(I32);
const push = (f, x) => { if (typeof x === 'function') x(); else f.get(x); return f; };
const addr = (f, base, idx) => push(f, idx).i32c(2).i32_shl().get(base).i32_add();
const ld = (f, base, idx) => addr(f, base, idx).i32_load();
const st = (f, base, idx, val) => { addr(f, base, idx); push(f, val); f.i32_store(); };
const inc = (f, l, by = 1) => f.get(l).i32c(by).i32_add().set(l);

function whileNot(f, stop, body) {
  f.block().loop();
  stop(); f.br_if(1);
  body();
  f.br(0).end().end();
}

function snake(f, idA, a0, idB, b0, x, y, n, m) {
  whileNot(f, () => {
    f.get(x).get(n).i32_ge_s().get(y).get(m).i32_ge_s().i32_or().if_(I32).i32c(1).else_();
    ld(f, idA, () => f.get(a0).get(x).i32_add()); ld(f, idB, () => f.get(b0).get(y).i32_add()); f.i32_ne();
    f.end();
  }, () => { inc(f, x); inc(f, y); });
}

function addGapDist(mod) {
  const f = mod.func('gap_dist', P(8), [I32]);
  const [idA, a0, a1, idB, b0, b1, vBuf, vCap] = [0, 1, 2, 3, 4, 5, 6, 7];
  const n = f.i32(), m = f.i32(), vo = f.i32(), d = f.i32(), k = f.i32(), x = f.i32(), y = f.i32();
  const differ = (ia, ib) => {
    f.get(a0).get(a1).i32_ge_s().get(b0).get(b1).i32_ge_s().i32_or().if_(I32).i32c(1).else_();
    ld(f, idA, ia); ld(f, idB, ib); f.i32_ne();
    f.end();
  };
  whileNot(f, () => differ(a0, b0), () => { inc(f, a0); inc(f, b0); });
  whileNot(f, () => differ(() => f.get(a1).i32c(1).i32_sub(), () => f.get(b1).i32c(1).i32_sub()),
    () => { inc(f, a1, -1); inc(f, b1, -1); });
  f.get(a1).get(a0).i32_sub().set(n);
  f.get(b1).get(b0).i32_sub().set(m);
  f.get(n).i32_eqz().get(m).i32_eqz().i32_or().if_().get(n).get(m).i32_add().ret().end();
  f.get(n).get(m).i32_add().i32c(1).i32_add().i32c(1).i32_shl().i32c(2).i32_add().get(vCap).i32_gt_u()
    .if_().i32c(-2).ret().end();
  f.get(n).get(m).i32_add().i32c(1).i32_add().i32c(2).i32_shl().get(vBuf).i32_add().set(vo);
  const v = (kd) => f.get(k).i32c(kd).i32_add().i32c(2).i32_shl().get(vo).i32_add();
  f.get(vo).i32c(0).i32_store(4);
  whileNot(f, () => f.get(d).get(n).get(m).i32_add().i32_gt_s(), () => {
    f.i32c(0).get(d).i32_sub().set(k);
    whileNot(f, () => f.get(k).get(d).i32_gt_s(), () => {
      f.i32c(0).get(d).i32_sub().get(k).i32_eq().if_(I32).i32c(1).else_();
      f.get(k).get(d).i32_eq().if_(I32).i32c(0).else_();
      v(-1).i32_load(); v(1).i32_load(); f.i32_lt_s();
      f.end().end();
      f.if_(); v(1).i32_load().set(x); f.else_(); v(-1).i32_load().i32c(1).i32_add().set(x); f.end();
      f.get(x).get(k).i32_sub().set(y);
      snake(f, idA, a0, idB, b0, x, y, n, m);
      v(0).get(x).i32_store();
      f.get(x).get(n).i32_ge_s().get(y).get(m).i32_ge_s().i32_and().if_().get(d).ret().end();
      inc(f, k, 2);
    });
    inc(f, d);
  });
  f.get(n).get(m).i32_add();
  return f;
}

function addMyersSub(mod) {
  const f = mod.func('myers_sub', P(11), [I32]);
  const [idA, a0, a1, idB, b0, b1, dUb, sp, se, snk, snkCap] = Array.from({ length: 11 }, (_, q) => q);
  const L = () => f.i32();
  const N = L(), M = L(), x = L(), y = L(), D = L(), kEnd = L(), delta = L(), maxEdit = L(), start = L(), done = L();
  const los = L(), his = L(), bases = L(), tr = L(), d = L(), rest = L(), lo = L(), hi = L(), base = L(), cells = L();
  const plo = L(), phi = L(), pbase = L(), k = L(), i = L(), rem = L(), add = L(), canA = L(), byDel = L();
  const xEnd = L(), xStart = L(), cnt = L(), tmp = L();

  f.get(a1).get(a0).i32_sub().set(N);
  f.get(b1).get(b0).i32_sub().set(M);
  f.get(N).get(M).i32_add().set(maxEdit);
  f.get(N).get(M).i32_sub().set(delta);
  whileNot(f, () => {
    f.get(x).get(N).i32_ge_s().get(x).get(M).i32_ge_s().i32_or().if_(I32).i32c(1).else_();
    ld(f, idA, () => f.get(a0).get(x).i32_add()); ld(f, idB, () => f.get(b0).get(x).i32_add()); f.i32_ne();
    f.end();
  }, () => inc(f, x));
  f.get(x).set(start);
  const atEnd = () => f.get(x).get(N).i32_ge_s().get(x).get(M).i32_ge_s().i32_and();
  atEnd().if_().i32c(0).set(dUb).end();

  const prevCell = (out, kd) => {
    f.get(k).i32c(kd).i32_add().get(plo).i32_ge_s().get(k).i32c(kd).i32_add().get(phi).i32_le_s().i32_and();
    f.if_(I32);
    ld(f, tr, () => f.get(k).i32c(kd).i32_add().get(plo).i32_sub().i32c(1).i32_shr_s().get(pbase).i32_add());
    f.else_().i32c(-1).end().set(out);
  };
  const decide = () => {
    prevCell(rem, -1);
    prevCell(add, 1);
    f.get(add).i32c(0).i32_ge_s().get(add).get(k).i32_sub().get(M).i32_le_s().i32_and().set(canA);
    f.get(rem).i32c(0).i32_ge_s().get(rem).get(N).i32_lt_s().i32_and()
      .get(canA).i32_eqz().get(rem).i32c(1).i32_add().get(add).i32_ge_s().i32_or().i32_and().set(byDel);
  };
  const loadPrev = () => {
    f.get(d).i32c(1).i32_sub().set(tmp);
    ld(f, los, tmp).set(plo); ld(f, his, tmp).set(phi); ld(f, bases, tmp).set(pbase);
  };
  const clampLo = (val) => { val(); f.tee(tmp).get(lo).i32_gt_s().if_().get(tmp).set(lo).end(); };
  const clampHi = (val) => { val(); f.tee(tmp).get(hi).i32_lt_s().if_().get(tmp).set(hi).end(); };

  f.loop();
  f.get(sp).set(los);
  f.get(dUb).i32c(1).i32_add().i32c(2).i32_shl().tee(tmp).get(los).i32_add().set(his);
  f.get(tmp).get(his).i32_add().set(bases);
  f.get(tmp).i32c(4).i32_add().get(bases).i32_add().set(tr);
  f.get(tr).i32c(4).i32_add().get(se).i32_gt_u().if_().i32c(-2).ret().end();
  f.get(tr).get(start).i32_store();
  f.get(los).i32c(0).i32_store();
  f.get(his).i32c(0).i32_store();
  f.get(bases).i32c(0).i32_store();
  f.get(bases).i32c(1).i32_store(4);
  f.i32c(0).set(done);
  atEnd().i32_eqz().if_();
  f.i32c(1).set(d);
  f.block().loop();
  f.get(d).get(dUb).i32_gt_s().br_if(1);
  f.get(dUb).get(d).i32_sub().set(rest);
  f.i32c(0).get(d).i32_sub().set(lo);
  clampLo(() => f.get(delta).get(rest).i32_sub());
  clampLo(() => f.i32c(0).get(M).i32_sub());
  f.get(d).set(hi);
  clampHi(() => f.get(delta).get(rest).i32_add());
  clampHi(() => f.get(N));
  f.get(lo).get(d).i32_add().i32c(1).i32_and().if_(); inc(f, lo); f.end();
  f.get(hi).get(d).i32_add().i32c(1).i32_and().if_(); inc(f, hi, -1); f.end();
  st(f, los, d, lo);
  st(f, his, d, hi);
  ld(f, bases, d).set(base);
  f.get(hi).get(lo).i32_ge_s().if_(I32).get(hi).get(lo).i32_sub().i32c(1).i32_shr_s().i32c(1).i32_add()
    .else_().i32c(0).end().set(cells);
  f.get(base).get(cells).i32_add().i32c(2).i32_shl().get(tr).i32_add().get(se).i32_gt_u().if_().i32c(-2).ret().end();
  st(f, bases, () => f.get(d).i32c(1).i32_add(), () => f.get(base).get(cells).i32_add());
  loadPrev();
  f.get(lo).set(k);
  f.get(base).set(i);
  f.block().loop();
  f.get(k).get(hi).i32_gt_s().br_if(1);
  f.block();
  decide();
  f.get(byDel).if_().get(rem).i32c(1).i32_add().set(x).else_();
  f.get(canA).if_().get(add).set(x).else_();
  st(f, tr, i, () => f.i32c(-1)); f.br(2);
  f.end().end();
  f.get(x).get(k).i32_sub().set(y);
  snake(f, idA, a0, idB, b0, x, y, N, M);
  st(f, tr, i, x);
  f.get(x).get(N).i32_ge_s().get(y).get(M).i32_ge_s().i32_and().if_();
  f.get(d).set(D); f.get(k).set(kEnd); f.i32c(1).set(done); f.br(5);
  f.end();
  f.end();
  inc(f, k, 2); inc(f, i); f.br(0).end().end();
  inc(f, d); f.br(0).end().end();
  f.get(done).i32_eqz().if_();
  f.get(dUb).get(maxEdit).i32_ge_s().if_().i32c(-3).ret().end();
  f.get(maxEdit).set(dUb); f.get(start).set(x); f.br(2);
  f.end();
  f.end();
  f.end();

  const emitSnake = (xs, ys, len) => {
    f.get(cnt).get(snkCap).i32_ge_s().if_().i32c(-2).ret().end();
    f.get(cnt).i32c(12).i32_mul().get(snk).i32_add().tee(tmp);
    push(f, xs); f.i32_store(0);
    f.get(tmp); push(f, ys); f.i32_store(4);
    f.get(tmp); push(f, len); f.i32_store(8);
    inc(f, cnt);
  };
  f.get(kEnd).set(k);
  f.get(D).set(d);
  whileNot(f, () => f.get(d).i32c(0).i32_le_s(), () => {
    ld(f, tr, () => { ld(f, bases, d); f.get(k); ld(f, los, d); f.i32_sub().i32c(1).i32_shr_s().i32_add(); }).set(xEnd);
    loadPrev();
    decide();
    f.get(rem).i32c(1).i32_add().get(add).get(byDel).select().set(xStart);
    f.get(xEnd).get(xStart).i32_gt_s().if_();
    emitSnake(xStart, () => f.get(xStart).get(k).i32_sub(), () => f.get(xEnd).get(xStart).i32_sub());
    f.end();
    f.get(k).i32c(-1).i32c(1).get(byDel).select().i32_add().set(k);
    inc(f, d, -1);
  });
  f.get(tr).i32_load().i32c(0).i32_gt_s().if_();
  emitSnake(() => f.i32c(0), () => f.i32c(0), () => f.get(tr).i32_load());
  f.end();
  f.get(cnt);
  return f;
}

function addDiffIds(mod, gap, myers) {
  const f = mod.func('diff_ids', P(16), [I32]);
  const [idA, idB, N, M, cntA, cntB, posB, prefix, suffix, n, m, chg, chgCap, sp, se, meta] =
    Array.from({ length: 16 }, (_, q) => q);
  const L = () => f.i32();
  const o = L(), p = L(), nCh = L(), del = L(), ins = L(), kx = L(), ky = L(), kl = L();
  const ai = L(), bj = L(), tails = L(), prev = L(), ca = L(), cb = L(), g = L(), R = L(), free = L();
  const cntL = L(), i = L(), id = L(), len = L(), lo = L(), hi = L(), mid = L(), j = L(), t = L(), c = L();
  const x = L(), y = L(), x0 = L(), y0 = L(), x1 = L(), y1 = L(), U = L(), Lv = L(), r = L(), snk = L(), cap = L(), s = L();

  const keepTo = (xv, yv, lv) => {
    push(f, xv); f.set(kx); push(f, yv); f.set(ky); push(f, lv); f.set(kl);
    f.get(kx).get(o).i32_gt_s().get(ky).get(p).i32_gt_s().i32_or().if_();
    f.get(nCh).get(chgCap).i32_ge_s().if_().i32c(-2).ret().end();
    f.get(nCh).i32c(4).i32_shl().get(chg).i32_add().tee(t);
    f.get(o).i32_store(0);
    f.get(t).get(p).i32_store(4);
    f.get(t).get(kx).get(o).i32_sub().i32_store(8);
    f.get(t).get(ky).get(p).i32_sub().i32_store(12);
    f.get(del).get(kx).i32_add().get(o).i32_sub().set(del);
    f.get(ins).get(ky).i32_add().get(p).i32_sub().set(ins);
    inc(f, nCh);
    f.end();
    f.get(kx).get(kl).i32_add().set(o);
    f.get(ky).get(kl).i32_add().set(p);
  };

  f.get(N).i32_eqz().get(M).i32_eqz().i32_or().if_();
  f.get(N).get(M).i32_or().if_();
  f.get(chgCap).i32c(1).i32_lt_s().if_().i32c(-2).ret().end();
  f.get(chg).get(prefix).i32_store(0);
  f.get(chg).get(prefix).i32_store(4);
  f.get(chg).get(N).i32_store(8);
  f.get(chg).get(M).i32_store(12);
  f.i32c(1).set(nCh);
  f.end();
  f.get(meta).get(N).i32_store(0);
  f.get(meta).get(M).i32_store(4);
  f.get(nCh).ret();
  f.end();

  const slab = (dst, from) => { f.get(from).get(N).i32c(1).i32_add().i32c(2).i32_shl().i32_add().set(dst); };
  f.get(sp).set(ai);
  slab(bj, ai); slab(tails, bj); slab(prev, tails); slab(ca, prev); slab(cb, ca); slab(g, cb); slab(R, g); slab(free, R);
  f.get(free).get(se).i32_gt_u().if_().i32c(-2).ret().end();

  f.i32c(0).set(i);
  whileNot(f, () => f.get(i).get(N).i32_ge_s(), () => {
    ld(f, idA, i).set(id);
    ld(f, cntA, id).i32c(1).i32_eq().if_();
    ld(f, cntB, id).i32c(1).i32_eq().if_();
    st(f, ai, cntL, i);
    st(f, bj, cntL, () => ld(f, posB, id));
    inc(f, cntL);
    f.end().end();
    inc(f, i);
  });

  f.i32c(0).set(t);
  whileNot(f, () => f.get(t).get(cntL).i32_ge_s(), () => {
    ld(f, bj, t).set(j);
    f.i32c(0).set(lo);
    f.get(len).set(hi);
    whileNot(f, () => f.get(lo).get(hi).i32_ge_s(), () => {
      f.get(lo).get(hi).i32_add().i32c(1).i32_shr_s().set(mid);
      ld(f, bj, () => ld(f, tails, mid)).get(j).i32_lt_s().if_();
      f.get(mid).i32c(1).i32_add().set(lo);
      f.else_();
      f.get(mid).set(hi);
      f.end();
    });
    st(f, prev, t, () => {
      f.get(lo).i32c(0).i32_gt_s().if_(I32);
      ld(f, tails, () => f.get(lo).i32c(1).i32_sub());
      f.else_().i32c(-1).end();
    });
    st(f, tails, lo, t);
    f.get(lo).get(len).i32_eq().if_(); inc(f, len); f.end();
    inc(f, t);
  });

  f.get(len).i32c(1).i32_sub().set(c);
  f.get(len).i32c(0).i32_gt_s().if_(I32); ld(f, tails, c); f.else_().i32c(-1).end().set(t);
  whileNot(f, () => f.get(t).i32c(0).i32_lt_s(), () => {
    st(f, ca, c, () => ld(f, ai, t));
    st(f, cb, c, () => ld(f, bj, t));
    ld(f, prev, t).set(t);
    inc(f, c, -1);
  });

  const gapCall = (xe, ye) => {
    f.get(idA).get(x); push(f, xe); f.get(idB).get(y); push(f, ye);
    f.get(free).get(se).get(free).i32_sub().i32c(2).i32_shr_u();
    f.call(gap).tee(r).i32c(0).i32_lt_s().if_().get(r).ret().end();
  };
  f.i32c(0).set(c);
  whileNot(f, () => f.get(c).get(len).i32_ge_s(), () => {
    gapCall(() => ld(f, ca, c), () => ld(f, cb, c));
    st(f, g, c, r);
    ld(f, ca, c).i32c(1).i32_add().set(x);
    ld(f, cb, c).i32c(1).i32_add().set(y);
    inc(f, c);
  });
  gapCall(N, M);
  st(f, g, len, r);

  f.get(len).i32c(0).i32_gt_s().if_();
  f.get(len).i32c(1).i32_sub().set(i);
  st(f, R, i, () => ld(f, g, len));
  whileNot(f, () => f.get(i).i32c(0).i32_le_s(), () => {
    ld(f, R, i).i32c(2).i32_sub().tee(t).i32c(0).i32_lt_s().if_().i32c(0).set(t).end();
    inc(f, i, -1);
    st(f, R, i, () => ld(f, g, () => f.get(i).i32c(1).i32_add()).get(t).i32_add());
  });
  f.end();

  f.get(prefix).i32c(0).i32_gt_s().if_();
  keepTo(() => f.i32c(0), () => f.i32c(0), prefix);
  f.end();

  f.i32c(0).set(c);
  f.loop();
  f.get(U).get(g).get(c).i32c(2).i32_shl().i32_add().i32_load().i32_add().set(U);
  f.block();
  f.get(c).get(len).i32_lt_s().if_();
  ld(f, g, c).i32c(2).i32_sub().set(t);
  f.get(c).i32_eqz().if_();
  f.get(t).set(Lv);
  f.else_();
  f.get(Lv).get(t).i32_add().tee(Lv).get(t).i32_lt_s().if_().get(t).set(Lv).end();
  f.end();
  f.get(Lv).get(R).get(c).i32c(2).i32_shl().i32_add().i32_load().i32_add().i32c(0).i32_ge_s().br_if(1);
  ld(f, ca, c).set(x1);
  ld(f, cb, c).set(y1);
  f.else_();
  f.get(N).set(x1);
  f.get(M).set(y1);
  f.end();
  f.get(U).i32_eqz().if_();
  f.get(x1).get(x0).i32_gt_s().if_();
  keepTo(() => f.get(prefix).get(x0).i32_add(), () => f.get(prefix).get(y0).i32_add(), () => f.get(x1).get(x0).i32_sub());
  f.end();
  f.else_();
  f.get(x1).get(x0).i32_sub().tee(cap).get(y1).get(y0).i32_sub().tee(t).get(cap).get(t).i32_lt_s().select()
    .i32c(1).i32_add().set(cap);
  f.get(free).set(snk);
  f.get(cap).i32c(12).i32_mul().get(snk).i32_add().tee(t).get(se).i32_gt_u().if_().i32c(-2).ret().end();
  f.get(idA).get(x0).get(x1).get(idB).get(y0).get(y1).get(U).get(t).get(se).get(snk).get(cap).call(myers)
    .tee(r).i32c(0).i32_lt_s().if_().get(r).ret().end();
  f.get(r).i32c(1).i32_sub().set(s);
  whileNot(f, () => f.get(s).i32c(0).i32_lt_s(), () => {
    f.get(s).i32c(12).i32_mul().get(snk).i32_add().set(t);
    keepTo(() => f.get(t).i32_load(0).get(prefix).i32_add().get(x0).i32_add(),
      () => f.get(t).i32_load(4).get(prefix).i32_add().get(y0).i32_add(), () => f.get(t).i32_load(8));
    inc(f, s, -1);
  });
  f.end();
  f.get(c).get(len).i32_lt_s().if_();
  keepTo(() => f.get(prefix).get(x1).i32_add(), () => f.get(prefix).get(y1).i32_add(), () => f.i32c(1));
  f.get(x1).i32c(1).i32_add().set(x0);
  f.get(y1).i32c(1).i32_add().set(y0);
  f.end();
  f.i32c(0).set(U);
  f.end();
  inc(f, c);
  f.get(c).get(len).i32_le_s().br_if(0);
  f.end();

  keepTo(() => f.get(n).get(suffix).i32_sub(), () => f.get(m).get(suffix).i32_sub(), suffix);
  f.get(meta).get(del).i32_store(0);
  f.get(meta).get(ins).i32_store(4);
  f.get(nCh);
  return f;
}

function addDiffFns(mod) {
  const gap = addGapDist(mod);
  const myers = addMyersSub(mod);
  const diff = addDiffIds(mod, gap, myers);
  return { gap_dist: gap, myers_sub: myers, diff_ids: diff };
}

module.exports = { addDiffFns, Module };

if (require.main === module) {
  const mod = new Module().importMemory(1);
  require('./wasm-io.cjs').addIoFns(mod);
  addDiffFns(mod);
  const b64 = Buffer.from(mod.bytes()).toString('base64');
  require('fs').writeFileSync(require('path').join(__dirname, 'wasm-bin.cjs'), `module.exports = Buffer.from('${b64}', 'base64');\n`);
}
