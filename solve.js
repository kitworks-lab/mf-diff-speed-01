// Exact drop-in for makefun-diff 1.0.0's diffPatch: the same prefix/suffix trim and the same greedy Myers search with
// make.fun's tie-break (deletion when it reaches at least as far into the old text), run over interned integer line
// ids with flat Int32Array furthest points per (d, k), then backtracked. The search only computes the cells with
// d + |k - (N - M)| <= U, where U is the cost of a valid script (the anchors inside the subproblem, exact gap distances):
// every cell the answer reads has d' + |k' - (N - M)| <= D <= U, and a cell only feeds cells at least as costly by that
// measure, so the skipped cells never change a value the search returns.

const CONTEXT = 3;

let trace = new Int32Array(1 << 16);

function lineCount(parts) {
  const last = parts.length - 1;
  return parts[last] === '' ? last : last + 1;
}

let dist = new Int32Array(1 << 12);

function gapDistance(A, a0, a1, B, b0, b1) {
  while (a0 < a1 && b0 < b1 && A[a0] === B[b0]) {
    a0++;
    b0++;
  }
  while (a0 < a1 && b0 < b1 && A[a1 - 1] === B[b1 - 1]) {
    a1--;
    b1--;
  }
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0 || m === 0) return n + m;
  const off = n + m + 1;
  if (2 * off + 2 > dist.length) dist = new Int32Array(2 * off + 2);
  const v = dist;
  v[off + 1] = 0;
  for (let d = 0; d <= n + m; d++) {
    for (let k = -d; k <= d; k += 2) {
      let x = k === -d || (k !== d && v[off + k - 1] < v[off + k + 1]) ? v[off + k + 1] : v[off + k - 1] + 1;
      let y = x - k;
      while (x < n && y < m && A[a0 + x] === B[b0 + y]) {
        x++;
        y++;
      }
      v[off + k] = x;
      if (x >= n && y >= m) return d;
    }
  }
  return n + m;
}

function anchorChain(A, B, N, M, ids) {
  const cnt = new Int32Array(ids);
  const pos = new Int32Array(ids);
  for (let i = 0; i < N; i++) cnt[A[i]]++;
  for (let j = 0; j < M; j++) {
    const id = B[j];
    if (id >= 0 && cnt[id] === 1) {
      pos[id] = pos[id] === 0 ? j + 1 : -1;
    }
  }
  const ai = [];
  const bj = [];
  for (let i = 0; i < N; i++) {
    const id = A[i];
    if (cnt[id] === 1 && pos[id] > 0) {
      ai.push(i);
      bj.push(pos[id] - 1);
    }
  }
  const L = ai.length;
  const tails = new Int32Array(L + 1);
  const prev = new Int32Array(L);
  let len = 0;
  for (let t = 0; t < L; t++) {
    const j = bj[t];
    let lo = 0;
    let hi = len;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (bj[tails[mid]] < j) lo = mid + 1;
      else hi = mid;
    }
    prev[t] = lo > 0 ? tails[lo - 1] : -1;
    tails[lo] = t;
    if (lo === len) len++;
  }
  const ca = new Int32Array(len);
  const cb = new Int32Array(len);
  for (let t = len > 0 ? tails[len - 1] : -1, c = len - 1; t >= 0; t = prev[t], c--) {
    ca[c] = ai[t];
    cb[c] = bj[t];
  }
  return [ca, cb];
}

// Safe cuts: an optimal script that skips the unique-line anchors p..q pays at least 2 per skipped anchor between
// anchors p-1 and q+1, while the anchor chain pays g_p + ... + g_{q+1} there. When that is less for every block holding
// anchor i, no optimal script skips anchor i, and the search splits there without changing its answer.
function decompose(A, B, N, M, ids) {
  const [ca, cb] = anchorChain(A, B, N, M, ids);
  const K = ca.length;
  const g = new Int32Array(K + 1);
  let x = 0;
  let y = 0;
  for (let c = 0; c < K; c++) {
    g[c] = gapDistance(A, x, ca[c], B, y, cb[c]);
    x = ca[c] + 1;
    y = cb[c] + 1;
  }
  g[K] = gapDistance(A, x, N, B, y, M);
  const safe = new Uint8Array(K);
  if (K > 0) {
    const R = new Int32Array(K);
    R[K - 1] = g[K];
    for (let i = K - 2; i >= 0; i--) R[i] = g[i + 1] + Math.max(0, R[i + 1] - 2);
    let Lv = 0;
    for (let i = 0; i < K; i++) {
      Lv = i === 0 ? g[0] - 2 : Math.max(g[i] - 2, Lv + g[i] - 2);
      if (Lv + R[i] < 0) safe[i] = 1;
    }
  }
  const keeps = [];
  let x0 = 0;
  let y0 = 0;
  let U = 0;
  for (let c = 0; c <= K; c++) {
    U += g[c];
    if (c < K && !safe[c]) continue;
    const x1 = c < K ? ca[c] : N;
    const y1 = c < K ? cb[c] : M;
    if (U === 0) {
      if (x1 > x0) keeps.push(x0, y0, x1 - x0);
    } else {
      const n = x1 - x0;
      const m = y1 - y0;
      const sn = editScript(A.subarray(x0, x1), B.subarray(y0, y1), n, m, U);
      for (let t = sn.length - 3; t >= 0; t -= 3) keeps.push(x0 + sn[t], y0 + sn[t + 1], sn[t + 2]);
    }
    if (c < K) {
      keeps.push(x1, y1, 1);
      x0 = x1 + 1;
      y0 = y1 + 1;
    }
    U = 0;
  }
  return keeps;
}

function editScript(A, B, N, M, ub) {
  let x = 0;
  while (x < N && x < M && A[x] === B[x]) x++;
  trace[0] = x;
  let D = 0;
  let kEnd = 0;
  const delta = N - M;
  let los;
  let his;
  let bases;
  const maxEdit = N + M;
  const start = x;
  let dUb = x >= N && x >= M ? 0 : ub;
  for (;;) {
    los = new Int32Array(dUb + 1);
    his = new Int32Array(dUb + 1);
    bases = new Int32Array(dUb + 2);
    bases[1] = 1;
    if (!(x >= N && x >= M)) {
      let done = false;
      for (let d = 1; d <= dUb && !done; d++) {
        const rest = dUb - d;
        let lo = Math.max(-d, delta - rest, -M);
        let hi = Math.min(d, delta + rest, N);
        if ((lo + d) & 1) lo++;
        if ((hi + d) & 1) hi--;
        los[d] = lo;
        his[d] = hi;
        const base = bases[d];
        const cells = hi >= lo ? ((hi - lo) >> 1) + 1 : 0;
        bases[d + 1] = base + cells;
        if (base + cells > trace.length) {
          const grown = new Int32Array(Math.max(trace.length * 2, base + cells));
          grown.set(trace.subarray(0, base));
          trace = grown;
        }
        const t = trace;
        const plo = los[d - 1];
        const phi = his[d - 1];
        const pbase = bases[d - 1];
        for (let k = lo, i = base; k <= hi; k += 2, i++) {
          const rem = k - 1 >= plo && k - 1 <= phi ? t[pbase + ((k - 1 - plo) >> 1)] : -1;
          const add = k + 1 >= plo && k + 1 <= phi ? t[pbase + ((k + 1 - plo) >> 1)] : -1;
          const canRemove = rem >= 0 && rem < N;
          const canAdd = add >= 0 && add - k <= M;
          if (canRemove && (!canAdd || rem + 1 >= add)) x = rem + 1;
          else if (canAdd) x = add;
          else {
            t[i] = -1;
            continue;
          }
          let y = x - k;
          while (x < N && y < M && A[x] === B[y]) {
            x++;
            y++;
          }
          t[i] = x;
          if (x >= N && y >= M) {
            D = d;
            kEnd = k;
            done = true;
            break;
          }
        }
      }
      if (!done) {
        if (dUb >= maxEdit) throw new Error('makefun-diff: the search ended without reaching both ends');
        dUb = maxEdit;
        x = start;
        continue;
      }
    }
    break;
  }
  const snakes = [];
  let k = kEnd;
  for (let d = D; d > 0; d--) {
    const xEnd = trace[bases[d] + ((k - los[d]) >> 1)];
    const plo = los[d - 1];
    const phi = his[d - 1];
    const pbase = bases[d - 1];
    const rem = k - 1 >= plo && k - 1 <= phi ? trace[pbase + ((k - 1 - plo) >> 1)] : -1;
    const add = k + 1 >= plo && k + 1 <= phi ? trace[pbase + ((k + 1 - plo) >> 1)] : -1;
    const canRemove = rem >= 0 && rem < N;
    const canAdd = add >= 0 && add - k <= M;
    const byDeletion = canRemove && (!canAdd || rem + 1 >= add);
    const xStart = byDeletion ? rem + 1 : add;
    if (xEnd > xStart) snakes.push(xStart, xStart - k, xEnd - xStart);
    k = byDeletion ? k - 1 : k + 1;
  }
  if (trace[0] > 0) snakes.push(0, 0, trace[0]);
  return snakes;
}

function diffPatch(oldText, newText) {
  const pa = oldText.split('\n');
  const pb = newText.split('\n');
  const n = lineCount(pa);
  const m = lineCount(pb);
  const lastA = pa.length - 1;
  const lastB = pb.length - 1;

  let prefix = 0;
  while (prefix < n && prefix < m && pa[prefix] === pb[prefix] && (prefix < lastA) === (prefix < lastB)) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix) {
    const i = n - 1 - suffix;
    const j = m - 1 - suffix;
    if (pa[i] !== pb[j] || (i < lastA) !== (j < lastB)) break;
    suffix++;
  }

  const N = n - prefix - suffix;
  const M = m - prefix - suffix;
  const A = new Int32Array(N);
  const B = new Int32Array(M);
  const ids = new Map();
  let next = 0;
  let bareId = -1;
  for (let i = 0; i < N; i++) {
    const li = prefix + i;
    if (li < lastA) {
      const s = pa[li];
      let id = ids.get(s);
      if (id === undefined) ids.set(s, (id = next++));
      A[i] = id;
    } else A[i] = bareId = next++;
  }
  const bareA = bareId >= 0 ? pa[lastA] : undefined;
  for (let j = 0; j < M; j++) {
    const lj = prefix + j;
    if (lj < lastB) {
      const id = ids.get(pb[lj]);
      B[j] = id === undefined ? -2 : id;
    } else B[j] = bareA === pb[lastB] ? bareId : -3;
  }

  const keeps = decompose(A, B, N, M, next);

  const co = [];
  const cp = [];
  const cd = [];
  const ci = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  const keepTo = (x, y, len) => {
    if (x > o || y > p) {
      co.push(o);
      cp.push(p);
      cd.push(x - o);
      ci.push(y - p);
      deleted += x - o;
      inserted += y - p;
    }
    o = x + len;
    p = y + len;
  };
  if (prefix > 0) keepTo(0, 0, prefix);
  for (let s = 0; s < keeps.length; s += 3) keepTo(prefix + keeps[s], prefix + keeps[s + 1], keeps[s + 2]);
  keepTo(n - suffix, m - suffix, suffix);

  const lineA = (i) => (i < lastA ? pa[i] + '\n' : pa[i] + '\n%\n');
  const lineB = (j) => (j < lastB ? pb[j] + '\n' : pb[j] + '\n%\n');

  const hunkStarts = [];
  for (let c = 0; c < co.length; c++) {
    if (c === 0 || co[c] - (co[c - 1] + cd[c - 1]) > 2 * CONTEXT) hunkStarts.push(c);
  }
  let out = `makefun-diff/1 old=${n} new=${m} hunks=${hunkStarts.length} deleted=${deleted} inserted=${inserted}\n`;
  for (let h = 0; h < hunkStarts.length; h++) {
    const first = hunkStarts[h];
    const lastC = (h + 1 < hunkStarts.length ? hunkStarts[h + 1] : co.length) - 1;
    const oldStart = Math.max(0, co[first] - CONTEXT);
    const newStart = cp[first] - (co[first] - oldStart);
    const after = Math.min(CONTEXT, n - (co[lastC] + cd[lastC]));
    const oldEnd = co[lastC] + cd[lastC] + after;
    const newEnd = cp[lastC] + ci[lastC] + after;
    out += `@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`;
    let at = oldStart;
    for (let c = first; c <= lastC; c++) {
      for (; at < co[c]; at++) out += '=' + lineA(at);
      const de = co[c] + cd[c];
      for (let i = co[c]; i < de; i++) out += '-' + lineA(i);
      const ie = cp[c] + ci[c];
      for (let j = cp[c]; j < ie; j++) out += '+' + lineB(j);
      at = de;
    }
    for (; at < oldEnd; at++) out += '=' + lineA(at);
  }
  return out;
}

function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  return diffPatch(input.old, input.new);
}

module.exports = { diffPatch, run };
