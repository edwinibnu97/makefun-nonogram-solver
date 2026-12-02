// Nonogram solver: exact DP propagation + loopy BP (extrinsic messages) + DFS.
// BP-guided batch fixing (as a branch) + most-confident cell branching.
// Deterministic: fixed iteration counts, work-budgeted (no wall clock).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const ITERS = 40, THR = 0.95, CAP = 200000, GLOB = 560000;
let work = 0, limit = CAP, nodes = 0, bpRuns = 0, gWork = 0;

function parse(text) {
  const L = text.trim().split('\n');
  const [W, H] = L[0].split(' ').map(Number);
  const cl = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  return { W, H, rows: L.slice(1, 1 + H).map(cl), cols: L.slice(1 + H, 1 + H + W).map(cl) };
}

const tc = new Map();
function tr(clue) {
  const key = clue.join(',');
  let t = tc.get(key);
  if (t) return t;
  const k = clue.length, B = k ? Math.max(...clue) : 1, S = (k + 1) * (B + 1);
  const id = (j, r) => j * (B + 1) + r;
  const valid = [], ts = new Int32Array(S + 1), tt = [], to = [];
  let c = 0;
  for (let u = 0; u < S; u++) {
    const j = (u / (B + 1)) | 0, r = u % (B + 1);
    ts[u] = c;
    if (j > k || r > (j < k ? clue[j] : 0)) continue;
    valid.push(u);
    if (r === 0) {
      if (j < k) { tt.push(1); to.push(id(j, 1)); c++; tt.push(0); to.push(id(j, 0)); c++; }
      else { tt.push(0); to.push(id(k, 0)); c++; }
    } else if (j < k && r < clue[j]) { tt.push(1); to.push(id(j, r + 1)); c++; }
    else if (j < k && r === clue[j]) { tt.push(0); to.push(id(j + 1, 0)); c++; }
  }
  ts[S] = c;
  t = { S, id, valid: Int32Array.from(valid), ts, tt: Int8Array.from(tt), to: Int32Array.from(to), acc: k > 0 ? [id(k, 0), id(k - 1, clue[k - 1])] : [id(0, 0)] };
  tc.set(key, t);
  return t;
}

let sF = new Float64Array(0), sB = new Float64Array(0);
function scr(n, S) {
  const need = (n + 1) * S;
  if (sF.length < need) { sF = new Float64Array(need * 2 + 1024); sB = new Float64Array(need * 2 + 1024); }
}

function lDP(st, clue) {
  const { S, id, valid, ts, tt, to, acc } = tr(clue);
  const n = st.length;
  scr(n, S);
  const F = sF, B = sB;
  F.fill(0, 0, (n + 1) * S); F[id(0, 0)] = 1;
  for (let i = 0; i < n; i++) {
    const f = st[i] !== 2, e = st[i] !== 1, b = i * S, nb = b + S;
    for (let vi = 0; vi < valid.length; vi++) {
      const u = valid[vi];
      if (!F[b + u]) continue;
      for (let t = ts[u]; t < ts[u + 1]; t++) {
        const ty = tt[t];
        if (ty === 1 ? !f : !e) continue;
        F[nb + to[t]] = 1;
      }
    }
  }
  B.fill(0, 0, (n + 1) * S);
  for (const a of acc) B[n * S + a] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const f = st[i] !== 2, e = st[i] !== 1, b = i * S, nb = b + S;
    for (let vi = 0; vi < valid.length; vi++) {
      const u = valid[vi];
      for (let t = ts[u]; t < ts[u + 1]; t++) {
        const ty = tt[t];
        if (ty === 1 ? !f : !e) continue;
        if (B[nb + to[t]]) { B[b + u] = 1; break; }
      }
    }
  }
  let ok = false;
  for (const a of acc) if (F[n * S + a]) { ok = true; break; }
  const cf = new Uint8Array(n), ce = new Uint8Array(n);
  if (!ok) return { cf, ce, ok: false };
  for (let i = 0; i < n; i++) {
    const f = st[i] !== 2, e = st[i] !== 1, b = i * S, nb = b + S;
    for (let vi = 0; vi < valid.length; vi++) {
      const u = valid[vi];
      if (!F[b + u]) continue;
      for (let t = ts[u]; t < ts[u + 1]; t++) {
        if (!B[nb + to[t]]) continue;
        if (tt[t] === 1) { if (f) cf[i] = 1; } else if (e) ce[i] = 1;
      }
    }
  }
  return { cf, ce, ok: true };
}

function lPost(st, clue, pr) {
  const { S, id, valid, ts, tt, to, acc } = tr(clue);
  const n = st.length;
  scr(n, S);
  const F = sF, B = sB;
  F.fill(0, 0, (n + 1) * S); F[id(0, 0)] = 1;
  for (let i = 0; i < n; i++) {
    const f = st[i] !== 2, e = st[i] !== 1, pf = pr[i], pe = 1 - pf, b = i * S, nb = b + S;
    let sum = 0;
    for (let vi = 0; vi < valid.length; vi++) {
      const u = valid[vi], a = F[b + u];
      if (!a) continue;
      for (let t = ts[u]; t < ts[u + 1]; t++) {
        if (tt[t] === 1) { if (!f) continue; F[nb + to[t]] += a * pf; }
        else { if (!e) continue; F[nb + to[t]] += a * pe; }
      }
    }
    for (let v = 0; v < S; v++) sum += F[nb + v];
    if (sum <= 0) return null;
    const inv = 1 / sum;
    for (let v = 0; v < S; v++) F[nb + v] *= inv;
  }
  B.fill(0, 0, (n + 1) * S);
  for (const a of acc) B[n * S + a] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const f = st[i] !== 2, e = st[i] !== 1, pf = pr[i], pe = 1 - pf, b = i * S, nb = b + S;
    let sum = 0;
    for (let vi = 0; vi < valid.length; vi++) {
      const u = valid[vi];
      let ac = 0;
      for (let t = ts[u]; t < ts[u + 1]; t++) {
        if (tt[t] === 1) { if (!f) continue; ac += pf * B[nb + to[t]]; }
        else { if (!e) continue; ac += pe * B[nb + to[t]]; }
      }
      B[b + u] = ac; sum += ac;
    }
    if (sum <= 0) return null;
    const inv = 1 / sum;
    for (let v = 0; v < S; v++) B[b + v] *= inv;
  }
  const post = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    const f = st[i] !== 2, e = st[i] !== 1, pf = pr[i], pe = 1 - pf, b = i * S, nb = b + S;
    let x = 0, y = 0;
    for (let vi = 0; vi < valid.length; vi++) {
      const u = valid[vi], a = F[b + u];
      if (!a) continue;
      for (let t = ts[u]; t < ts[u + 1]; t++) {
        const bv = B[nb + to[t]];
        if (!bv) continue;
        if (tt[t] === 1) { if (f) x += a * pf * bv; }
        else if (e) y += a * pe * bv;
      }
    }
    post[i] = x + y === 0 ? 0.5 : x / (x + y);
  }
  return post;
}

function line(g, p, idx) {
  if (idx < p.H) {
    const st = new Array(p.W);
    for (let x = 0; x < p.W; x++) st[x] = g[idx * p.W + x];
    return { st, clue: p.rows[idx] };
  }
  const x = idx - p.H, st = new Array(p.H);
  for (let y = 0; y < p.H; y++) st[y] = g[y * p.W + x];
  return { st, clue: p.cols[x] };
}

function prop(g, p) {
  let ch = true;
  while (ch) {
    ch = false;
    for (let y = 0; y < p.H; y++) {
      const { st, clue } = line(g, p, y);
      const { cf, ce, ok } = lDP(st, clue);
      if (!ok) return 'c';
      for (let x = 0; x < p.W; x++) {
        const c = y * p.W + x;
        if (g[c] !== 0) continue;
        if (cf[x] && !ce[x]) { g[c] = 1; ch = true; }
        else if (ce[x] && !cf[x]) { g[c] = 2; ch = true; }
      }
      if (++work > limit) return 'l';
    }
    for (let x = 0; x < p.W; x++) {
      const { st, clue } = line(g, p, p.H + x);
      const { cf, ce, ok } = lDP(st, clue);
      if (!ok) return 'c';
      for (let y = 0; y < p.H; y++) {
        const c = y * p.W + x;
        if (g[c] !== 0) continue;
        if (cf[y] && !ce[y]) { g[c] = 1; ch = true; }
        else if (ce[y] && !cf[y]) { g[c] = 2; ch = true; }
      }
      if (++work > limit) return 'l';
    }
  }
  for (let c = 0; c < g.length; c++) if (g[c] === 0) return 's';
  return 'd';
}

function bel(g, p) {
  bpRuns++;
  const N = p.W * p.H, rM = new Float64Array(N), cM = new Float64Array(N);
  for (let y = 0; y < p.H; y++) {
    const d = p.rows[y].reduce((a, b) => a + b, 0) / p.W;
    for (let x = 0; x < p.W; x++) rM[y * p.W + x] = d;
  }
  for (let x = 0; x < p.W; x++) {
    const d = p.cols[x].reduce((a, b) => a + b, 0) / p.H;
    for (let y = 0; y < p.H; y++) cM[y * p.W + x] = d;
  }
  const cl = (v) => Math.min(0.999999, Math.max(0.000001, v));
  for (let it = 0; it < ITERS; it++) {
    let mc = 0;
    for (let y = 0; y < p.H; y++) {
      const { st, clue } = line(g, p, y);
      let allK = true;
      for (let x = 0; x < p.W; x++) if (st[x] === 0) { allK = false; break; }
      if (allK) continue;
      const pr = new Float64Array(p.W);
      for (let x = 0; x < p.W; x++) {
        const s = st[x];
        pr[x] = s === 1 ? 1 : s === 2 ? 0 : cl(cM[y * p.W + x]);
      }
      const po = lPost(st, clue, pr);
      if (!po) return null;
      for (let x = 0; x < p.W; x++) {
        if (st[x] !== 0) continue;
        const a = po[x] * (1 - pr[x]), b = (1 - po[x]) * pr[x], s = a + b;
        const ex = s === 0 ? 0.5 : a / s;
        const nv = 0.5 * rM[y * p.W + x] + 0.5 * cl(ex);
        const ch = Math.abs(nv - rM[y * p.W + x]); if (ch > mc) mc = ch;
        rM[y * p.W + x] = nv;
      }
      if (++work > limit) return null;
    }
    for (let x = 0; x < p.W; x++) {
      const { st, clue } = line(g, p, p.H + x);
      let allK = true;
      for (let y = 0; y < p.H; y++) if (st[y] === 0) { allK = false; break; }
      if (allK) continue;
      const pr = new Float64Array(p.H);
      for (let y = 0; y < p.H; y++) {
        const s = st[y];
        pr[y] = s === 1 ? 1 : s === 2 ? 0 : cl(rM[y * p.W + x]);
      }
      const po = lPost(st, clue, pr);
      if (!po) return null;
      for (let y = 0; y < p.H; y++) {
        if (st[y] !== 0) continue;
        const a = po[y] * (1 - pr[y]), b = (1 - po[y]) * pr[y], s = a + b;
        const ex = s === 0 ? 0.5 : a / s;
        const nv = 0.5 * cM[y * p.W + x] + 0.5 * cl(ex);
        const ch = Math.abs(nv - cM[y * p.W + x]); if (ch > mc) mc = ch;
        cM[y * p.W + x] = nv;
      }
      if (++work > limit) return null;
    }
    if (mc < 0.001) break;
  }
  const out = new Float64Array(N);
  for (let c = 0; c < N; c++) {
    if (g[c] === 1) { out[c] = 1; continue; }
    if (g[c] === 2) { out[c] = 0; continue; }
    const a = rM[c] * cM[c], b = (1 - rM[c]) * (1 - cM[c]);
    out[c] = a + b === 0 ? 0.5 : a / (a + b);
  }
  return out;
}

function dfs(g, p) {
  nodes++;
  while (true) {
    const r = prop(g, p);
    if (r === 'd') return g;
    if (r !== 's') return null;
    const b = bel(g, p);
    if (!b) return null;
    let bn = 0;
    const g2 = g.slice();
    for (let c = 0; c < g.length; c++) {
      if (g[c] !== 0) continue;
      if (b[c] > THR) { g2[c] = 1; bn++; }
      else if (b[c] < 1 - THR) { g2[c] = 2; bn++; }
    }
    if (bn > 0) {
      const r2 = prop(g2, p);
      if (r2 === 'd') return g2;
      if (r2 === 's') {
        const res = dfs(g2, p);
        if (res) return res;
        if (work > limit) return null;
      }
    }
    let bi = -1, bd = -1, bf = 0;
    for (let c = 0; c < g.length; c++) {
      if (g[c] !== 0) continue;
      const d = Math.abs(b[c] - 0.5);
      if (d > bd) { bd = d; bi = c; bf = b[c]; }
    }
    if (bi < 0) return g;
    for (const v of bf >= 0.5 ? [1, 2] : [2, 1]) {
      const g3 = g.slice(); g3[bi] = v;
      const res = dfs(g3, p);
      if (res) return res;
      if (work > limit) return null;
    }
    return null;
  }
}

function solve(p, lim) {
  work = 0; nodes = 0; bpRuns = 0; limit = lim;
  const g = new Int8Array(p.W * p.H);
  const res = dfs(g, p);
  return { g: res || g, ok: !!res, w: work };
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const p = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const lim = Math.max(1000, Math.min(CAP, GLOB - gWork));
  const { g, ok, w } = solve(p, lim);
  gWork += w;
  mkdirSync(join(O, id), { recursive: true });
  const out = [];
  for (let y = 0; y < p.H; y++) {
    let row = '';
    for (let x = 0; x < p.W; x++) row += g[y * p.W + x] === 1 ? '#' : '.';
    out.push(row);
  }
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
