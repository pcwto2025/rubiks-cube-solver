// Rubik's Cube solver: my own implementation of Herbert Kociemba's two-phase
// algorithm, written from the algorithm's published description. It reads every
// instance under the input directory, solves each with a node-budgeted search
// that keeps the shortest solution it finds, shortens the result with
// move-cancellation rules, and writes the answers. Deterministic: the search
// counts nodes, never the clock, so two runs give byte-identical outputs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube model
// Faces: 0 U, 1 R, 2 F, 3 D, 4 L, 5 B. Corners: 0 URF, 1 UFL, 2 ULB, 3 UBR,
// 4 DFR, 5 DLF, 6 DBL, 7 DRB. Edges: 0 UR, 1 UF, 2 UL, 3 UB, 4 DR, 5 DF,
// 6 DL, 7 DB, 8 FR, 9 FL, 10 BL, 11 BR.
// A face turn is {cp, co, ep, eo}: cp[to] is the cubie that moves into
// position `to`, co[to] the twist added to it; same for the edges.
const FACES = 'URFDLB';
const TURNS = [
  // U
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // R
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // F
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  // D
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // L
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  // B
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Facelet index = 9 * face + (position - 1), positions 1..9 row by row as the
// face is seen from outside. Corner facelets: the U/D facelet first, then the
// two side facelets clockwise around the corner. Edge facelets: the two faces.
const CORNER_FACELETS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELETS = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLORS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLORS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

/** Applies one clockwise quarter turn of `face` to the four cubie arrays. */
function turnOnce(cp, co, ep, eo, face) {
  const t = TURNS[face];
  const ncp = new Array(8);
  const nco = new Array(8);
  for (let i = 0; i < 8; i++) {
    ncp[i] = cp[t.cp[i]];
    nco[i] = (co[t.cp[i]] + t.co[i]) % 3;
  }
  const nep = new Array(12);
  const neo = new Array(12);
  for (let i = 0; i < 12; i++) {
    nep[i] = ep[t.ep[i]];
    neo[i] = (eo[t.ep[i]] + t.eo[i]) % 2;
  }
  for (let i = 0; i < 8; i++) { cp[i] = ncp[i]; co[i] = nco[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = nep[i]; eo[i] = neo[i]; }
}

/** The cube a 54-letter facelet string names, or null when it names none. */
function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let f = 0; f < 6; f++) if (s[9 * f + 4] !== FACES[f]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELETS[i];
    let ori = 0;
    while (ori < 3 && s[fl[ori]] !== 'U' && s[fl[ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c0 = s[fl[ori]];
    const c1 = s[fl[(ori + 1) % 3]];
    const c2 = s[fl[(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const cc = CORNER_COLORS[k];
      if (cc[0] === c0 && cc[1] === c1 && cc[2] === c2) { j = k; break; }
    }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELETS[i];
    const a = s[fl[0]];
    const b = s[fl[1]];
    let j = -1;
    let o = 0;
    for (let k = 0; k < 12; k++) {
      const ec = EDGE_COLORS[k];
      if (ec[0] === a && ec[1] === b) { j = k; break; }
      if (ec[0] === b && ec[1] === a) { j = k; o = 1; break; }
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  const c = { cp, co, ep, eo };
  if (faceletsOf(cp, co, ep, eo) !== s) return null;
  return c;
}

/** The facelet string of a cubie cube (used to check a solution). */
function faceletsOf(cp, co, ep, eo) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) out[9 * f + 4] = FACES[f];
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELETS[i];
    const cc = CORNER_COLORS[cp[i]];
    for (let n = 0; n < 3; n++) out[fl[(n + co[i]) % 3]] = cc[n];
  }
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELETS[i];
    const ec = EDGE_COLORS[ep[i]];
    for (let n = 0; n < 2; n++) out[fl[(n + eo[i]) % 2]] = ec[n];
  }
  return out.join('');
}

function isSolved(cp, co, ep, eo) {
  for (let i = 0; i < 8; i++) if (cp[i] !== i || co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (ep[i] !== i || eo[i] !== 0) return false;
  return true;
}

/** Applies move number m (face * 3 + power: 0 quarter, 1 half, 2 counter). */
function applyMove(cp, co, ep, eo, m) {
  const face = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnOnce(cp, co, ep, eo, face);
}

const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- coordinates
// Kociemba's coordinates: corner twist (2187), edge flip (2048), the slice
// edges FR..BR among the 12 edge slots (11880 = 495 combinations x 24 orders),
// corners URF..DLF among the 8 corner slots (20160), edges UR..DF (20160,
// counted only over the 8 non-slice slots once the cube is in the subgroup),
// edges UR..UL (1320) and UB..DF (1320), whose merge is UR..DF.

function binom(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let r = 1;
  for (let i = 0; i < k; i++) r = (r * (n - i)) / (i + 1);
  return r;
}
function fact(n) {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
}

/**
 * The index of a subset of cubies among the slots: a combination part (which
 * slots hold them) times k! plus a permutation part (their order there).
 * `subset` is the sorted cubie ids, `nPos` the slot count. With `fromEnd`
 * the combination is counted from the far end, which puts the slice edges
 * sitting in the slice at combination 0.
 */
function permGet(perm, subset, nPos, fromEnd) {
  const k = subset.length;
  const inSet = new Uint8Array(nPos);
  for (const s of subset) inSet[s] = 1;
  let a = 0;
  let x = 0;
  const order = [];
  if (fromEnd) {
    for (let j = nPos - 1; j >= 0; j--) {
      if (inSet[perm[j]]) {
        a += binom(nPos - 1 - j, x + 1);
        order[k - 1 - x] = perm[j];
        x++;
      }
    }
  } else {
    for (let j = 0; j < nPos; j++) {
      if (inSet[perm[j]]) {
        a += binom(j, x + 1);
        order[x] = perm[j];
        x++;
      }
    }
  }
  const rest = subset.slice();
  let b = 0;
  for (let i = 0; i < k; i++) {
    const r = rest.indexOf(order[i]);
    b = b * (k - i) + r;
    rest.splice(r, 1);
  }
  return a * fact(k) + b;
}

/** Writes the cubie arrangement of `index` into `perm` (a full permutation). */
function permSet(index, subset, nPos, fromEnd, perm) {
  const k = subset.length;
  const fk = fact(k);
  let b = index % fk;
  let a = (index / fk) | 0;
  const rest = subset.slice();
  const order = new Array(k);
  for (let i = 0; i < k; i++) {
    const f = fact(k - 1 - i);
    const r = (b / f) | 0;
    b -= r * f;
    order[i] = rest[r];
    rest.splice(r, 1);
  }
  // Choose the slots: scan distances from the far end, taking the largest
  // distance whose combinations fit in what is left of a.
  const slots = new Array(k);
  let r = k;
  if (fromEnd) {
    let q = 0;
    for (let d = nPos - 1; d >= 0 && r > 0; d--) {
      const c = binom(d, r);
      if (c <= a) { slots[q++] = nPos - 1 - d; a -= c; r--; }
    }
  } else {
    let p = k - 1;
    for (let j = nPos - 1; j >= 0 && r > 0; j--) {
      const c = binom(j, r);
      if (c <= a) { slots[p--] = j; a -= c; r--; }
    }
  }
  const used = new Uint8Array(nPos);
  for (let i = 0; i < k; i++) { perm[slots[i]] = order[i]; used[slots[i]] = 1; }
  const comp = [];
  for (let c = 0; c < nPos; c++) if (!subset.includes(c)) comp.push(c);
  let ci = 0;
  for (let j = 0; j < nPos; j++) if (!used[j]) perm[j] = comp[ci++];
}

function twistGet(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = v * 3 + co[i];
  return v;
}
function twistSet(v, co) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = v % 3; s += co[i]; v = (v / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
}
function flipGet(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = v * 2 + eo[i];
  return v;
}
function flipSet(v, eo) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; s += eo[i]; v = (v / 2) | 0; }
  eo[11] = (2 - (s % 2)) % 2;
}

/** Corner parity: the inversion count of the corner permutation, mod 2. */
function cornerParity(cp) {
  let s = 0;
  for (let i = 1; i < 8; i++) for (let j = 0; j < i; j++) if (cp[j] > cp[i]) s++;
  return s % 2;
}

// ---------------------------------------------------------------- tables
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495;
const N_SLICE2 = 24;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_URTOUL = 1320;
const N_UBTODF = 1320;

const SLICE_EDGES = [8, 9, 10, 11];
const URF_TO_DLF = [0, 1, 2, 3, 4, 5];
const UR_TO_DF = [0, 1, 2, 3, 4, 5];
const UR_TO_UL = [0, 1, 2];
const UB_TO_DF = [3, 4, 5];

const T = {};

/** A fresh solved cubie state. */
function solvedState() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

/**
 * The move table of a coordinate: for every value and every one of the 18
 * moves, the value after the move. Built by setting the coordinate on a
 * solved cube, turning, and reading it back.
 */
function moveTable(size, setCoord, getCoord) {
  const tab = new Int32Array(size * 18);
  const s = solvedState();
  for (let i = 0; i < size; i++) {
    for (let j = 0; j < 8; j++) { s.cp[j] = j; s.co[j] = 0; }
    for (let j = 0; j < 12; j++) { s.ep[j] = j; s.eo[j] = 0; }
    setCoord(i, s);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        turnOnce(s.cp, s.co, s.ep, s.eo, f);
        tab[i * 18 + f * 3 + p] = getCoord(s);
      }
      turnOnce(s.cp, s.co, s.ep, s.eo, f);
    }
  }
  return tab;
}

/**
 * A pruning table by breadth-first search from the solved value: the fewest
 * moves that reach each value. `next(i, m)` gives the value after move m.
 */
function pruningTable(size, moves, next) {
  const tab = new Uint8Array(size).fill(255);
  tab[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 1;
  queue[0] = 0;
  let done = 1;
  let depth = 0;
  while (done < size) {
    depth++;
    const levelEnd = tail;
    while (head < levelEnd) {
      const i = queue[head++];
      for (let k = 0; k < moves.length; k++) {
        const j = next(i, moves[k]);
        if (j < size && tab[j] === 255) {
          tab[j] = depth;
          queue[tail++] = j;
          done++;
        }
      }
    }
    if (tail === levelEnd) break;
  }
  return tab;
}

/** Builds every table once. */
function buildTables() {
  if (T.ready) return;
  T.twist = moveTable(N_TWIST, (v, s) => twistSet(v, s.co), (s) => twistGet(s.co));
  T.flip = moveTable(N_FLIP, (v, s) => flipSet(v, s.eo), (s) => flipGet(s.eo));
  T.frtobr = moveTable(N_FRTOBR, (v, s) => permSet(v, SLICE_EDGES, 12, true, s.ep), (s) => permGet(s.ep, SLICE_EDGES, 12, true));
  T.urftodlf = moveTable(N_URFTODLF, (v, s) => permSet(v, URF_TO_DLF, 8, false, s.cp), (s) => permGet(s.cp, URF_TO_DLF, 8, false));
  T.urtodf = moveTable(N_URTODF, (v, s) => permSet(v, UR_TO_DF, 12, false, s.ep), (s) => permGet(s.ep, UR_TO_DF, 12, false));
  T.urtoul = moveTable(N_URTOUL, (v, s) => permSet(v, UR_TO_UL, 12, false, s.ep), (s) => permGet(s.ep, UR_TO_UL, 12, false));
  T.ubtodf = moveTable(N_UBTODF, (v, s) => permSet(v, UB_TO_DF, 12, false, s.ep), (s) => permGet(s.ep, UB_TO_DF, 12, false));

  // The slice combination (which slots hold the slice edges) moves on its
  // own: the transition of the combination does not depend on the order.
  T.sliceMove = new Int32Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++) {
    for (let m = 0; m < 18; m++) T.sliceMove[s * 18 + m] = (T.frtobr[s * 24 * 18 + m] / 24) | 0;
  }

  // Merging the two 3-edge coordinates into the 6-edge one: the positions
  // each names must not overlap, and the rest hold edges 6..11 in order.
  T.merge = new Int32Array(336 * 336);
  const a = solvedState();
  const b = solvedState();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      permSet(x, UR_TO_UL, 12, false, a.ep);
      permSet(y, UB_TO_DF, 12, false, b.ep);
      const merged = new Array(12);
      let bad = false;
      for (let i = 0; i < 12; i++) {
        const ea = a.ep[i];
        const eb = b.ep[i];
        if (ea <= 2 && eb >= 3 && eb <= 5) { bad = true; break; }
        merged[i] = ea <= 2 ? ea : (eb >= 3 && eb <= 5 ? eb : -1);
      }
      if (bad) {
        T.merge[x * 336 + y] = -1;
        continue;
      }
      let next = 6;
      for (let i = 0; i < 12; i++) if (merged[i] === -1) merged[i] = next++;
      T.merge[x * 336 + y] = permGet(merged, UR_TO_DF, 12, false);
    }
  }

  const ALL = [];
  for (let m = 0; m < 18; m++) ALL.push(m);
  T.sliceFlip = pruningTable(N_FLIP * N_SLICE, ALL, (i, m) => {
    const slice = i % N_SLICE;
    const flip = (i / N_SLICE) | 0;
    return T.flip[flip * 18 + m] * N_SLICE + T.sliceMove[slice * 18 + m];
  });
  T.sliceTwist = pruningTable(N_TWIST * N_SLICE, ALL, (i, m) => {
    const slice = i % N_SLICE;
    const twist = (i / N_SLICE) | 0;
    return T.twist[twist * 18 + m] * N_SLICE + T.sliceMove[slice * 18 + m];
  });
  // The third pairwise phase-1 table: the fewest moves taking the corner
  // twist and the edge flip jointly to zero. It catches the interaction the
  // other two tables miss (a move fixing the twist can break the flip), so
  // the phase-1 bound is the maximum of all three.
  T.twistFlip = pruningTable(N_TWIST * N_FLIP, ALL, (i, m) => {
    const flip = i % N_FLIP;
    const twist = (i / N_FLIP) | 0;
    return T.twist[twist * 18 + m] * N_FLIP + T.flip[flip * 18 + m];
  });
  // In the subgroup the slice edges sit in the slice, so the slice coordinate
  // is the order alone (0..23) and the full FRtoBR value is that order.
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URTODF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.urtodf[c * 18 + m] * N_SLICE2 + T.frtobr[slice * 18 + m]) * 2 + parityAfter(parity, m);
  });
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFTODLF * 2, MOVES2, (i, m) => {
    const parity = i % 2;
    const slice = ((i / 2) | 0) % N_SLICE2;
    const c = (i / 2 / N_SLICE2) | 0;
    return (T.urftodlf[c * 18 + m] * N_SLICE2 + T.frtobr[slice * 18 + m]) * 2 + parityAfter(parity, m);
  });
  T.ready = true;
}

/** Corner parity after a move: quarter turns flip it, half turns keep it. */
function parityAfter(parity, m) {
  return (m % 3 === 1) ? parity : parity ^ 1;
}

// ---------------------------------------------------------------- the search
/** Phase 2's moves: U, U2, U', R2, F2, D, D2, D', L2, B2. */
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

/**
 * The moves allowed after a move of face `last` (6 = no last move): never the
 * same face twice running, and opposite faces only in the order U D, R L, F B,
 * so the same position is never reached two ways.
 */
const NEXT1 = [];
const NEXT2 = [];
for (let last = 0; last <= 6; last++) {
  const n1 = [];
  for (let f = 0; f < 6; f++) {
    if (last === 6 || (f !== last && f !== last - 3)) {
      for (let p = 0; p < 3; p++) n1.push(f * 3 + p);
    }
  }
  const n2 = [];
  for (const m of MOVES2) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) n2.push(m);
  }
  NEXT1.push(n1);
  NEXT2.push(n2);
}

/** Search nodes spent on one cube: the whole budget, never the clock. */
const NODE_BUDGET = 20000000;
/** The longest solution the search accepts. */
const MAX_LENGTH = 22;

/**
 * The shortest solution of `cube` the search finds within the node budget:
 * phase 1 by iterative deepening into the subgroup, then for each phase-1
 * sequence phase 2 inside the moves left. It keeps the best it finds and
 * spends the whole budget looking for shorter ones. Returns move numbers.
 */
function solveCube(cube) {
  buildTables();
  const { cp, co, ep, eo } = cube;
  const flip0 = flipGet(eo);
  const twist0 = twistGet(co);
  const frtobr0 = permGet(ep, SLICE_EDGES, 12, true);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cp);
  const urftodlf0 = permGet(cp, URF_TO_DLF, 8, false);
  const urtoul0 = permGet(ep, UR_TO_UL, 12, false);
  const ubtodf0 = permGet(ep, UB_TO_DF, 12, false);

  const path = new Int8Array(32);
  let best = null;
  let bestLen = MAX_LENGTH + 1;
  let spent = 0;
  let stop = false;

  // Move-ordering scratch for phase 1: one slot per depth, holding the
  // candidate moves sorted by the child's phase-1 distance. Trying the
  // most distance-reducing moves first finds good solutions earlier, so
  // bestLen tightens sooner and the rest of the search prunes harder.
  const ORD_N = 18;
  const ORD_DEPTHS = MAX_LENGTH + 2;
  const ordD = new Int8Array(ORD_DEPTHS * ORD_N);
  const ordM = new Int8Array(ORD_DEPTHS * ORD_N);
  const ordF = new Int16Array(ORD_DEPTHS * ORD_N);
  const ordT = new Int16Array(ORD_DEPTHS * ORD_N);
  const ordS = new Int16Array(ORD_DEPTHS * ORD_N);

  const dist1 = (flip, twist, slice) => {
    const a = T.sliceFlip[flip * N_SLICE + slice];
    const b = T.sliceTwist[twist * N_SLICE + slice];
    const c = T.twistFlip[twist * N_FLIP + flip];
    return a > b ? (a > c ? a : c) : (b > c ? b : c);
  };
  const dist2 = (urtodf, urftodlf, slice24, parity) => {
    const a = T.sliceURtoDFParity[(urtodf * N_SLICE2 + slice24) * 2 + parity];
    const b = T.sliceURFtoDLFParity[(urftodlf * N_SLICE2 + slice24) * 2 + parity];
    return a > b ? a : b;
  };

  function phase2(depth, togo, urtodf, urftodlf, frtobr, parity, lastFace) {
    if (++spent > NODE_BUDGET) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const moves = NEXT2[lastFace];
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1,
        T.urtodf[urtodf * 18 + m],
        T.urftodlf[urftodlf * 18 + m],
        T.frtobr[frtobr * 18 + m],
        parityAfter(parity, m),
        (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1) {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.urftodlf[urftodlf * 18 + m];
      frtobr = T.frtobr[frtobr * 18 + m];
      parity = parityAfter(parity, m);
      urtoul = T.urtoul[urtoul * 18 + m];
      ubtodf = T.ubtodf[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const lastFace = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, lastFace)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth, togo, flip, twist, slice, lastFace, d) {
    if (++spent > NODE_BUDGET) { stop = true; return; }
    if (togo === 0) {
      if (d === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (d > togo) return;
    const moves = NEXT1[lastFace];
    const base = depth * ORD_N;
    let n = 0;
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const cf = T.flip[flip * 18 + m];
      const ct = T.twist[twist * 18 + m];
      const cs = T.sliceMove[slice * 18 + m];
      const cd = dist1(cf, ct, cs);
      if (cd > togo - 1) continue;
      let j = n;
      while (j > 0 && ordD[base + j - 1] > cd) {
        ordD[base + j] = ordD[base + j - 1];
        ordM[base + j] = ordM[base + j - 1];
        ordF[base + j] = ordF[base + j - 1];
        ordT[base + j] = ordT[base + j - 1];
        ordS[base + j] = ordS[base + j - 1];
        j--;
      }
      ordD[base + j] = cd;
      ordM[base + j] = m;
      ordF[base + j] = cf;
      ordT[base + j] = ct;
      ordS[base + j] = cs;
      n++;
    }
    for (let k = 0; k < n; k++) {
      const m = ordM[base + k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, ordF[base + k], ordT[base + k], ordS[base + k], (m / 3) | 0, ordD[base + k]);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6, dist1(flip0, twist0, slice0));
  return best;
}

// ---------------------------------------------------------------- shortening
/** The face opposite `face`: U D, R L, F B. */
const OPPOSITE = [3, 4, 5, 0, 1, 2];

/**
 * Shortens a move list with the commutation rules: same-face neighbours
 * combine, and a move pair around a move of the opposite face (which commutes
 * with it) combines. Repeats to a fixed point. The result is checked by the
 * caller against the cube.
 */
function shorten(moves) {
  let cur = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    // Same face next to each other: add the powers mod 4.
    for (let i = 0; i + 1 < cur.length; i++) {
      if (((cur[i] / 3) | 0) === ((cur[i + 1] / 3) | 0)) {
        const p = ((cur[i] % 3) + 1 + (cur[i + 1] % 3) + 1) % 4;
        const face = (cur[i] / 3) | 0;
        if (p === 0) cur.splice(i, 2);
        else cur.splice(i, 2, face * 3 + p - 1);
        changed = true;
        break;
      }
    }
    if (changed) continue;
    // A B A' with B on the opposite face: B commutes with A, so the pair
    // around it combines and B stays.
    for (let i = 0; i + 2 < cur.length; i++) {
      const fa = (cur[i] / 3) | 0;
      const fb = (cur[i + 1] / 3) | 0;
      const fc = (cur[i + 2] / 3) | 0;
      if (fa === fc && fb === OPPOSITE[fa]) {
        const p = ((cur[i] % 3) + 1 + (cur[i + 2] % 3) + 1) % 4;
        if (p === 0) cur.splice(i, 3, cur[i + 1]);
        else cur.splice(i, 3, cur[i + 1], fa * 3 + p - 1);
        changed = true;
        break;
      }
    }
  }
  return cur;
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = cubeFromFacelets(text);
  let moves = [];
  if (cube !== null) {
    const found = solveCube(cube);
    if (found !== null) {
      moves = found;
      const short = shorten(moves);
      // Keep the shortened form only if it still solves the cube.
      const test = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
      for (const m of short) applyMove(test.cp, test.co, test.ep, test.eo, m);
      if (isSolved(test.cp, test.co, test.ep, test.eo)) moves = short;
    }
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
