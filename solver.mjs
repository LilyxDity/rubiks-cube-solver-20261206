// Rubik's Cube solver for make.fun's rubiks-cube-solver-01-run-20261206.
//
// Written fresh for this entry. The algorithm is Herbert Kociemba's two-phase
// method (as published by Kociemba and by the cubejs project, MIT); the cube
// model below is derived from 3D geometry in code (facelet positions and
// normals, cubie numbering in Kociemba's order), and the search, tables and
// budget allocation are this entry's own design:
//
//   * Six views of every cube share one best-length bound: the cube, its
//     inverse, and the two whole-cube conjugations that move the UD axis to
//     the RL and FB axes, each also inverted. Every candidate solution is
//     mapped back to the original frame and verified against the original
//     cube before it may become the incumbent.
//   * Phase 1 is a resumable iterative-deepening DFS (explicit stack, so a
//     budget slice can pause and resume mid-tree). Moves are ordered by
//     the child's phase-1 distance. Pruning: phase-1 distance bounds from
//     the sliceFlip, sliceTwist and flipTwist projection tables, an exact
//     (flip, twist, sliceComb) endgame ball of radius 6 (a miss proves
//     the distance exceeds 6), a one-step lookahead on the child bounds,
//     prune-at-push for children that cannot reach the subgroup in time,
//     plus total-length lower bounds from (corners, parity) and
//     (upEdges, dnEdges, parity) projections.
//   * Phase-1 endpoints (G1 states) are collected in small chunks, sorted
//     by their phase-2 lower bound (strengthened by one- and two-step
//     lookahead and by the phase-2 ball below), deduplicated, and only
//     then searched in phase 2, so cheap endpoints tighten the bound
//     first. Phase-2 coordinates are carried incrementally through the
//     phase-1 recursion, so endpoints need no path replay.
//   * Phase 2 is IDA* with next-bound jumping, move ordering by child
//     heuristic, a global transposition memo (proven distance bounds per
//     phase-2 state) shared across endpoints, views and cubes, and an
//     exact endgame ball of radius 7 around the solved state (keyed by
//     state and last face): a hit finishes by greedy descent, a miss
//     proves the distance exceeds 7.
//   * The whole set is solved under one counted-node budget: a first pass
//     gives every cube a solution, a second pass distributes the remaining
//     nodes in rounds weighted by expected score gain. Nothing in the
//     search reads the clock, randomness or the environment: two runs on
//     the same set write identical bytes.
//
// A move is a number 0..17: face * 3 + power, faces U R F D L B, power 0 a
// clockwise quarter turn, 1 a half turn, 2 a counter-clockwise quarter turn
// (half-turn metric). A cube is kept in cubie form: cp/co the 8 corners,
// ep/eo the 12 edges, Kociemba numbering (corners URF UFL ULB UBR DFR DLF
// DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR). The facelet string is
// Kociemba's order, faces U R F D L B, nine facelets each, row by row as the
// face is seen from outside (F at the bottom of U's picture, F at the top of
// D's).

export const FACES = 'URFDLB';
export const faceOf = (m) => (m / 3) | 0;
export const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const INV_POWER = [2, 1, 0];
export function invertMoves(moves) {
  const out = new Array(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    out[i] = ((m / 3) | 0) * 3 + INV_POWER[m % 3];
  }
  return out;
}

// ---------------------------------------------------------------- geometry
//
// Everything about the cube's shape is derived here from coordinates: each
// facelet has a cubie position (x,y,z in -1..1) and an outward normal.
// Face normals: U +y, R +x, F +z, D -y, L -x, B -z.

const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const eqv = (a, b) => a[0] === b[0] && a[1] === b[1] && a[2] === b[2];
function faceOfNormal(n) {
  for (let f = 0; f < 6; f++) if (eqv(FACE_NORMAL[f], n)) return f;
  return -1;
}

// Facelet i (0..53): face f = i/9, n = i%9, row = n/3, col = n%3, read as
// the face is seen from outside (U up for R, F, L, B; F at the bottom of
// U's picture and at the top of D's).
function faceletPN(i) {
  const f = (i / 9) | 0, n = i % 9, r = (n / 3) | 0, c = n % 3;
  if (f === 0) return [[c - 1, 1, r - 1], [0, 1, 0]]; // U
  if (f === 1) return [[1, 1 - r, 1 - c], [1, 0, 0]]; // R
  if (f === 2) return [[c - 1, 1 - r, 1], [0, 0, 1]]; // F
  if (f === 3) return [[c - 1, -1, 1 - r], [0, -1, 0]]; // D
  if (f === 4) return [[-1, 1 - r, c - 1], [-1, 0, 0]]; // L
  return [[1 - c, 1 - r, -1], [0, 0, -1]]; // B
}
const PN = [];
const FIDX = new Map();
for (let i = 0; i < 54; i++) {
  const pn = faceletPN(i);
  PN.push(pn);
  FIDX.set(pn[0].join(',') + '|' + pn[1].join(','), i);
}
const fidx = (p, n) => FIDX.get(p.join(',') + '|' + n.join(','));

// Cubie positions in Kociemba's numbering.
const CORNER_POS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EDGE_POS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];

// A corner's three sticker normals, primary (the U/D one) first, then the
// other two in the cyclic order that makes the triple left-handed
// (det = -1): [yN, a, b] with b = a x yN. Rotations preserve this cyclic
// order, so an orientation is a constant index shift under any turn.
function cornerNormals(p) {
  const yN = [0, p[1], 0], xN = [p[0], 0, 0], zN = [0, 0, p[2]];
  return eqv(cross(xN, yN), zN) ? [yN, xN, zN] : [yN, zN, xN];
}
// An edge's two sticker normals, primary first: the U/D normal for UD
// edges, the F/B normal for slice edges.
function edgeNormals(p) {
  const ns = [];
  for (let a = 0; a < 3; a++) {
    if (p[a] !== 0) {
      const n = [0, 0, 0];
      n[a] = p[a];
      ns.push([a, n]);
    }
  }
  const primAxis = p[1] !== 0 ? 1 : 2;
  const prim = ns.find(([a]) => a === primAxis)[1];
  const other = ns.find(([a]) => a !== primAxis)[1];
  return [prim, other];
}

const CORNER_FACELET = CORNER_POS.map((p) => cornerNormals(p).map((n) => fidx(p, n)));
const EDGE_FACELET = EDGE_POS.map((p) => edgeNormals(p).map((n) => fidx(p, n)));
const CORNER_COLOR = CORNER_POS.map((p) => cornerNormals(p).map((n) => FACES[faceOfNormal(n)]).join(''));
const EDGE_COLOR = EDGE_POS.map((p) => edgeNormals(p).map((n) => FACES[faceOfNormal(n)]).join(''));
const CORNER_BY_COLOR = new Map(CORNER_COLOR.map((c, i) => [c, i]));
const EDGE_BY_COLOR = new Map(EDGE_COLOR.map((c, i) => [c, i]));

// Rotation by -90 degrees about a unit axis u (a clockwise quarter turn
// seen from the tip of u): v' = u(u.v) - u x v. Integer arithmetic.
function rotAbout(u) {
  return (v) => {
    const d = dot(u, v), c = cross(u, v);
    return [u[0] * d - c[0], u[1] * d - c[1], u[2] * d - c[2]];
  };
}

// The six face turns as cubie permutations with orientation deltas,
// derived by rotating the cubies of each layer. BASIC[f].cp[to] is the
// position the cubie now at `to` came from; co[to] is the orientation
// shift added to that cubie (likewise ep/eo for edges).
const BASIC = [];
for (let f = 0; f < 6; f++) {
  const u = FACE_NORMAL[f];
  const rot = rotAbout(u);
  const cp = new Int8Array([0, 1, 2, 3, 4, 5, 6, 7]);
  const co = new Int8Array(8);
  const ep = new Int8Array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
  const eo = new Int8Array(12);
  CORNER_POS.forEach((p, i) => {
    if (dot(p, u) !== 1) return;
    const p2 = rot(p);
    const j = CORNER_POS.findIndex((q) => eqv(q, p2));
    cp[j] = i;
    const n0r = rot(cornerNormals(p)[0]);
    co[j] = cornerNormals(p2).findIndex((n) => eqv(n, n0r));
  });
  EDGE_POS.forEach((p, i) => {
    if (dot(p, u) !== 1) return;
    const p2 = rot(p);
    const j = EDGE_POS.findIndex((q) => eqv(q, p2));
    ep[j] = i;
    const n0r = rot(edgeNormals(p)[0]);
    eo[j] = edgeNormals(p2).findIndex((n) => eqv(n, n0r));
  });
  BASIC.push({ cp, co, ep, eo });
}

// ---------------------------------------------------------------- the cube

export class Cube {
  constructor() {
    this.cp = new Int8Array([0, 1, 2, 3, 4, 5, 6, 7]);
    this.co = new Int8Array(8);
    this.ep = new Int8Array([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
    this.eo = new Int8Array(12);
    // Scratch buffers: a turn writes into the spare set and swaps, so
    // turning allocates nothing.
    this.cp2 = new Int8Array(8);
    this.co2 = new Int8Array(8);
    this.ep2 = new Int8Array(12);
    this.eo2 = new Int8Array(12);
  }

  clone() {
    const c = new Cube();
    c.cp.set(this.cp);
    c.co.set(this.co);
    c.ep.set(this.ep);
    c.eo.set(this.eo);
    return c;
  }

  // This cube times the quarter turn of face f.
  turnFace(f) {
    const m = BASIC[f];
    const cp = this.cp, co = this.co, ep = this.ep, eo = this.eo;
    const cp2 = this.cp2, co2 = this.co2, ep2 = this.ep2, eo2 = this.eo2;
    for (let to = 0; to < 8; to++) {
      const from = m.cp[to];
      cp2[to] = cp[from];
      co2[to] = (co[from] + m.co[to]) % 3;
    }
    for (let to = 0; to < 12; to++) {
      const from = m.ep[to];
      ep2[to] = ep[from];
      eo2[to] = (eo[from] + m.eo[to]) & 1;
    }
    this.cp = cp2; this.co = co2; this.ep = ep2; this.eo = eo2;
    this.cp2 = cp; this.co2 = co; this.ep2 = ep; this.eo2 = eo;
    return this;
  }

  // Applies move number m (face * 3 + power).
  turn(m) {
    const f = (m / 3) | 0;
    for (let k = 0; k <= m % 3; k++) this.turnFace(f);
    return this;
  }

  apply(moves) {
    for (const m of moves) this.turn(m);
    return this;
  }

  isSolved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }

  // A cube is solvable iff corner and edge permutation parities agree, the
  // corner twists sum to 0 mod 3 and the edge flips sum to 0 mod 2.
  isSolvable() {
    let cpPar = 0, epPar = 0, coSum = 0, eoSum = 0;
    for (let i = 0; i < 8; i++) {
      coSum += this.co[i];
      for (let j = i + 1; j < 8; j++) if (this.cp[j] < this.cp[i]) cpPar++;
    }
    for (let i = 0; i < 12; i++) {
      eoSum += this.eo[i];
      for (let j = i + 1; j < 12; j++) if (this.ep[j] < this.ep[i]) epPar++;
    }
    return coSum % 3 === 0 && eoSum % 2 === 0 && (cpPar & 1) === (epPar & 1);
  }

  // The group inverse: the cube whose solution is this cube's scramble.
  inverse() {
    const c = new Cube();
    for (let i = 0; i < 8; i++) {
      c.cp[this.cp[i]] = i;
      c.co[this.cp[i]] = (3 - this.co[i]) % 3;
    }
    for (let i = 0; i < 12; i++) {
      c.ep[this.ep[i]] = i;
      c.eo[this.ep[i]] = this.eo[i];
    }
    return c;
  }

  toFacelets() {
    const out = new Array(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++)
      for (let n = 0; n < 3; n++)
        out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++)
      for (let n = 0; n < 2; n++)
        out[EDGE_FACELET[i][(n + this.eo[i]) & 1]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }

  // The cube a facelet string names, or null when it names none a cube can
  // be in (bad centres, unknown or repeated cubies, inconsistent stickers).
  static fromFacelets(s) {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const key = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_BY_COLOR.get(key);
      if (j === undefined || seenC.has(j)) return null;
      seenC.add(j);
      c.cp[i] = j;
      c.co[i] = ori;
    }
    const seenE = new Set();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
      let j = EDGE_BY_COLOR.get(a + b), o = 0;
      if (j === undefined) {
        j = EDGE_BY_COLOR.get(b + a);
        o = 1;
      }
      if (j === undefined || seenE.has(j)) return null;
      seenE.add(j);
      c.ep[i] = j;
      c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

// ------------------------------------------------------- views (rotations)
//
// A view conjugates the cube by a whole-cube rotation rho: rotate every
// facelet's position and normal by rho and rename each colour by rho, so
// the centres come back to themselves. The conjugated cube's phase-1
// subgroup is the original cube's subgroup about the rotated axis. A
// solution move (face f, power p) of the conjugated cube is the move
// (rho^-1(f), p) of the original.

export const RHO_RL = (v) => [v[1], -v[0], v[2]]; // UD axis -> RL axis
export const RHO_FB = (v) => [v[0], -v[2], v[1]]; // UD axis -> FB axis

export function rhoFaceMap(rho) {
  // original face -> view face
  const map = new Int8Array(6);
  for (let f = 0; f < 6; f++) map[f] = faceOfNormal(rho(FACE_NORMAL[f]));
  return map;
}

export function conjugateCube(cube, rho) {
  const s = cube.toFacelets();
  const fwd = rhoFaceMap(rho);
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const [p, n] = PN[i];
    out[fidx(rho(p), rho(n))] = FACES[fwd[FACES.indexOf(s[i])]];
  }
  return Cube.fromFacelets(out.join(''));
}

function makeViews(cube) {
  const views = [];
  for (const rho of [null, RHO_RL, RHO_FB]) {
    const c = rho === null ? cube : conjugateCube(cube, rho);
    const back = rho === null ? null : (() => {
      const fwd = rhoFaceMap(rho);
      const inv = new Int8Array(6);
      for (let f = 0; f < 6; f++) inv[fwd[f]] = f;
      return inv;
    })();
    views.push({ cube: c, back, inv: false });
    views.push({ cube: c.inverse(), back, inv: true });
  }
  return views;
}

function mapBack(view, moves) {
  let ms = moves;
  if (view.inv) ms = invertMoves(ms);
  if (view.back !== null) ms = ms.map((m) => view.back[faceOf(m)] * 3 + (m % 3));
  return ms;
}

// ------------------------------------------------------------- coordinates
//
// The search works on small integer coordinates (Kociemba's), each with a
// set/get pair on a Cube and a move table built once from them:
//
//   twist    0..2186   corner orientations (first 7 corners, base 3)
//   flip     0..2047   edge orientations (first 11 edges, base 2)
//   slice    0..11879  slice edges FR FL BL BR: which 4 of the 12 edge
//                      positions they occupy (495 combinations, ranked so
//                      the solved cube reads 0) times their order (24)
//   corners  0..20159  corners URF..DLF: which 6 of the 8 corner positions
//                      they occupy (28) times their order (720)
//   udEdges  0..20159  edges UR..DF inside the phase-1 subgroup: which 6 of
//                      the 8 UD edge positions (28) times their order (720);
//                      reached from upEdges/dnEdges through the merge table
//   upEdges  0..1319   edges UR UF UL among the 12 edge positions (220 x 6)
//   dnEdges  0..1319   edges UB DR DF likewise (solved reads 114)
//
// Combination ranks use the combinadic (rank = sum of C(pos[i], i+1) over
// sorted positions); permutation ranks use the Lehmer code.

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  for (let k = 0; k <= n; k++) CNK[n][k] = k === 0 || k === n ? 1 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}

function combRank(pos, k) {
  let r = 0;
  for (let i = 0; i < k; i++) r += CNK[pos[i]][i + 1];
  return r;
}

function combUnrank(rank, k) {
  const pos = new Array(k);
  for (let i = k - 1; i >= 0; i--) {
    let p = i;
    while (CNK[p + 1][i + 1] <= rank) p++;
    pos[i] = p;
    rank -= CNK[p][i + 1];
  }
  return pos;
}

function permRank(arr, k) {
  let r = 0;
  for (let i = 0; i < k; i++) {
    let c = 0;
    for (let j = i + 1; j < k; j++) if (arr[j] < arr[i]) c++;
    r += c * FACT[k - 1 - i];
  }
  return r;
}

function permUnrank(rank, k) {
  const used = new Array(k).fill(false);
  const out = new Array(k);
  for (let i = 0; i < k; i++) {
    let idx = (rank / FACT[k - 1 - i]) | 0;
    rank -= idx * FACT[k - 1 - i];
    for (let v = 0; v < k; v++) {
      if (!used[v]) {
        if (idx === 0) {
          out[i] = v;
          used[v] = true;
          break;
        }
        idx--;
      }
    }
  }
  return out;
}

const _pos = new Int8Array(12);
const _vals = new Int8Array(12);

function getTwist(c) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + c.co[i];
  return v;
}
function setTwist(c, v) {
  let s = 0;
  for (let i = 6; i >= 0; i--) {
    c.co[i] = v % 3;
    v = (v / 3) | 0;
    s += c.co[i];
  }
  c.co[7] = (3 - (s % 3)) % 3;
}

function getFlip(c) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i];
  return v;
}
function setFlip(c, v) {
  let s = 0;
  for (let i = 10; i >= 0; i--) {
    c.eo[i] = v % 2;
    v = (v / 2) | 0;
    s += c.eo[i];
  }
  c.eo[11] = s % 2;
}

function getSlice(c) {
  let k = 0;
  for (let i = 0; i < 12; i++)
    if (c.ep[i] >= 8) {
      _pos[k] = i;
      _vals[k] = c.ep[i] - 8;
      k++;
    }
  return (494 - combRank(_pos, 4)) * 24 + permRank(_vals, 4);
}
function setSlice(c, v) {
  const pos = combUnrank(494 - ((v / 24) | 0), 4);
  const order = permUnrank(v % 24, 4);
  let u = 0;
  for (let i = 0; i < 12; i++) {
    const at = pos.indexOf(i);
    c.ep[i] = at >= 0 ? 8 + order[at] : u++;
  }
}

function getCorners(c) {
  let k = 0;
  for (let i = 0; i < 8; i++)
    if (c.cp[i] < 6) {
      _pos[k] = i;
      _vals[k] = c.cp[i];
      k++;
    }
  return combRank(_pos, 6) * 720 + permRank(_vals, 6);
}
function setCorners(c, v) {
  const pos = combUnrank((v / 720) | 0, 6);
  const order = permUnrank(v % 720, 6);
  let u = 6;
  for (let i = 0; i < 8; i++) {
    const at = pos.indexOf(i);
    c.cp[i] = at >= 0 ? order[at] : u++;
  }
}

// Only meaningful inside the phase-1 subgroup, where edges UR..DF sit in
// the 8 UD positions (indices 0..7).
function getUdEdges(c) {
  let k = 0;
  for (let i = 0; i < 8; i++)
    if (c.ep[i] < 6) {
      _pos[k] = i;
      _vals[k] = c.ep[i];
      k++;
    }
  return combRank(_pos, 6) * 720 + permRank(_vals, 6);
}
function setUdEdges(c, v) {
  const pos = combUnrank((v / 720) | 0, 6);
  const order = permUnrank(v % 720, 6);
  let u = 6;
  for (let i = 0; i < 12; i++) {
    if (i < 8) {
      const at = pos.indexOf(i);
      c.ep[i] = at >= 0 ? order[at] : u++;
    } else c.ep[i] = i;
  }
}

function getUp(c) {
  let k = 0;
  for (let i = 0; i < 12; i++)
    if (c.ep[i] >= 0 && c.ep[i] < 3) {
      _pos[k] = i;
      _vals[k] = c.ep[i];
      k++;
    }
  return combRank(_pos, 3) * 6 + permRank(_vals, 3);
}
function setUp(c, v) {
  const pos = combUnrank((v / 6) | 0, 3);
  const order = permUnrank(v % 6, 3);
  for (let i = 0; i < 12; i++) c.ep[i] = -1;
  for (let i = 0; i < 3; i++) c.ep[pos[i]] = order[i];
}

function getDn(c) {
  let k = 0;
  for (let i = 0; i < 12; i++)
    if (c.ep[i] >= 3 && c.ep[i] < 6) {
      _pos[k] = i;
      _vals[k] = c.ep[i] - 3;
      k++;
    }
  return combRank(_pos, 3) * 6 + permRank(_vals, 3);
}
function setDn(c, v) {
  const pos = combUnrank((v / 6) | 0, 3);
  const order = permUnrank(v % 6, 3);
  for (let i = 0; i < 12; i++) c.ep[i] = -1;
  for (let i = 0; i < 3; i++) c.ep[pos[i]] = 3 + order[i];
}

function cornerParity(c) {
  let s = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (c.cp[j] < c.cp[i]) s++;
  return s & 1;
}

// Exported for the test harness only.
export const COORD = { getTwist, setTwist, getFlip, setFlip, getSlice, setSlice, getCorners, setCorners, getUdEdges, setUdEdges, getUp, setUp, getDn, setDn, cornerParity };

// ------------------------------------------------------------------- tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 11880;
const N_SLICE_COMB = 495;
const N_CORNERS = 20160;
const N_UDEDGES = 20160;

// Phase 2's moves: U U2 U' R2 F2 D D2 D' L2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
const MOVE2_IDX = new Int8Array(18).fill(-1);
MOVES2.forEach((m, i) => {
  IN_MOVES2[m] = 1;
  MOVE2_IDX[m] = i;
});
const ALL18 = Array.from({ length: 18 }, (_, m) => m);

// Moves allowed after a move of face `last` (6 = no previous move): never
// the same face twice running, and two opposite faces only in the order
// U D, R L, F B, so every solution has a canonical form the search covers.
function nextMoves(last, moves) {
  const out = [];
  for (const m of moves) {
    const face = faceOf(m);
    if (last === 6 || (face !== last && face !== last - 3)) out.push(m);
  }
  return Int8Array.from(out);
}
const NEXT1 = Array.from({ length: 7 }, (_, last) => nextMoves(last, ALL18));
const NEXT2 = Array.from({ length: 7 }, (_, last) => nextMoves(last, MOVES2));

const T = {};
const PARITY_FLIP = new Uint8Array(18);
const SLICE_PERM_T = new Int32Array(24 * 18);
let A1 = null; // phase-1 ordering: child sliceFlip value per ((flip, sliceComb), move)
let B1 = null; // phase-1 ordering: child sliceTwist value per ((twist, sliceComb), move)
let A2 = null; // phase-2 ordering: child sliceUdEdgesParity value per (state, move)
let B2 = null; // phase-2 ordering: child sliceCornersParity value per (state, move)

export function tables() {
  return T;
}

// table[i * 18 + m] = the coordinate after move m from a representative
// cube with coordinate i. Built by turning each face three times
// (quarter, half, counter-quarter) and once more to restore.
function moveTable(set, get, size) {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  for (let i = 0; i < size; i++) {
    set(cube, i);
    for (let f = 0; f < 6; f++) {
      for (let k = 0; k < 3; k++) {
        cube.turnFace(f);
        table[i * 18 + f * 3 + k] = get(cube);
      }
      cube.turnFace(f);
    }
  }
  return table;
}

// The udEdges coordinate only exists inside the subgroup, so its table is
// built for subgroup moves only (the other entries are never read).
function moveTableUd() {
  const table = new Int32Array(N_UDEDGES * 18);
  const cube = new Cube();
  for (let i = 0; i < N_UDEDGES; i++) {
    for (const m of MOVES2) {
      setUdEdges(cube, i);
      cube.turn(m);
      table[i * 18 + m] = getUdEdges(cube);
    }
  }
  return table;
}

// Breadth-first distances from (0, 0) over a product of two coordinates.
function bfsPair(nA, moveA, nB, moveB) {
  const size = nA * nB;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0;
  q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const a = (s / nB) | 0, b = s - a * nB;
    const aB = a * 18, bB = b * 18;
    for (let m = 0; m < 18; m++) {
      const t = moveA[aB + m] * nB + moveB[bB + m];
      if (dist[t] === 255) {
        dist[t] = d;
        q[tail++] = t;
      }
    }
  }
  return dist;
}

// Breadth-first distances over (coordinate, slicePerm, parity) inside the
// subgroup: state (c * 24 + sp) * 2 + par.
function bfsPhase2(nC, moveC) {
  const size = nC * 48;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0;
  q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const par = s & 1;
    const t0 = s >> 1;
    const c = (t0 / 24) | 0, sp = t0 - c * 24;
    const cB = c * 18, sB = sp * 18;
    for (let k = 0; k < MOVES2.length; k++) {
      const m = MOVES2[k];
      const t = (moveC[cB + m] * 24 + SLICE_PERM_T[sB + m]) * 2 + (par ^ PARITY_FLIP[m]);
      if (dist[t] === 255) {
        dist[t] = d;
        q[tail++] = t;
      }
    }
  }
  return dist;
}

// Total-length bound from the UD edges: distances over (upEdges, dnEdges,
// parity) under all 18 moves, from the solved projection (0, 114, 0).
function bfsTotalUEP() {
  const size = 1320 * 1320 * 2;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  const start = 114 * 2;
  dist[start] = 0;
  q[0] = start;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const par = s & 1;
    const t0 = s >> 1;
    const up = (t0 / 1320) | 0, dn = t0 - up * 1320;
    const uB = up * 18, dB = dn * 18;
    for (let m = 0; m < 18; m++) {
      const t = (T.up[uB + m] * 1320 + T.dn[dB + m]) * 2 + (par ^ PARITY_FLIP[m]);
      if (dist[t] === 255) {
        dist[t] = d;
        q[tail++] = t;
      }
    }
  }
  return dist;
}

// Total-length bound from the corners: distances over (corners, parity)
// under all 18 moves.
function bfsTotalCP() {
  const size = N_CORNERS * 2;
  const dist = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  dist[0] = 0;
  q[0] = 0;
  let head = 0, tail = 1;
  while (head < tail) {
    const s = q[head++];
    const d = dist[s] + 1;
    const par = s & 1;
    const cB = (s >> 1) * 18;
    for (let m = 0; m < 18; m++) {
      const t = T.corners[cB + m] * 2 + (par ^ PARITY_FLIP[m]);
      if (dist[t] === 255) {
        dist[t] = d;
        q[tail++] = t;
      }
    }
  }
  return dist;
}

// The merge table: a subgroup state's udEdges coordinate from its upEdges
// and dnEdges coordinates. Only the 336 values each coordinate takes
// inside the subgroup (the three edges in UD positions) are ever looked up.
function buildMerge() {
  const merge = new Int32Array(336 * 336).fill(-1);
  const ep = new Int8Array(12);
  for (let up = 0; up < 336; up++) {
    const upPos = combUnrank((up / 6) | 0, 3);
    const upOrd = permUnrank(up % 6, 3);
    for (let dn = 0; dn < 336; dn++) {
      const dnPos = combUnrank((dn / 6) | 0, 3);
      const dnOrd = permUnrank(dn % 6, 3);
      ep.fill(-1);
      let bad = false;
      for (let i = 0; i < 3; i++) ep[upPos[i]] = upOrd[i];
      for (let i = 0; i < 3; i++) {
        if (ep[dnPos[i]] !== -1) {
          bad = true;
          break;
        }
        ep[dnPos[i]] = 3 + dnOrd[i];
      }
      if (bad) continue;
      let k = 0;
      for (let i = 0; i < 8; i++)
        if (ep[i] >= 0 && ep[i] < 6) {
          _pos[k] = i;
          _vals[k] = ep[i];
          k++;
        }
      merge[up * 336 + dn] = combRank(_pos, 6) * 720 + permRank(_vals, 6);
    }
  }
  return merge;
}

// For phase-2 move ordering: out[state * 10 + mi] is the pruning-table
// value of the child reached by MOVES2[mi], so ordering a node's moves
// costs two lookups per candidate instead of a coordinate update.
function buildPhase2Order(moveC, distTable) {
  const out = new Int8Array(N_CORNERS * 48 * 10);
  for (let c = 0; c < N_CORNERS; c++) {
    for (let sp = 0; sp < 24; sp++) {
      for (let par = 0; par < 2; par++) {
        const s = (c * 24 + sp) * 2 + par;
        for (let mi = 0; mi < 10; mi++) {
          const m = MOVES2[mi];
          const cs = (moveC[c * 18 + m] * 24 + SLICE_PERM_T[sp * 18 + m]) * 2 + (par ^ PARITY_FLIP[m]);
          out[s * 10 + mi] = distTable[cs];
        }
      }
    }
  }
  return out;
}

export function initTables() {
  if (T.ready) return;
  T.flip = moveTable(setFlip, getFlip, N_FLIP);
  T.twist = moveTable(setTwist, getTwist, N_TWIST);
  T.slice = moveTable(setSlice, getSlice, N_SLICE);
  T.corners = moveTable(setCorners, getCorners, N_CORNERS);
  T.udEdges = moveTableUd();
  T.up = moveTable(setUp, getUp, 1320);
  T.dn = moveTable(setDn, getDn, 1320);

  // The slice combination after a move depends only on the combination
  // before it, so it gets its own small table.
  T.sliceComb = new Int32Array(N_SLICE_COMB * 18);
  for (let s = 0; s < N_SLICE_COMB; s++)
    for (let m = 0; m < 18; m++) T.sliceComb[s * 18 + m] = (T.slice[s * 24 * 18 + m] / 24) | 0;

  // Whether a move flips the corner permutation parity.
  {
    const c = new Cube();
    for (let m = 0; m < 18; m++) {
      c.cp.set([0, 1, 2, 3, 4, 5, 6, 7]);
      c.turn(m);
      PARITY_FLIP[m] = cornerParity(c);
    }
  }

  // The slice permutation's transitions while the slice edges are home
  // (combination 0), for the phase-2 tables.
  for (let sp = 0; sp < 24; sp++)
    for (let m = 0; m < 18; m++) SLICE_PERM_T[sp * 18 + m] = T.slice[sp * 18 + m] % 24;

  T.sliceFlip = bfsPair(N_FLIP, T.flip, N_SLICE_COMB, T.sliceComb);
  T.sliceTwist = bfsPair(N_TWIST, T.twist, N_SLICE_COMB, T.sliceComb);

  // Phase-1 ordering tables: the sliceFlip / sliceTwist value of the child
  // reached by each move, so ordering a node's moves needs no coordinate
  // updates (the true dist1, flipTwist included, is computed once when a
  // child is actually entered).
  A1 = new Int8Array(N_FLIP * N_SLICE_COMB * 18);
  for (let flip = 0; flip < N_FLIP; flip++) {
    const fB = flip * 18;
    for (let sc = 0; sc < N_SLICE_COMB; sc++) {
      const base = (flip * N_SLICE_COMB + sc) * 18, sB = sc * 18;
      for (let m = 0; m < 18; m++) A1[base + m] = T.sliceFlip[T.flip[fB + m] * N_SLICE_COMB + T.sliceComb[sB + m]];
    }
  }
  B1 = new Int8Array(N_TWIST * N_SLICE_COMB * 18);
  for (let twist = 0; twist < N_TWIST; twist++) {
    const tB = twist * 18;
    for (let sc = 0; sc < N_SLICE_COMB; sc++) {
      const base = (twist * N_SLICE_COMB + sc) * 18, sB = sc * 18;
      for (let m = 0; m < 18; m++) B1[base + m] = T.sliceTwist[T.twist[tB + m] * N_SLICE_COMB + T.sliceComb[sB + m]];
    }
  }
  T.flipTwist = bfsPair(N_FLIP, T.flip, N_TWIST, T.twist);
  buildP1Ball();
  T.p1BallCount = p1BallCount;
  T.sliceCornersParity = bfsPhase2(N_CORNERS, T.corners);
  T.sliceUdEdgesParity = bfsPhase2(N_UDEDGES, T.udEdges);
  T.totalUEP = bfsTotalUEP();
  T.totalCP = bfsTotalCP();
  T.merge = buildMerge();
  A2 = buildPhase2Order(T.udEdges, T.sliceUdEdgesParity);
  B2 = buildPhase2Order(T.corners, T.sliceCornersParity);
  buildBall();
  T.ballCount = ballCount;
  T.ready = true;
}

// ---------------------------------------------------- phase-2 endgame ball
//
// Exact phase-2 distances for every (state, lastFace) within BALL_R
// moves of solved, built by reverse BFS from the solved state. A hit
// gives the exact remaining distance (and a solution by greedy descent);
// a miss proves the distance exceeds BALL_R. The table is open-addressed
// so no entry is ever lost to a collision: completeness is what makes
// the miss bound valid. Keys pack the phase-2 state exactly as the
// phase-2 memo does: ((ud * 20160 + co) * 24 + sf) * 14 + par * 7 + lf.

const BALL_R = 7;
const BALL_SIZE = 1 << 23;
const BALL_MASK = BALL_SIZE - 1;
const ballKey = new Float64Array(BALL_SIZE).fill(-1);
const ballDist = new Int8Array(BALL_SIZE);
let ballCount = 0;

function ballHash(k) {
  const h = Math.imul(k % 4294967296, 2654435761) ^ Math.imul(Math.floor(k / 4294967296), 2246822519);
  return (h >>> 0) & BALL_MASK;
}
function ballGet(k) {
  let i = ballHash(k);
  while (true) {
    const bk = ballKey[i];
    if (bk === k) return ballDist[i];
    if (bk === -1) return -1;
    i = (i + 1) & BALL_MASK;
  }
}
function ballPut(k, d) {
  let i = ballHash(k);
  while (true) {
    const bk = ballKey[i];
    if (bk === -1) {
      ballKey[i] = k;
      ballDist[i] = d;
      ballCount++;
      return true;
    }
    if (bk === k) return false;
    i = (i + 1) & BALL_MASK;
  }
}

function buildBall() {
  // Phase-2 moves grouped by face, and the inverse of each phase-2 move.
  const byFace = [[], [], [], [], [], []];
  for (const m of MOVES2) byFace[faceOf(m)].push(m);
  const invMove = (m) => ((m / 3) | 0) * 3 + INV_POWER[m % 3];
  // lastFace values lf with m in NEXT2[lf]: face(m) !== lf && face(m) !== lf - 3.
  const lfFor = MOVES2.map((m) => {
    const f = faceOf(m);
    const out = [];
    for (let lf = 0; lf < 7; lf++) if (lf === 6 || (f !== lf && f !== lf - 3)) out.push(lf);
    return out;
  });
  let queue = new Float64Array(1 << 23);
  let head = 0, tail = 0;
  const enqueue = (k) => {
    if (tail === queue.length) {
      const bigger = new Float64Array(queue.length * 2);
      bigger.set(queue);
      queue = bigger;
    }
    queue[tail++] = k;
  };
  for (let lf = 0; lf < 7; lf++) {
    ballPut(lf, 0);
    enqueue(lf);
  }
  while (head < tail) {
    const key = queue[head++];
    const d = ballGet(key);
    if (d >= BALL_R) continue;
    const lfY = key % 7;
    if (lfY === 6) continue; // no move has face 6; (solved, 6) has no predecessors
    let t = (key - lfY) / 7;
    const par = t % 2;
    t = (t - par) / 2;
    const sf = t % 24;
    t = (t - sf) / 24;
    const co = t % N_CORNERS;
    const ud = (t - co) / N_CORNERS;
    for (const m of byFace[lfY]) {
      const im = invMove(m);
      const udX = T.udEdges[ud * 18 + im];
      const coX = T.corners[co * 18 + im];
      const sfX = T.slice[sf * 18 + im];
      const parX = par ^ PARITY_FLIP[im];
      const base = ((udX * N_CORNERS + coX) * 24 + sfX) * 14 + parX * 7;
      for (const lfX of lfFor[MOVE2_IDX[m]]) {
        const kX = base + lfX;
        if (ballPut(kX, d + 1)) enqueue(kX);
      }
    }
  }
}

// ---------------------------------------------------- phase-1 endgame ball
//
// Exact distances in the (flip, twist, sliceComb) projection for every
// projected state within P1BALL_R moves of the subgroup projection
// (0, 0, 0), built by BFS over all 18 moves. The projected distance is
// an admissible phase-1 bound (any phase-1 solution projects to a walk
// to (0, 0, 0) of the same length) and is at least the max of the three
// pairwise projection distances; a miss proves it exceeds P1BALL_R.
// The table is open-addressed so no entry is lost to a collision.

const P1BALL_R = 6;
const P1BALL_SIZE = 1 << 22;
const P1BALL_MASK = P1BALL_SIZE - 1;
const P1BALL_EMPTY = 0xffffffff;
const p1BallKey = new Uint32Array(P1BALL_SIZE).fill(P1BALL_EMPTY);
const p1BallDist = new Int8Array(P1BALL_SIZE);
let p1BallCount = 0;

function p1BallHash(k) {
  let h = (k ^ (k >>> 16)) >>> 0;
  h = Math.imul(h, 2246822519);
  h ^= h >>> 13;
  h = Math.imul(h, 3266489917);
  h ^= h >>> 16;
  return (h >>> 0) & P1BALL_MASK;
}
function p1BallGet(k) {
  let i = p1BallHash(k);
  while (true) {
    const bk = p1BallKey[i];
    if (bk === k) return p1BallDist[i];
    if (bk === P1BALL_EMPTY) return -1;
    i = (i + 1) & P1BALL_MASK;
  }
}
function p1BallPut(k, d) {
  let i = p1BallHash(k);
  while (true) {
    const bk = p1BallKey[i];
    if (bk === P1BALL_EMPTY) {
      p1BallKey[i] = k;
      p1BallDist[i] = d;
      p1BallCount++;
      return true;
    }
    if (bk === k) return false;
    i = (i + 1) & P1BALL_MASK;
  }
}

function buildP1Ball() {
  const queue = new Uint32Array(1 << 21);
  let head = 0, tail = 0;
  p1BallPut(0, 0);
  queue[tail++] = 0;
  while (head < tail) {
    const key = queue[head++];
    const d = p1BallGet(key);
    if (d >= P1BALL_R) continue;
    const sc = key % N_SLICE_COMB;
    const t = (key - sc) / N_SLICE_COMB;
    const twist = t % N_TWIST;
    const flip = (t - twist) / N_TWIST;
    const fB = flip * 18, tB = twist * 18, sB = sc * 18;
    for (let m = 0; m < 18; m++) {
      const nk = (T.flip[fB + m] * N_TWIST + T.twist[tB + m]) * N_SLICE_COMB + T.sliceComb[sB + m];
      if (p1BallPut(nk, d + 1)) queue[tail++] = nk;
    }
  }
}

// Phase-1 distance lower bound (moves to reach the subgroup): the exact
// projected distance when the state is in the phase-1 ball, otherwise
// the max of the pairwise projection distances and P1BALL_R + 1.
function dist1(flip, twist, sc) {
  const a = T.sliceFlip[flip * N_SLICE_COMB + sc];
  const b = T.sliceTwist[twist * N_SLICE_COMB + sc];
  const c = T.flipTwist[flip * N_TWIST + twist];
  const d = a > b ? (a > c ? a : c) : (b > c ? b : c);
  if (d > P1BALL_R) return d; // projected distance >= d > P1BALL_R: ball miss
  const bd = p1BallGet((flip * N_TWIST + twist) * N_SLICE_COMB + sc);
  return bd >= 0 ? bd : P1BALL_R + 1;
}

// Phase-2 distance lower bound inside the subgroup.
function dist2(ud, co, sp, par) {
  const a = T.sliceUdEdgesParity[(ud * 24 + sp) * 2 + par];
  const b = T.sliceCornersParity[(co * 24 + sp) * 2 + par];
  return a > b ? a : b;
}

// Lower bound on the total remaining moves from any state (both
// projections are closed under all 18 moves).
function totalLB(co, up, dn, par) {
  const a = T.totalCP[co * 2 + par];
  const b = T.totalUEP[(up * 1320 + dn) * 2 + par];
  return a > b ? a : b;
}

// ------------------------------------------------------- phase-2 memo
//
// A direct-mapped transposition table: memo[key] = the largest r for
// which the phase-2 state `key` is proven to need more than r moves.
// Forgetting (overwrite on collision) is always safe; insertion order is
// deterministic, so runs are reproducible.

const MEMO_SIZE = 1 << 23;
const MEMO_MASK = MEMO_SIZE - 1;
const memoKey = new Float64Array(MEMO_SIZE).fill(-1);
const memoVal = new Int8Array(MEMO_SIZE);

function memoHash(k) {
  const h = Math.imul(k % 4294967296, 2654435761) ^ Math.imul(Math.floor(k / 4294967296), 2246822519);
  return (h >>> 0) & MEMO_MASK;
}
function memoGet(k) {
  const i = memoHash(k);
  return memoKey[i] === k ? memoVal[i] : -1;
}
function memoSet(k, v) {
  const i = memoHash(k);
  if (memoKey[i] === k) {
    if (v > memoVal[i]) memoVal[i] = v;
  } else {
    memoKey[i] = k;
    memoVal[i] = v;
  }
}

// ------------------------------------------------------------------ search
//
// Two phases. Phase 1 searches for a sequence that brings the cube into
// the subgroup <U, D, R2, F2, L2, B2>; phase 2 finishes inside the
// subgroup with its ten moves. The search is branch-and-bound on the
// total length: the incumbent bestLen caps every phase-2 search
// (bound = bestLen - d1 - 1) and prunes phase-1 nodes and endpoints that
// cannot beat it. Given unlimited nodes the search proves the optimal
// solution; the counted budget decides how close it gets.

const MAX_LEN = 30;

function makeFrame() {
  return {
    flip: 0, twist: 0, sc: 0, sf: 0, co: 0, up: 0, dn: 0, par: 0,
    lastFace: 6, lastMove: 18, depth: 0, d1v: 0, childIdx: -1, candCount: 0,
    minChildD1: 99,
    candMove: new Int8Array(18),
    cD1: new Int8Array(18),
    cFlip: new Int32Array(18), cTwist: new Int32Array(18), cSc: new Int32Array(18),
    ordIdx: new Int8Array(18),
    cnt: new Int8Array(16),
  };
}

// Order a phase-1 node's candidate moves by the child's phase-1
// distance (counting sort; ties keep NEXT1's move order). orderMode 2
// uses the cheaper estimate max(sliceFlip, sliceTwist) from the A1/B1
// tables; orderMode 3 computes the child's true dist1 (flipTwist
// included), which also yields a one-step lookahead bound for the node:
// max(dist1, 1 + min child dist1) when dist1 > 0.
function orderMoves1(fr, orderMode) {
  const cand = NEXT1[fr.lastFace];
  const aB = (fr.flip * N_SLICE_COMB + fr.sc) * 18;
  const bB = (fr.twist * N_SLICE_COMB + fr.sc) * 18;
  const cnt = fr.cnt;
  cnt.fill(0);
  let n = 0;
  if (orderMode === 3) {
    const fB = fr.flip * 18, tB = fr.twist * 18, sB = fr.sc * 18;
    let minD1 = 99;
    for (let k = 0; k < cand.length; k++) {
      const m = cand[k];
      const flip = T.flip[fB + m], twist = T.twist[tB + m], sc = T.sliceComb[sB + m];
      const a = A1[aB + m], b = B1[bB + m], c = T.flipTwist[flip * N_TWIST + twist];
      let d = a > b ? a : b;
      if (c > d) d = c;
      if (d <= P1BALL_R) {
        const bd = p1BallGet((flip * N_TWIST + twist) * N_SLICE_COMB + sc);
        d = bd >= 0 ? bd : P1BALL_R + 1;
      }
      fr.candMove[n] = m;
      fr.cFlip[n] = flip; fr.cTwist[n] = twist; fr.cSc[n] = sc; fr.cD1[n] = d;
      cnt[d < 16 ? d : 15]++;
      if (d < minD1) minD1 = d;
      n++;
    }
    fr.minChildD1 = minD1;
  } else {
    for (let k = 0; k < cand.length; k++) {
      const m = cand[k];
      const a = A1[aB + m], b = B1[bB + m];
      const d = a > b ? a : b;
      fr.candMove[n] = m;
      fr.cD1[n] = d;
      cnt[d < 16 ? d : 15]++;
      n++;
    }
  }
  fr.candCount = n;
  let sum = 0;
  for (let i = 0; i < 16; i++) {
    const c = cnt[i];
    cnt[i] = sum;
    sum += c;
  }
  for (let i = 0; i < n; i++) {
    const d = fr.cD1[i] < 16 ? fr.cD1[i] : 15;
    fr.ordIdx[cnt[d]++] = i;
  }
}

class ViewState {
  constructor(owner, view) {
    this.owner = owner;
    this.view = view;
    const c = view.cube;
    this.flip0 = getFlip(c);
    this.twist0 = getTwist(c);
    this.sf0 = getSlice(c);
    this.sc0 = (this.sf0 / 24) | 0;
    this.co0 = getCorners(c);
    this.up0 = getUp(c);
    this.dn0 = getDn(c);
    this.par0 = cornerParity(c);
    this.d1 = dist1(this.flip0, this.twist0, this.sc0);
    this.frames = [];
    for (let i = 0; i < 40; i++) this.frames.push(makeFrame());
    this.stackTop = -1;
    this.started = false;
    this.path = new Int8Array(64);
    this.buffer = [];
    this.seq = 0;
    this.dedup = new Map(); // endpoint key -> smallest d1 already searched
    this.done = false;
  }
}

class CubeSearch {
  constructor(cube, orderMode, bufferChunk) {
    this.cube = cube;
    this.orderMode = orderMode;
    this.bufferChunk = bufferChunk;
    this.best = null;
    this.bestLen = MAX_LEN + 1;
    this.nodes = 0;
    this.improvedAt = 0;
    this.stopAtFirst = false;
    this.viewCursor = 0;
    // Search statistics (reported by solveSet; they do not affect output).
    this.p1 = 0; this.p2 = 0;
    this.epCollected = 0; this.epSearched = 0; this.epBoundSkip = 0;
    this.memoHits = 0; this.lbPrune = 0; this.d1Prune = 0;
    this.views = makeViews(cube).map((v) => new ViewState(this, v));
  }

  // A candidate (already mapped to the original frame) becomes the
  // incumbent only if it is strictly shorter and verifiably solves the
  // original cube.
  improve(moves) {
    if (moves.length >= this.bestLen) return false;
    const c = this.cube.clone();
    c.apply(moves);
    if (!c.isSolved()) return false;
    this.best = moves.slice();
    this.bestLen = moves.length;
    this.improvedAt = this.nodes;
    return true;
  }

  allDone() {
    return this.views.every((v) => v.done);
  }
}

// A phase-1 endpoint: a G1 state whose depth plus phase-2 lower bound
// can still beat the incumbent. Its phase-2 coordinates are read off the
// frame (carried incrementally through phase 1). The lower bound is
// strengthened by one step of lookahead: min over phase-2 moves of
// (1 + child bound), which is admissible whenever the bound is positive.
function addEndpoint(view, fr) {
  const S = view.owner;
  const ud = T.merge[fr.up * 336 + fr.dn];
  if (ud < 0) return;
  let lb2 = dist2(ud, fr.co, fr.sf % 24, fr.par);
  if (lb2 > 0) {
    const sA = (ud * 24 + fr.sf) * 2 + fr.par;
    const sB = (fr.co * 24 + fr.sf) * 2 + fr.par;
    let minChild = 99;
    const cand = NEXT2[fr.lastFace];
    for (let k = 0; k < cand.length; k++) {
      const mi = MOVE2_IDX[cand[k]];
      const a = A2[sA * 10 + mi], b = B2[sB * 10 + mi];
      const h = a > b ? a : b;
      if (h < minChild) minChild = h;
    }
    if (minChild + 1 > lb2) lb2 = minChild + 1;
  }
  if (lb2 >= 2) {
    let min2 = 99;
    const cand1 = NEXT2[fr.lastFace];
    for (let k1 = 0; k1 < cand1.length; k1++) {
      const m1 = cand1[k1];
      const ud1 = T.udEdges[ud * 18 + m1];
      const co1 = T.corners[fr.co * 18 + m1];
      const sf1 = T.slice[fr.sf * 18 + m1];
      const par1 = fr.par ^ PARITY_FLIP[m1];
      const sA1 = (ud1 * 24 + sf1) * 2 + par1;
      const sB1 = (co1 * 24 + sf1) * 2 + par1;
      const cand2 = NEXT2[faceOf(m1)];
      for (let k2 = 0; k2 < cand2.length; k2++) {
        const mi2 = MOVE2_IDX[cand2[k2]];
        const a = A2[sA1 * 10 + mi2], b = B2[sB1 * 10 + mi2];
        const h = a > b ? a : b;
        if (h < min2) min2 = h;
      }
    }
    if (min2 + 2 > lb2) lb2 = min2 + 2;
  }
  if (lb2 <= BALL_R) {
    const bd = ballGet(((ud * N_CORNERS + fr.co) * 24 + fr.sf) * 14 + fr.par * 7 + fr.lastFace);
    lb2 = bd >= 0 ? bd : BALL_R + 1;
  }
  if (fr.depth + lb2 >= S.bestLen) {
    S.epBoundSkip++;
    return;
  }
  S.epCollected++;
  view.buffer.push({
    d1: fr.depth, lb2, ud, co: fr.co, sf: fr.sf, par: fr.par,
    lastFace: fr.lastFace, seq: view.seq++,
    path: Int8Array.from(view.path.subarray(0, fr.depth)),
  });
}

const PATH2 = new Int8Array(64);
const ORD2 = Array.from({ length: 40 }, () => ({ idx: new Int8Array(10), h: new Int8Array(10) }));
let SOL2_LEN = 0;

// Phase-2 IDA* node, allocation-free: returns -1 when a solution is in
// PATH2[0..SOL2_LEN), -2 when the node limit cut the search (memo entries
// from completed subtrees stay valid), otherwise the smallest bound worth
// retrying (the next-bound jump).
function dfs2(S, g, bound, ud, co, sf, par, lastFace, h, limit) {
  S.nodes++;
  S.p2++;
  if (S.nodes >= limit) return -2;
  const f = g + h;
  if (f > bound) return f;
  if (h === 0) {
    SOL2_LEN = g;
    return -1;
  }
  const key = ((ud * N_CORNERS + co) * 24 + sf) * 14 + par * 7 + lastFace;
  const m = memoGet(key);
  if (m >= bound - g) {
    S.memoHits++;
    return g + m + 1;
  }
  // Endgame ball: an exact distance when the state is within BALL_R of
  // solved (solution by greedy descent); a miss proves the distance
  // exceeds BALL_R.
  const bd = h <= BALL_R ? ballGet(key) : -1;
  if (bd >= 0) {
    if (g + bd > bound) {
      memoSet(key, Math.max(m, bd - 1));
      return g + bd;
    }
    let cud = ud, cco = co, csf = sf, cpar = par, clf = lastFace, gg = g, rem = bd;
    while (rem > 0) {
      const cand2 = NEXT2[clf];
      for (let k = 0; k < cand2.length; k++) {
        const mv = cand2[k];
        const nud = T.udEdges[cud * 18 + mv];
        const nco = T.corners[cco * 18 + mv];
        const nsf = T.slice[csf * 18 + mv];
        const npar = cpar ^ PARITY_FLIP[mv];
        if (ballGet(((nud * N_CORNERS + nco) * 24 + nsf) * 14 + npar * 7 + faceOf(mv)) === rem - 1) {
          PATH2[gg++] = mv;
          cud = nud; cco = nco; csf = nsf; cpar = npar; clf = faceOf(mv);
          rem--;
          break;
        }
      }
    }
    SOL2_LEN = gg;
    return -1;
  }
  if (h < BALL_R + 1) {
    h = BALL_R + 1;
    if (g + h > bound) {
      memoSet(key, Math.max(m, h - 1));
      return g + h;
    }
  }
  const cand = NEXT2[lastFace];
  const sA = (ud * 24 + sf) * 2 + par;
  const sB = (co * 24 + sf) * 2 + par;
  const ord = ORD2[g];
  let n = 0;
  for (let k = 0; k < cand.length; k++) {
    const mv = cand[k];
    const mi = MOVE2_IDX[mv];
    const a = A2[sA * 10 + mi], b = B2[sB * 10 + mi];
    let ch = a > b ? a : b;
    if (ch <= BALL_R) {
      const nud = T.udEdges[ud * 18 + mv];
      const nco = T.corners[co * 18 + mv];
      const nsf = T.slice[sf * 18 + mv];
      const npar = par ^ PARITY_FLIP[mv];
      const cbd = ballGet(((nud * N_CORNERS + nco) * 24 + nsf) * 14 + npar * 7 + faceOf(mv));
      ch = cbd >= 0 ? cbd : BALL_R + 1;
    }
    ord.idx[n] = mv;
    ord.h[n] = ch;
    n++;
  }
  for (let i = 1; i < n; i++) {
    const mv = ord.idx[i], ch = ord.h[i];
    let j = i - 1;
    while (j >= 0 && (ord.h[j] > ch || (ord.h[j] === ch && ord.idx[j] > mv))) {
      ord.idx[j + 1] = ord.idx[j];
      ord.h[j + 1] = ord.h[j];
      j--;
    }
    ord.idx[j + 1] = mv;
    ord.h[j + 1] = ch;
  }
  // One-step lookahead: 1 + min child bound is admissible when h > 0 and
  // can prune (and strengthen the memo) before recursing.
  if (h > 0 && ord.h[0] + 1 > h && g + ord.h[0] + 1 > bound) {
    memoSet(key, Math.max(m, ord.h[0]));
    return g + ord.h[0] + 1;
  }
  let next = Infinity;
  for (let k = 0; k < n; k++) {
    const mv = ord.idx[k];
    PATH2[g] = mv;
    const r = dfs2(
      S, g + 1, bound,
      T.udEdges[ud * 18 + mv], T.corners[co * 18 + mv], T.slice[sf * 18 + mv],
      par ^ PARITY_FLIP[mv], faceOf(mv), ord.h[k], limit,
    );
    if (r === -1 || r === -2) return r;
    if (r < next) next = r;
  }
  memoSet(key, Math.max(m, next - g - 1));
  return next;
}

// Shortest phase-2 completion of an endpoint with length at most
// maxDepth, or null when none exists (proven by the search + memo).
function phase2Search(S, e, maxDepth, limit) {
  let bound = e.lb2;
  while (bound <= maxDepth) {
    const r = dfs2(S, 0, bound, e.ud, e.co, e.sf, e.par, e.lastFace, e.lb2, limit);
    if (r === -1) return { moves: Array.from(PATH2.subarray(0, SOL2_LEN)) };
    if (r === -2) return { aborted: true };
    bound = r;
  }
  return { moves: null };
}

// Run phase 2 over the buffered endpoints, cheapest total lower bound
// first. An endpoint state already searched at a smaller or equal d1
// (a wider phase-2 bound) is skipped. Endpoints the budget did not
// reach stay buffered for the next slice.
function processBuffer(view, limit) {
  const S = view.owner;
  const buf = view.buffer;
  buf.sort((a, b) => ((a.d1 + a.lb2) - (b.d1 + b.lb2)) || (a.seq - b.seq));
  let i = 0;
  for (; i < buf.length; i++) {
    const e = buf[i];
    if (S.nodes >= limit) break;
    if (e.d1 + e.lb2 >= S.bestLen) continue;
    const key = ((e.ud * N_CORNERS + e.co) * 24 + e.sf) * 14 + e.par * 7 + e.lastFace;
    const seen = view.dedup.get(key);
    if (seen !== undefined && seen <= e.d1) continue;
    S.epSearched++;
    const r = phase2Search(S, e, S.bestLen - e.d1 - 1, limit);
    if (r.aborted) break;
    view.dedup.set(key, seen === undefined ? e.d1 : Math.min(seen, e.d1));
    if (r.moves) {
      const full = Array.from(e.path).concat(r.moves);
      S.improve(mapBack(view.view, full));
      if (S.stopAtFirst && S.best) {
        i++;
        break;
      }
    }
  }
  view.buffer = buf.slice(i);
}

// Advance one view's search until its node limit is spent or the view is
// exhausted (no solution shorter than the incumbent exists through it).
// Phase 1 iterates over its depth d1: at each level the DFS only follows
// paths that can still reach the subgroup by depth d1 (dist1 <= remaining
// moves), which forces progress toward G1 endpoints. A node is also
// pruned when its depth plus a total-length lower bound (dist1 or the
// corner/edge projections) cannot beat the incumbent.
function runView(view, limit) {
  const S = view.owner;
  while (!view.done && S.nodes < limit) {
    if (S.stopAtFirst && S.best) return;
    if (view.buffer.length >= S.bufferChunk || (view.stackTop < 0 && view.buffer.length > 0)) {
      processBuffer(view, limit);
      continue;
    }
    if (view.stackTop < 0) {
      if (view.started) view.d1++;
      if (view.d1 >= S.bestLen) {
        view.done = true;
        break;
      }
      const fr = view.frames[0];
      fr.flip = view.flip0; fr.twist = view.twist0; fr.sc = view.sc0; fr.sf = view.sf0;
      fr.co = view.co0; fr.up = view.up0; fr.dn = view.dn0; fr.par = view.par0;
      fr.lastFace = 6; fr.lastMove = 18; fr.depth = 0;
      fr.d1v = dist1(fr.flip, fr.twist, fr.sc);
      fr.childIdx = -1;
      view.stackTop = 0;
      view.started = true;
      continue;
    }
    const fr = view.frames[view.stackTop];
    if (fr.childIdx === -1) {
      S.nodes++;
      S.p1++;
      fr.childIdx = 0;
      if (fr.depth === view.d1) {
        // A phase-1 path ending in a subgroup move reaches the same G1
        // state a shorter phase-1 path reaches with that move counted in
        // phase 2, so only paths ending outside the subgroup (or the
        // empty path) become endpoints.
        if (fr.d1v === 0 && (fr.depth === 0 || !IN_MOVES2[fr.lastMove])) addEndpoint(view, fr);
        view.stackTop--;
        continue;
      }
      if (fr.d1v > view.d1 - fr.depth) {
        S.d1Prune++;
        view.stackTop--;
        continue;
      }
      if (fr.depth + fr.d1v >= S.bestLen) {
        view.stackTop--;
        continue;
      }
      // The total-length projections bound at most 8, so they can only
      // prune at depth >= bestLen - 8.
      if (fr.depth >= S.bestLen - 8) {
        const lb = totalLB(fr.co, fr.up, fr.dn, fr.par);
        if (fr.depth + lb >= S.bestLen) {
          S.lbPrune++;
          view.stackTop--;
          continue;
        }
      }
      orderMoves1(fr, S.orderMode);
      if (S.orderMode === 3 && fr.d1v > 0) {
        const d1eff = fr.minChildD1 + 1 > fr.d1v ? fr.minChildD1 + 1 : fr.d1v;
        if (d1eff > view.d1 - fr.depth || fr.depth + d1eff >= S.bestLen) {
          S.d1Prune++;
          view.stackTop--;
          continue;
        }
      }
      continue;
    }
    if (fr.childIdx < fr.candCount) {
      const slot = fr.ordIdx[fr.childIdx++];
      const m = fr.candMove[slot];
      const ch = view.frames[view.stackTop + 1];
      ch.depth = fr.depth + 1;
      if (S.orderMode === 3) {
        ch.flip = fr.cFlip[slot];
        ch.twist = fr.cTwist[slot];
        ch.sc = fr.cSc[slot];
        ch.d1v = fr.cD1[slot];
      } else {
        ch.flip = T.flip[fr.flip * 18 + m];
        ch.twist = T.twist[fr.twist * 18 + m];
        ch.sc = T.sliceComb[fr.sc * 18 + m];
        ch.d1v = dist1(ch.flip, ch.twist, ch.sc);
      }
      // Prune at push time: a child that cannot reach the subgroup by
      // depth d1, or cannot beat the incumbent, is never entered (and
      // never counted as a node); its remaining coordinates are not
      // computed.
      if (ch.d1v > view.d1 - ch.depth || ch.depth + ch.d1v >= S.bestLen) continue;
      ch.sf = T.slice[fr.sf * 18 + m];
      ch.co = T.corners[fr.co * 18 + m];
      ch.up = T.up[fr.up * 18 + m];
      ch.dn = T.dn[fr.dn * 18 + m];
      ch.par = fr.par ^ PARITY_FLIP[m];
      ch.lastFace = faceOf(m);
      ch.lastMove = m;
      view.path[fr.depth] = m;
      ch.childIdx = -1;
      view.stackTop++;
      continue;
    }
    view.stackTop--;
  }
}

// Spend up to `cap` nodes (absolute, on this cube's counter) round-robin
// across the views that are not yet exhausted.
function runCube(S, cap, viewSlice) {
  while (S.nodes < cap && !S.allDone()) {
    if (S.stopAtFirst && S.best) return;
    const v = S.views[S.viewCursor % 6];
    S.viewCursor++;
    if (v.done) continue;
    runView(v, Math.min(cap, S.nodes + viewSlice));
  }
}

// --------------------------------------------------------- budget allocation
//
// Pass 1 gives every cube a modest budget so each has a solution early.
// Pass 2 spends the rest in rounds; each round weights cubes by expected
// score gain: the points a one-move improvement is worth at the cube's
// current length (averaged over par 14..16), times the room left above
// the shortest plausible lengths, discounted by nodes spent since the
// cube last improved (a cube that stops improving yields its share).

function weightFor(len, sinceImprove, mode) {
  if (mode === 'uniform') return 1;
  if (mode === 'quad') {
    const d = Math.max(0, len - 13);
    return d * d;
  }
  let gain = 0;
  for (const par of [14, 15, 16]) {
    const a = Math.min(1, par / Math.max(1, len - 1));
    const b = Math.min(1, par / len);
    gain += 800 * (a * a - b * b);
  }
  gain /= 3;
  return (gain * Math.max(1, len - 13)) / (1 + sinceImprove / 2000000);
}

// Split `budget` proportionally to weights, deterministically: floors
// first, the remainder by largest fractional part (index breaks ties).
function distribute(budget, weights) {
  const sum = weights.reduce((a, b) => a + b, 0);
  const out = new Array(weights.length).fill(0);
  if (sum <= 0 || budget <= 0) return out;
  const frac = [];
  let used = 0;
  for (let i = 0; i < weights.length; i++) {
    const exact = (budget * weights[i]) / sum;
    out[i] = Math.floor(exact);
    used += out[i];
    frac.push([exact - out[i], i]);
  }
  frac.sort((a, b) => (b[0] - a[0]) || (a[1] - b[1]));
  for (let k = 0; used < budget && k < frac.length; k++) {
    out[frac[k][1]]++;
    used++;
  }
  return out;
}

// Solve a whole set of cubes (Cube instances or nulls for unreadable
// inputs) under one counted-node budget. Returns the best verified
// solution per cube (move numbers, or null) and per-cube statistics.
export function solveSet(cubes, opts = {}) {
  initTables();
  const TOTAL = opts.totalNodes ?? 20000000;
  const P1 = opts.pass1PerCube ?? 500000;
  const VS1 = opts.viewSlice1 ?? 250000;
  const VS2 = opts.viewSlice2 ?? 400000;
  const ROUNDS = opts.rounds ?? 5;
  const WM = opts.weightMode ?? 'gain';
  const OM = opts.orderMode ?? 3;
  const BC = opts.bufferChunk ?? 64;

  const searches = cubes.map((c) => (c !== null && c.isSolvable() ? new CubeSearch(c, OM, BC) : null));
  const totalSpent = () => searches.reduce((a, s) => a + (s ? s.nodes : 0), 0);

  // Pass 1: every cube gets a solution. A cube that finds nothing within
  // its pass-1 budget (not expected for solvable cubes) borrows more from
  // the shared pool, a few times over.
  for (const S of searches) {
    if (!S) continue;
    runCube(S, P1, VS1);
    for (let ext = 1; ext <= 3 && !S.best; ext++) runCube(S, P1 * (ext + 1), VS1);
  }

  // Pass 2: rounds of weighted improvement.
  for (let round = 0; round < ROUNDS; round++) {
    const remaining = TOTAL - totalSpent();
    if (remaining <= 0) break;
    const roundBudget = Math.floor(remaining / (ROUNDS - round));
    const weights = searches.map((S) => {
      if (!S || S.allDone()) return 0;
      const len = S.best ? S.bestLen : 23;
      return weightFor(len, S.nodes - S.improvedAt, WM);
    });
    const allocs = distribute(roundBudget, weights);
    searches.forEach((S, i) => {
      if (S && allocs[i] > 0) runCube(S, S.nodes + allocs[i], VS2);
    });
  }

  // Emergency fallback: a cube still without a solution gets a dedicated
  // first-solution search (separate constant budget; solvable cubes are
  // expected never to reach this).
  for (const S of searches) {
    if (S && !S.best) {
      S.stopAtFirst = true;
      runCube(S, S.nodes + 30000000, 1000000);
      S.stopAtFirst = false;
    }
  }

  return {
    solutions: searches.map((S) => (S ? S.best : null)),
    stats: searches.map((S) =>
      S
        ? {
            nodes: S.nodes, bestLen: S.best ? S.bestLen : null,
            viewsDone: S.views.filter((v) => v.done).length,
            p1: S.p1, p2: S.p2, epCollected: S.epCollected, epSearched: S.epSearched,
            epBoundSkip: S.epBoundSkip, memoHits: S.memoHits, lbPrune: S.lbPrune, d1Prune: S.d1Prune,
          }
        : null,
    ),
    totalNodes: totalSpent(),
  };
}
