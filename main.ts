// Rubik's Cube solver entry for make.fun's rubiks-cube-solver-01-run-20261206.
// Node 22 runs `node /bot/main.ts`: it reads every instance's cube.txt under
// /input/<id>/ and writes its answer as /output/<id>/solution.txt, creating
// /output/<id>/ itself. Local run on the practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
//
// The solver (solver.mjs, written for this entry) is Kociemba's two-phase
// algorithm searched from twelve views of each cube under one counted-node
// budget for the whole set: a first pass gives every cube a solution, a
// second pass spends the remaining nodes where they buy the most score.
// Phase 1 sweeps its depth upward with per-level node caps and seeded
// restarts, pruned by projection tables, an exact radius-7 endgame ball
// and FK/FKE endpoint lookaheads; phase 2 uses full-permutation pruning
// tables and an exact radius-7 ball. The budget is counted in search
// nodes, never in wall-clock time, so two executions on the same set
// write the same bytes. A cube that cannot be read or solved still gets
// an (empty, validly formatted) answer file, so one bad instance never
// takes the other nine down with it.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, moveName, solveSet } from './solver.mjs';

// Total search nodes for the set of 10 cubes, table build excluded.
// Calibrated locally (one core): table build ~9.7 s, entry wall clock
// 58.2 s at this budget including interpreter startup, peak RSS
// 464 MB. The previous entry's grader wall (20M nodes, ~15 s/run
// against ~22.5 s local) puts the grader ~1.5x faster than this
// machine, so the estimated grader run is ~39 s against the 60 s wall.
// A 22M budget scored the same 726252 on the practice set, so the
// smaller budget is kept for the extra time margin; 24M/28M scored
// lower (722018). Practice score 726252 (10/10, average 18.60 moves);
// measurements and variant comparisons are in the README.
const TOTAL_NODES = 20000000;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(I).sort();
const cubes = ids.map((id) => {
  try {
    return Cube.fromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  } catch {
    return null;
  }
});

let solutions = cubes.map(() => null);
try {
  solutions = solveSet(cubes, {
    totalNodes: TOTAL_NODES,
    pass1PerCube: 500000,
    viewSlice1: 250000,
    viewSlice2: 400000,
    rounds: 5,
    weightMode: 'gain',
    passCap: 120000,
    maxSeeds: 16,
    views12: true,
    hashSeed: 55555,
    bufferChunk: 64,
  }).solutions;
} catch {
  // Defensive fallback: solve cube by cube with a small budget each, so a
  // failure on one cube cannot lose the other nine.
  solutions = cubes.map((c) => {
    try {
      return c === null ? null : solveSet([c], { totalNodes: 2000000, pass1PerCube: 500000, passCap: 120000, maxSeeds: 16, views12: true, hashSeed: 55555, bufferChunk: 64 }).solutions[0];
    } catch {
      return null;
    }
  });
}

ids.forEach((id, i) => {
  const moves = solutions[i];
  const line = moves ? moves.map(moveName).join(' ') + '\n' : '\n';
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), line);
});
