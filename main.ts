// Rubik's Cube solver entry for make.fun's rubiks-cube-solver-01-run-20261206.
// Node 22 runs `node /bot/main.ts`: it reads every instance's cube.txt under
// /input/<id>/ and writes its answer as /output/<id>/solution.txt, creating
// /output/<id>/ itself. Local run on the practice set:
//   mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
//
// The solver (solver.mjs, written for this entry) is Kociemba's two-phase
// algorithm searched from six views of each cube under one counted-node
// budget for the whole set: a first pass gives every cube a solution, a
// second pass spends the remaining nodes where they buy the most score.
// The budget is counted in search nodes, never in wall-clock time, so two
// executions on the same set write the same bytes. A cube that cannot be
// read or solved still gets an (empty, validly formatted) answer file, so
// one bad instance never takes the other nine down with it.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { Cube, moveName, solveSet } from './solver.mjs';

// Total search nodes for the set of 10 cubes, table build excluded.
// Calibrated locally (AMD EPYC, one core): table build ~3.5 s and this
// budget ~20 s of search, for a ~24 s run against the 60 s wall, leaving
// roughly a 2.5x margin for a slower grader CPU. Practice score and the
// calibration measurements are in the README.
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
    orderMode: 3,
    bufferChunk: 64,
  }).solutions;
} catch {
  // Defensive fallback: solve cube by cube with a small budget each, so a
  // failure on one cube cannot lose the other nine.
  solutions = cubes.map((c) => {
    try {
      return c === null ? null : solveSet([c], { totalNodes: 2000000, pass1PerCube: 500000, orderMode: 3, bufferChunk: 64 }).solutions[0];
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
