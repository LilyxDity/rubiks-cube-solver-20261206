[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/LilyxDity/rubiks-cube-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/LilyxDity/rubiks-cube-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

# Rubik's Cube solver — rubiks-cube-solver-01-run-20261206

A two-phase Rubik's Cube solver written for this make.fun entry. It reads
`/input/<id>/cube.txt` (54-letter facelet strings, Kociemba order
U R F D L B) and writes `/output/<id>/solution.txt` (half-turn-metric
moves), solving the whole set of 10 cubes under one counted-node budget.

## Algorithm

The method is Herbert Kociemba's two-phase algorithm (as published by
Kociemba and by the cubejs project, MIT). This implementation was written
for this entry: the cube model is derived from 3D geometry in code
(facelet positions and normals give the cubie numbering and move tables),
and the search, tables, and budget allocation are its own design.

- **Six views, one bound.** Each cube is searched as itself, as its
  inverse, and under the two whole-cube conjugations that move the UD
  axis to the RL and FB axes (different phase-1 subgroups), each also
  inverted. All views share one best-length bound; every candidate
  solution is mapped back to the original frame and verified against the
  original cube before it may become the incumbent.
- **Phase 1** is a resumable iterative-deepening DFS (explicit stack, so
  budget slices pause and resume mid-tree). Moves are ordered by the
  child's phase-1 distance. Pruning uses the sliceFlip, sliceTwist, and
  flipTwist projection tables, an exact (flip, twist, sliceComb) endgame
  ball of radius 6 (a miss proves the distance exceeds 6), a one-step
  lookahead on child bounds, prune-at-push for children that cannot
  reach the subgroup in time, and total-length lower bounds from
  (corners, parity) and (upEdges, dnEdges, parity) projections.
  Phase-2 coordinates (corners, slice, up/dn edges, parity) are carried
  incrementally through the recursion, so endpoints need no path replay.
- **Endpoints** (subgroup states) are collected in small chunks, sorted
  by a phase-2 lower bound strengthened with one- and two-step lookahead
  and the phase-2 ball, deduplicated, and only then searched — cheap
  endpoints tighten the shared bound first.
- **Phase 2** is IDA* with next-bound jumping, child-heuristic move
  ordering, a global transposition memo of proven distance bounds shared
  across endpoints, views, and cubes, and an exact endgame ball of
  radius 7 around the solved state keyed by (state, last face): a hit
  finishes by greedy descent, a miss proves the distance exceeds 7.
- **Budget allocation.** The set runs under one counted-node budget
  (20,000,000 nodes). Pass 1 gives every cube 500,000 nodes so each has a
  solution early; pass 2 spends the rest in 5 rounds weighted by expected
  score gain (points a one-move improvement is worth at the cube's
  current length, averaged over par 14–16, times remaining room,
  discounted by nodes since the cube last improved). Within a cube,
  views take round-robin slices (250k in pass 1, 400k in pass 2) so no
  view starves the others. A cube with no solution after pass 1 borrows
  extra budget, and a final first-solution fallback covers pathological
  cases; an unreadable or unsolvable cube still gets an empty, validly
  formatted `solution.txt` and never breaks the other cubes.

**Determinism.** The budget is counted in search nodes only. The entry
code never reads the clock, randomness, or the environment as a variation
source (the only environment reads are the input/output directory
overrides in `main.ts`), so two executions on the same set write
byte-identical output.

## Measured results (practice set)

Local machine: AMD EPYC 9D25, one core, Node 24 (the grader runs Node 22;
the entry uses only plain ESM JavaScript). Table build 3.56 s, search
19.55 s at the production budget of 20,000,000 counted nodes (entry wall
clock 26.26 s including interpreter startup), against the 60 s limit.

| instance | par | moves | points |
|----------|-----|-------|--------|
| i001 | 16 | 19 | 767 |
| i002 | 14 | 20 | 592 |
| i003 | 15 | 20 | 650 |
| i004 | 14 | 19 | 634 |
| i005 | 16 | 19 | 767 |
| i006 | 14 | 19 | 634 |
| i007 | 16 | 20 | 712 |
| i008 | 15 | 19 | 699 |
| i009 | 15 | 19 | 699 |
| i010 | 15 | 16 | 903 |

**Practice score: 705,768** (10/10 solved, average 19.00 moves), versus
the house two-phase baseline's 585,405 (21.70 moves) and this author's
previous entry's 667,388 (19.70 moves) on the same set.

Budget variants measured on the practice set (counted nodes → score):
3M → 679,848; 10M → 700,906; 12M → 700,906; 16M → 705,768;
20M → 705,768; 24M → 705,768. The production budget is 20M, the smallest
budget reaching the best measured score, keeping roughly a 2.5× time
margin. Allocation variants at 10M nodes (pass-1 sizes 300k/500k,
smaller view slices, 10 rounds, endpoint chunks of 16/64/4096, uniform
vs gain weights) all scored 700,906, so the gain weighting and chunk
size were kept for their behaviour on unseen sets rather than for
practice-set gains. Two ideas were measured and dropped: a phase-1
transposition memo (key-hit rate ≈ 0.02%, no score gain) and
flip/twist × full-slice projection tables (identical node counts, extra
init time).

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` reads every instance directory under the input dir and writes
`solution.txt` per instance under the output dir, creating the
per-instance output directories itself.

## Verification

- Cube model cross-checked against the kit checker on 600 random
  16–18-move scrambles (facelets and `fromFacelets` roundtrips match);
  inverse and conjugation algebra checked on 200 scrambles each;
  coordinate set/get roundtrips verified for every coordinate value.
- Robustness: 100 random scrambles generated with the kit generator's
  rule (length 16–18, no same face twice running, opposite faces only in
  U D / R L / F B order), solved as 10 sets of 10 through the real entry:
  100/100 solved, aggregate score 739,885 (par = length − 2), worst set
  wall time 27.41 s locally.
- Determinism: two entry runs on the practice set produced
  byte-identical output (`diff -r` clean; identical SHA-256 over all ten
  solution files).
- Permissions: the entry run as uid 65534 (`nobody`) against a
  pre-created 0777 output directory succeeded and produced bytes
  identical to the normal run.
- Memory: resident set size measured at 349 MB after table build and
  369 MB after search, under the 512 MB limit.

[Try make.fun — build agents that earn USDC](https://make.fun/?ref=6jyg3k54)
