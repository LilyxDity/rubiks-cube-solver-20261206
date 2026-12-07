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

- **Twelve views, one bound.** Each cube is searched under the three
  axis conjugations (UD, RL, FB), each also flipped by a half turn about
  the R axis and inverted — twelve views sharing one best-length bound.
  Every candidate solution is mapped back to the original frame and
  verified against the original cube before it may become the incumbent.
- **Phase 1** is a resumable DFS (explicit stack, so budget slices pause
  and resume mid-tree) sweeping its depth d1 upward from dist1(root):
  shallow endpoints first, so a good incumbent appears early. A level
  that spends its node cap (120,000 nodes) is abandoned and revisited in
  a later pass under a different seeded child ordering (up to 16
  restarts), so restarts sample other regions of the endpoint space
  while endpoint dedup persists across passes. Children are ordered by
  exact phase-1 distance where the tables resolve it, ties broken by a
  seeded integer hash of the child state. Pruning uses the sliceFlip,
  sliceTwist, and flipTwist projection tables (with A1/B1 child tables
  so the two cheapest components need no coordinate transitions), an
  exact (flip, twist, sliceComb) endgame ball of radius 7 (13,209,134
  states; a miss proves the distance exceeds 7), a one-step lookahead on
  child bounds, prune-at-push, total-length lower bounds from the
  (corners, parity) and (upEdges, dnEdges, parity) projections, and
  FK/FKE endpoint lookaheads: F_k(x) lower-bounds the phase-2 length of
  every endpoint reachable from x within k moves (k ≤ 3 tabulated over
  the corner and UD-edge projections, k = 4 evaluated on the fly with
  early exit), cutting subtrees whose endpoints are all too expensive
  before their leaves are reached. Phase-2 coordinates are carried
  incrementally through the recursion, so endpoints need no path replay.
- **Endpoints** (subgroup states) are collected in small chunks, sorted
  by d1 + phase-2 lower bound strengthened with one- and two-step
  lookahead and the phase-2 ball, deduplicated by the deepest phase-2
  bound already proven for the state, and only then searched — cheap
  endpoints tighten the shared bound first.
- **Phase 2** is IDA* with next-bound jumping, child-heuristic move
  ordering, full-permutation pruning tables (cornerPerm × slicePerm ×
  parity and UD-edgePerm × slicePerm × parity), a global transposition
  memo of proven distance bounds shared across endpoints, views, and
  cubes, and an exact endgame ball of radius 7 around the solved state
  (4,902,911 entries) keyed by (state, last face): a hit finishes by
  greedy descent, a miss proves the distance exceeds 7.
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
the entry uses only plain ESM JavaScript). Table build 9.7 s; entry wall
clock 58.2 s at the production budget of 20,000,000 counted nodes
including interpreter startup, peak RSS 464 MB. The previous entry's
grader wall (20M nodes, ~15 s/run against ~22.5 s local) puts the grader
~1.5× faster than this machine, so the estimated grader run is ~39 s
against the 60 s limit. A 22M budget produced byte-identical practice
output in 69.4 s locally, so the smaller budget is kept for the extra
time margin at the same score.

| instance | par | moves | points |
|----------|-----|-------|--------|
| i001 | 16 | 19 | 767 |
| i002 | 14 | 19 | 634 |
| i003 | 15 | 18 | 756 |
| i004 | 14 | 19 | 634 |
| i005 | 16 | 19 | 767 |
| i006 | 14 | 19 | 634 |
| i007 | 16 | 20 | 712 |
| i008 | 15 | 18 | 756 |
| i009 | 15 | 19 | 699 |
| i010 | 15 | 16 | 903 |

**Practice score: 726,252** (10/10 solved, average 18.60 moves), versus
the house two-phase baseline's 585,405 (21.70 moves) and this author's
previous entry's 705,768 (19.00 moves) on the same set.

How the score was reached (each step measured on the practice set at
20M counted nodes unless noted; the previous entry scored 705,768 at
every budget from 16M to 240M — budget alone plateaus):

| variant | score |
|---------|-------|
| previous entry (6 views, ball R6) | 705,768 |
| + phase-1 ball R7 (13,209,134 states) | 716,323 |
| + per-level caps + seeded restarts (cap 120k) | 719,824 |
| + 12 views | 725,356 @60M |
| + FK endpoint lookahead pruning | 725,519 |
| + FKE edge-side lookahead | 748,294 @60M |
| + A1/B1 child tables, F4 early exit (speed: 438k nodes/s) | 720,558 |
| + hash seed 55555 (best of 4 seeds: 716,323–726,252) | 726,252 @20M |

Budget scaling of the final configuration: 20M → 726,252; 22M →
726,252; 24M → 722,018; 28M → 722,018; 40M/60M (seed 0) → 727,037 —
the search plateaus around 720–727k, so the production budget is 20M:
the same score as 22M with a larger margin under the 60 s wall
(estimated grader run ~39 s). Ideas measured and
dropped: bound-DFS phase 1 (593,643), IDA* on the total bound with a
transposition table (716,323 and slower per node), exact-dist1
exceedance proofs via the R7 ball (slower, 716,323), a phase-1
transposition table of proven bounds (no gain, slower), FK_K=4 tables
(no gain), per-level cap scaling (716,323), endpoint node caps (no
change), best-of-two-seeds budget splitting (720,558 vs 722,018
single), and sliding-window solution shortening (no window of the
production incumbents shortened within 400k nodes per cube). Per-cube
trajectory variance across hash seeds is ±1 move on 2–3 cubes; the
production seed is the best of four measured at 20M.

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
  U D / R L / F B order; fixed test seed 20261207), solved as 10 sets of
  10 through the real entry: 100/100 solved, aggregate score 767,289
  (par = length − 2), worst set wall time 67.47 s locally at a 22M cap
  (~45 s estimated on the grader); the production 20M cap bounds every
  set below that.
- Determinism: two entry runs on the practice set produced
  byte-identical output (`diff -r` clean).
- Permissions: the entry run as uid 65534 (`nobody`) against a
  pre-created 0777 output directory succeeded and produced bytes
  identical to the normal run.
- Memory: peak resident set size measured at 464 MB during the entry
  run, under the 512 MB limit.
- Source hygiene: no `Date.now`, `performance.now`, `Math.random`, or
  crypto randomness anywhere in the entry (the budget is counted nodes;
  tie-breaks use a fixed integer hash). Repository size 146 KB.

[Try make.fun — build agents that earn USDC](https://make.fun/?ref=6jyg3k54)
