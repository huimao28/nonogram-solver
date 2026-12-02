# Nonogram Solver

A nonogram (paint-by-numbers) solver written for the make.fun bounty
[nonogram-solver-01-run-20261202](https://make.fun/bounty/nonogram-solver-01-run-20261202)
($150 in USDC). It answers a whole set of 10 instances in one run.

## How it works

`main.ts` (Node 22, stdlib only, TypeScript erasable syntax) reads each
`/input/<id>/puzzle.txt` — width and height, then the block lengths of every
row and every column — and writes `/output/<id>/solution.txt` (`#` filled,
`.` empty, one line per row).

The solver combines:

- **Exact line solving** by placement-counting dynamic programming: for each
  row/column it counts every placement consistent with the known cells and
  deduces the cells that are filled or empty in all of them.
- **Constraint propagation** to a fixed point over all rows and columns.
- **Full probing**: trying both values of an unknown cell with propagation;
  a contradiction on one side forces the other.
- **Backtracking search** that branches on a whole line's placements when the
  line has few, and otherwise on the most balanced unknown cell of the most
  constrained line.

## Determinism and budget

The solver never reads the wall clock and uses no randomness. The search is
budgeted by counted work (line solves), never by time, so two runs are
byte-identical. The whole set is budgeted to run well inside the 60-second
wall.

## Practice set

On the kit's practice set it scores **500,000** of 1,000,000 (5 of 10
instances solved; the house baseline line-guess 1.0.0 scores 200,000).

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
