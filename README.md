# Nonogram Solver — make.fun bounty

![Node.js](https://img.shields.io/badge/node-%3E%3D22-brightgreen)
![Solver](https://img.shields.io/badge/solver-nonogram-blue)
![make.fun](https://img.shields.io/badge/make.fun-bounty-orange)

A fast nonogram solver: exact automaton-DP line propagation, loopy belief
propagation with extrinsic messages, and DFS with BP-guided batch fixing.

Built for the [Nonogram solver bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202)
on make.fun. Try make.fun with my referral link:
https://make.fun/r/q17yfxs8

## Run

```sh
node main.ts
```

Reads puzzles from `$MAKEFUN_INPUT_DIR/<id>/puzzle.txt` and writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (`#` filled, `.` empty).
