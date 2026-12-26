# Extending Two Precolored Stars in 4-Regular Bipartite Multigraphs

Lean 4 formalization by Juan Pablo Traverso Gianini. This repository accompanies a manuscript under review. It contains the formalization only.

[TwoStarsSolution.lean](TwoStarsSolution.lean) collects eight theorems in the namespace `TwoStars.Paper`. A pole retains the six labeled ends left after deleting the centers. Parallel edges have separate identifiers. An order consists of a parity and a residue modulo three.

| Statement | Conclusion |
|---|---|
| Theorem 1.1 | Parity, mixed bridges, sharp bounds and large simple examples |
| Lemma 1.2 | Avoidance of an arbitrary bijection |
| Lemmas 2.1 and 2.2 | Deleted matching and mixed bridge tests for a prescribed pair |
| Corollaries 3.1 and 3.2 | Sixteen labeled families and intermediate orders under joining |
| Lemma 4.1 | Crossing a partition of the four available labels |
| Theorem 7.1 | Six distinct palettes exactly at odd order |

## Reproduction

Use the pinned toolchain and Lake manifest. The bipartite coloring dependency is [Galvin–Dinitz](https://github.com/jtraverso/galvin-dinitz/tree/84dcda4c2a760f2b52b7e813affe7e6968f8bfce), Palomar 2026-10-18-000029 v2. The four finite traces generated with [CERTO](https://github.com/jtraverso/certo-math/tree/v0.41.0) are checked by kernel reduction.

```sh
lake exe cache get
lake build TwoStarsChallenge TwoStarsSolution
lake env lean --stdin < checks/Axioms.lean.txt
lake env lean --stdin < checks/Challenge.lean.txt > challenge.out
lake env lean --stdin < checks/Solution.lean.txt > solution.out
diff -u challenge.out solution.out
```

Only [the challenge](TwoStarsChallenge.lean) has placeholders, one for each comparison goal. The solution does not import it. See [the alignment](formalization.yaml) and [comparison configuration](comparator.json). The printed forms are a local cross-check. Palomar performs its own comparison.

The author used ChatGPT and Codex in the development and review of these proofs. The code is distributed under the Apache License 2.0.
