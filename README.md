# Extending Two Precolored Stars in 4-Regular Bipartite Multigraphs

Lean 4 formalization by Juan Pablo Traverso Gianini, accompanying [Preprint 1.0](https://doi.org/10.5281/zenodo.25645081). The [paper repository](https://github.com/jtraverso/two-precolored-stars) contains both language editions and the formal companion. This second edition of the formalization expands the descriptions of six results. All eight Lean statements and their proofs are unchanged.

## Which orders extend?

Let two adjacent vertices of a finite 4-regular bipartite multigraph be joined by a single edge. Delete the vertices and keep the three exposed ends, or *ports*, on each side. Write $K$ for this pole. Port labels distinguish ends even when they meet the same vertex. Parallel edges have separate identifiers.

In a proper four-edge coloring of the original graph, each of the two triples of ports carries the same three colors, since the edge joining the deleted vertices takes the fourth color. Matching equal colors determines a permutation from the left labels to the right labels. Let $O(K)$ consist of the permutations obtained in this way. The [Lean statements](TwoStarsSolution.lean) encode each permutation by its parity and an index modulo three.

**Theorem 1.1.** When the ordinary interior is connected, at least two even and two odd orders extend. Exactly four orders extend if and only if a bridge of the interior separates the six ports into two triples, each with labels from both sides. Otherwise at least five extend. Arbitrarily large simple examples attain each of the three possible counts.

**Lemma 1.2.** Assume the ordinary interior is connected. For every prescribed bijection $\sigma$, a single proper four-edge coloring of the original graph satisfies $c(L_i)\ne c(R_{\sigma(i)})$ for all three left labels $i$ simultaneously.

### One specified pair

**Lemma 2.1.** A left port $L_i$ and a right port $R_j$ have equal colors in some extension exactly when deleting their two interior endpoints leaves a perfect matching on the remaining vertices. This equivalence also holds for a disconnected interior.

**Lemma 2.2.** In a connected interior, the pair $L_i,R_j$ is absent from every extending order exactly when removing an interior bridge leaves the other two left ports together with $R_j$ in one component, and $L_i$ together with the other two right ports in the other. For example, the split $L_1,L_2,R_0$ against $L_0,R_1,R_2$ forbids $L_0$ from pairing with $R_0$.

### Families and joins

**Corollary 3.1.** The possible labeled families for connected interiors are the following. Each occurs in a simple example with at least $n$ interior vertices on each side for every positive integer $n$.

| Extending orders | Family | Number of labeled families |
|---|---|---:|
| 6 | All permutations | 1 |
| 5 | Omit a single permutation | 6 |
| 4 | Omit both permutations that send a specified left label to a specified right label | 9 |

**Corollary 3.2.** Let $K,J$ be two such connected poles. Glue the right ports of $K$ to the left ports of $J$ by any bijection $h$, and prescribe any outer order $π$. At least

$$\max\{2,\ |O(K)|+|O(J)|-6\}$$

distinct intermediate orders work. An intermediate order $f$ is the permutation realized on $K$. To count it, we need proper colorings on both poles that agree at every join and pair the outer ports according to $π$. The order $g$ on $J$ must satisfy $g(h(f(i)))=π(i)$ for every left label $i$. Multiple colorings witnessing the same $f$ count once.

## Five ports against one

**Lemma 4.1.** Consider a finite connected bipartite piece with five labeled left ports. Counting these ports gives degree four at every left vertex. The ordinary edges give degree three at a single right vertex $b$ and degree four at all other right vertices. Set aside any one label $d$ and split the remaining four labels into two nonempty parts.

Some pair of labels, one from each part, admits a proper four-edge coloring in which the color missing at $b$ occurs on precisely the selected pair among the five ports. If either selected port is removed, the four remaining ports have distinct colors. The port labeled $d$ stays in the coloring throughout.

## Six distinct palettes

**Theorem 7.1.** In a finite connected bipartite multigraph with exactly six vertices of degree two and all others of degree four, the six degree-two vertices can have pairwise distinct sets of incident colors in a proper four-edge coloring if and only if the graph has an odd number of vertices.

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
