# Real stability of the marked clique polynomial

## Abstract

The marked clique polynomial is real stable exactly when the mark is empty and the ordinary clique polynomial has only real roots. Stable examples with an empty mark show that neither vertex connectivity nor chordality is necessary.

**Theorem 1.1 (An empty mark and real-rootedness characterize stability).**

$$\forall \{V : Type\} [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall B \in \operatorname{Finset}\left(V\right),\; \operatorname{RealStable}\left(\left(C_{B}\right)\left(G\right)\right) \Leftrightarrow (B = \emptyset \land (\forall x \in \mathbb{C},\; \left(C_{\emptyset}\right)\left(G, x, 0\right) = 0 \Rightarrow \operatorname{Complex.im}\left(x\right) = 0))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.realStable_C_B_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* H. Teimoori Faal (2026). *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*. DOI: [10.48550/arXiv.2602.24151](https://doi.org/10.48550/arXiv.2602.24151). URL: <https://arxiv.org/abs/2602.24151v1>.

*Commentary.*

For a finite simple graph G and a subset B of its vertices, C_B(G) denotes the clique polynomial of Definition 2.1, including the empty clique. The notation C_B(G,x,y) gives its evaluation. Remark 2.2 identifies the empty-mark case with the ordinary clique polynomial. Real stability requires a nonzero polynomial that does not vanish when both variables are in the open upper half-plane, as in Definition 2.4. See `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.C_B` and `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.RealStable`.

Set p(x) = C_B(G,x,i). The empty clique gives p(0) = 1, and the singleton cliques give Im p′(0) = |B| because a marked vertex contributes i and an unmarked vertex contributes 1. The logarithmic derivative p′(0)/p(0) is the sum of −1/ρ over the roots ρ counted with multiplicity. Each term has imaginary part Im ρ / |ρ|². If |B| is positive, some root has positive imaginary part, giving a zero with both x and y in the open upper half-plane.

For the empty mark, the polynomial is independent of y and has real coefficients. A nonreal root below the real axis has a conjugate root above it. Thus excluding upper-half-plane roots is equivalent to requiring every complex root to be real. The value at x = 0 is one, including for the graph with no vertices.

**Definition 1.2 (The two proposed necessities at a specified mark).**

$$claim \Leftrightarrow ((\forall r \in \mathbb{N},\; \forall (V : Type) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall B \in \operatorname{Finset}\left(V\right),\; 1 \le r \Rightarrow \left(\operatorname{SimpleGraph.CliqueFree}\left(G, r + 3\right) \Rightarrow \left(\operatorname{RealStable}\left(\left(C_{B}\right)\left(G\right)\right) \Rightarrow \left(\operatorname{RConnected}\left(G, r\right) \Rightarrow \operatorname{Chordal}\left(G\right)\right)\right)\right)) \lor (\forall r \in \mathbb{N},\; \forall (V : Type) [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)], \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall B \in \operatorname{Finset}\left(V\right),\; 1 \le r \Rightarrow \left(\operatorname{SimpleGraph.CliqueFree}\left(G, r + 3\right) \Rightarrow \left(\operatorname{RealStable}\left(\left(C_{B}\right)\left(G\right)\right) \Rightarrow \left(\operatorname{Chordal}\left(G\right) \Rightarrow \operatorname{RConnected}\left(G, r\right)\right)\right)\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.claim` (`✓ std3`).

*Citation.* H. Teimoori Faal (2026). *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*. DOI: [10.48550/arXiv.2602.24151](https://doi.org/10.48550/arXiv.2602.24151). URL: <https://arxiv.org/abs/2602.24151v1>.

*Commentary.*

The first question of Open Problem 1 in Section 7 asks whether r-connectivity and chordality are necessary. Each implication ranges over all positive r, finite simple graphs and specified marks B. It assumes clique exclusion, real stability and the other graph condition. The disjunction asserts that at least one of the two implications holds universally.

**Theorem 1.3 (Stable examples without chordality or vertex connectivity).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result` (`✓ std3`). ∎

*Resolves.* `Problems/teimoori-faal-2026-b-restricted-clique-real-stability-necessity` (refuted) by `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"teimoori-faal-2026-b-restricted-clique-real-stability-necessity","declaration_gid":"D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* H. Teimoori Faal (2026). *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*. DOI: [10.48550/arXiv.2602.24151](https://doi.org/10.48550/arXiv.2602.24151). URL: <https://arxiv.org/abs/2602.24151v1>.

*Commentary.*

Each universal implication in `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.claim` has a counterexample with the permitted mark B = ∅. The two fixed values of r suffice to refute their disjunction.

At r = 2, the four-cycle stays connected after deletion of at most one vertex. It has too few vertices for a five-clique and its four-cycle lacks a chord. The empty clique, four vertices and four edges give 1 + 4x + 4x² = (1 + 2x)², whose sole root is real.

At r = 1, the edgeless graph on two vertices is disconnected even with no deletions. It is chordal because it has no cycles, and has too few vertices for a four-clique. The empty clique and the two vertices give 1 + 2x, again with a real root. The classification gives real stability in both examples.

The second question of Open Problem 1 asks for an unstable polynomial on an r-connected, K_{r+3}-free, nonchordal graph. For every r ≥ 1 the join of a four-cycle with a complete graph on max(r − 2, 0) vertices gives such a graph when one cycle vertex is marked. See `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.result`.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.C_B`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.RealStable`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.result`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.realStable_C_B_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result`
- Dependency: [D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable](FaalNonStable.md)
