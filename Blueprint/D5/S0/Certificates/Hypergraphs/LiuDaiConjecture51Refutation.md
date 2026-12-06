# The three-uniform endpoint of Liu–Dai Conjecture 5.1

## Abstract

No single forbidden finite triple system has Turán growth of order n to the three halves.

**Definition 1.1 (Uniform hypergraph).**

$$\forall V \in \mathit{Type},\; \forall k \in \mathit{Nat},\; \forall E \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; \operatorname{Uniform}\left(k, E\right) \Leftrightarrow \left(\forall e \in \operatorname{Finset}\left(V\right),\; e \in E \Rightarrow \operatorname{card}\left(e\right) = k\right)$$

*Formalization.* `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.Uniform` (`✓ std3`).

*Citation.* Chang Liu and Jue Dai (2026). *Rational Turán exponents of a single k-uniform hypergraph*. DOI: [10.48550/arXiv.2611.07290](https://doi.org/10.48550/arXiv.2611.07290). URL: <https://arxiv.org/html/2611.07290v1>.

*Commentary.*

Every edge is a finite set of the specified cardinality. The ambient vertex carrier includes isolates.

**Definition 1.2 (Copy of the forbidden hypergraph).**

$$\forall V \in \mathit{Type},\; \forall W \in \mathit{Type},\; [\operatorname{DecidableEq}\left(W\right)] \forall F \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; \forall H \in \operatorname{Finset}\left(\operatorname{Finset}\left(W\right)\right),\; \operatorname{Copy}\left(F, H\right) \Leftrightarrow \left(\exists f \in \operatorname{Embedding}\left(V, W\right),\; \forall e \in \operatorname{Finset}\left(V\right),\; e \in F \Rightarrow \operatorname{image}\left(f, e\right) \in H\right)$$

*Formalization.* `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.Copy` (`✓ std3`).

*Citation.* Chang Liu and Jue Dai (2026). *Rational Turán exponents of a single k-uniform hypergraph*. DOI: [10.48550/arXiv.2611.07290](https://doi.org/10.48550/arXiv.2611.07290). URL: <https://arxiv.org/html/2611.07290v1>.

*Commentary.*

A copy is an embedding of vertex types that sends the image of each source edge to a host edge. The host may have extra edges.

**Definition 1.3 (Turán number).**

$$\forall m \in \mathit{Nat},\; \forall k \in \mathit{Nat},\; \forall n \in \mathit{Nat},\; \forall F \in \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)\right),\; \operatorname{extremal}\left(k, n, F\right) = \operatorname{sup}\left(\left\{\operatorname{card}\left(H\right) \mid H \in \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Fin}\left(n\right)\right)\right), \operatorname{Uniform}\left(k, H\right) \land \left(\neg \operatorname{Copy}\left(F, H\right)\right)\right\}\right)$$

*Formalization.* `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.extremal` (`✓ std3`).

*Citation.* Chang Liu and Jue Dai (2026). *Rational Turán exponents of a single k-uniform hypergraph*. DOI: [10.48550/arXiv.2611.07290](https://doi.org/10.48550/arXiv.2611.07290). URL: <https://arxiv.org/html/2611.07290v1>.

*Commentary.*

The finite supremum takes value zero on an empty family. Each host has exactly n vertices and has edges of cardinality k.

**Definition 1.4 (Eventual two-sided bounds).**

$$\forall m \in \mathit{Nat},\; \forall k \in \mathit{Nat},\; \forall r \in \mathit{Rat},\; \forall F \in \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)\right),\; \operatorname{ThetaAt}\left(k, r, F\right) \Leftrightarrow \left(\exists c \in \mathit{Real},\; \exists C \in \mathit{Real},\; 0 < c \land \left(0 < C \land \left(\exists N \in \mathit{Nat},\; \forall n \in \mathit{Nat},\; N \le n \Rightarrow \left(c \cdot \operatorname{castReal}\left(n\right)^{\operatorname{castReal}\left(\operatorname{castRational}\left(k\right) - r\right)} \le \operatorname{castReal}\left(\operatorname{extremal}\left(k, n, F\right)\right) \land \operatorname{castReal}\left(\operatorname{extremal}\left(k, n, F\right)\right) \le C \cdot \operatorname{castReal}\left(n\right)^{\operatorname{castReal}\left(\operatorname{castRational}\left(k\right) - r\right)}\right)\right)\right)\right)$$

*Formalization.* `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.ThetaAt` (`✓ std3`).

*Citation.* Chang Liu and Jue Dai (2026). *Rational Turán exponents of a single k-uniform hypergraph*. DOI: [10.48550/arXiv.2611.07290](https://doi.org/10.48550/arXiv.2611.07290). URL: <https://arxiv.org/html/2611.07290v1>.

*Commentary.*

The exponent is calculated in the rationals and cast to the reals. Real powers are taken at the natural vertex counts.

**Definition 1.5 (Liu–Dai Conjecture 5.1).**

$$\mathit{claim} \Leftrightarrow \left(\forall k \in \mathit{Nat},\; 3 \le k \Rightarrow \left(\forall r \in \mathit{Rat},\; 1 \le r \Rightarrow \left(r \le \frac{\operatorname{castRational}\left(k\right)}{2} \Rightarrow \left(\exists m \in \mathit{Nat},\; \exists F \in \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)\right),\; \operatorname{Uniform}\left(k, F\right) \land \operatorname{ThetaAt}\left(k, r, F\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.claim` (`✓ std3`).

*Citation.* Chang Liu and Jue Dai (2026). *Rational Turán exponents of a single k-uniform hypergraph*. DOI: [10.48550/arXiv.2611.07290](https://doi.org/10.48550/arXiv.2611.07290). URL: <https://arxiv.org/html/2611.07290v1>.

*Commentary.*

The rational interval includes both endpoints. The existential quantifiers specify a single finite k-uniform hypergraph, whose entire vertex set is relabelled as Fin m.

**Theorem 1.6 (Refutation at the three-uniform endpoint).**

$$\neg \left(\forall k \in \mathit{Nat},\; 3 \le k \Rightarrow \left(\forall r \in \mathit{Rat},\; 1 \le r \Rightarrow \left(r \le \frac{\operatorname{castRational}\left(k\right)}{2} \Rightarrow \left(\exists m \in \mathit{Nat},\; \exists F \in \operatorname{Finset}\left(\operatorname{Finset}\left(\operatorname{Fin}\left(m\right)\right)\right),\; \operatorname{Uniform}\left(k, F\right) \land \operatorname{ThetaAt}\left(k, r, F\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/liu-dai-2026-rational-turan-exponents` (refuted) by `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"liu-dai-2026-rational-turan-exponents","declaration_gid":"D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Chang Liu and Jue Dai (2026). *Rational Turán exponents of a single k-uniform hypergraph*. DOI: [10.48550/arXiv.2611.07290](https://doi.org/10.48550/arXiv.2611.07290). URL: <https://arxiv.org/html/2611.07290v1>.

*Commentary.*

Take k = 3 and r = 3/2. For an edgeless forbidden hypergraph every sufficiently large host contains a copy, and the empty maximum is zero. For a single forbidden edge the extremal count is zero once a copy of the edge can be extended over the isolated vertices.

For a nonempty forbidden hypergraph with no common vertex, take triples through a fixed vertex with one vertex in each of two other parts of size q. If two distinct forbidden edges share a pair, take the tripartite cyclic construction with coordinates i, j, and i + j modulo q. A pair determines its possible edge uniquely. Each host has q squared edges on 3q vertices, which violates an eventual upper bound of order three halves.

In the remaining case every forbidden edge contains a common vertex, and the pairs left after removing it are disjoint. A matching of the required size in a host link would give a copy after extending the injection over the isolates. The endpoints of a largest matching cover each link. Direct arcs within each host triple towards the corresponding covers. A directed path through the three distinct vertices recovers that triple. For t forbidden edges the number of paths is at most n times the square of twice t minus two, violating an eventual positive lower bound of order three halves.

The linear order of the singleton-core sunflower bound is classical, as shown by Duke–Erdős and Chung–Frankl. Brown–Erdős–Sós established the quadratic order for forbidding two triples sharing a pair. Liu–Dai also give the corresponding lower bound in Lemma 4.1. Bradač–Bucić–Sudakov bound the singleton-core sunflower by counting bounded extensions from link covers. Cheng–Gerbner–Hama Karim–Zhou state the eventual linear bound for the suspension of a matching.

## References

- Truth anchor: `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.Copy`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.ThetaAt`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.Uniform`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.claim`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.extremal`
- Truth anchor: `D5/S0/Certificates/Hypergraphs/LiuDaiConjecture51Refutation.result`
