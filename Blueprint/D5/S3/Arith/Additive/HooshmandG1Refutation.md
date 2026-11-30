# Hooshmand's §1.4(g1)

## Abstract

The rational parabola has left difference length two and two infinite right subindices.

**Definition 1.1 (Left differences).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \operatorname{leftDiff}\left(A\right) = A^{-1} \cdot A$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.leftDiff` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The product A⁻¹A uses pointwise set inversion and multiplication.

**Definition 1.2 (Iterated left differences).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), (\operatorname{iter}\left(A, 0\right) = A) \land (\forall (n: \mathbb{N}), \operatorname{iter}\left(A, n + 1\right) = \operatorname{leftDiff}\left(\operatorname{iter}\left(A, n\right)\right))$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.iter` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The zeroth iterate is A. Each successor applies left differences to the preceding subset.

**Definition 1.3 (Union of positive iterates).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \operatorname{positiveUnion}\left(A\right) = \{g: G \mid \exists (n: \mathbb{N}), (0 < n) \land (g \in \operatorname{iter}\left(A, n\right))\}$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.positiveUnion` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The paper takes the union from index one onward.

**Definition 1.4 (Unique product representations).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \forall (B: \operatorname{Set}\left(G\right)), \operatorname{direct}\left(A, B\right) \Leftrightarrow (\operatorname{Injective}\left(\Lambda p: \operatorname{Subtype}\left(A\right) \times \operatorname{Subtype}\left(B\right), \operatorname{val}\left(p.1\right) \cdot \operatorname{val}\left(p.2\right)\right))$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.direct` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The domain is the product of the subtypes A and B. Injectivity is exactly uniqueness of the ordered representation of an element of AB.

**Theorem 1.5 (Collision criterion for right products).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \forall (B: \operatorname{Set}\left(G\right)), \operatorname{direct}\left(A, B\right) \Leftrightarrow (\forall (b: G), (b \in B) \Rightarrow (\forall (c: G), (c \in B) \Rightarrow ((b \cdot c^{-1} \in \operatorname{leftDiff}\left(A\right)) \Rightarrow (b = c))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandG1Refutation.direct_iff_no_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

For any group and subsets A and B, the ordered multiplication map on A × B is injective exactly when b c⁻¹ ∈ A⁻¹A implies b = c for all b, c ∈ B. Given an equality a b = a′ c, multiplying by a⁻¹ on the left and c⁻¹ on the right gives b c⁻¹ = a⁻¹a′. Conversely, such an expression for b c⁻¹ yields a b = a′ c. Eq. (1) states the paper’s criterion for nonempty subsets.

**Definition 1.6 (Inclusion-maximal direct subset).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \forall (B: \operatorname{Set}\left(G\right)), \operatorname{rightSubfactor}\left(A, B\right) \Leftrightarrow ((\operatorname{direct}\left(A, B\right)) \land (\forall (C: \operatorname{Set}\left(G\right)), (B \subseteq C) \Rightarrow ((\operatorname{direct}\left(A, C\right)) \Rightarrow (C \subseteq B))))$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.rightSubfactor` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

A right subfactor is a subset B giving a direct product AB and maximal under inclusion among subsets with that property.

**Definition 1.7 (Cardinalities of right subfactors).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \operatorname{cardinalSpectrum}\left(A\right) = \{c: \operatorname{Cardinal} u \mid \exists (B: \operatorname{Set}\left(G\right)), (\operatorname{rightSubfactor}\left(A, B\right)) \land (\Vert B\Vert = c)\}$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.cardinalSpectrum` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

Each element is the cardinality of the subtype of one actual right subfactor.

**Definition 1.8 (Right upper subindex).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \operatorname{upperRight}\left(A\right) = \operatorname{sSup}\left(\operatorname{cardinalSpectrum}\left(A\right)\right)$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.upperRight` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The supremum is over the right subfactor cardinalities.

**Definition 1.9 (Right lower subindex).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), \operatorname{lowerRight}\left(A\right) = \operatorname{sInf}\left(\operatorname{cardinalSpectrum}\left(A\right)\right)$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.lowerRight` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The infimum is over the same set of cardinalities.

**Definition 1.10 (Finite difference length and right subindices).**

$$\operatorname{claim} = (\forall (G: \operatorname{Type} 0) [\operatorname{Group}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), (\operatorname{positiveUnion}\left(A\right) = \operatorname{univ}\left(G\right)) \Rightarrow ((\exists (n: \mathbb{N}), \operatorname{IsLeast}\left(\{k: \mathbb{N} \mid \operatorname{iter}\left(A, k\right) = \operatorname{iter}\left(A, k + 1\right)\}, n\right)) \Rightarrow ((\operatorname{upperRight}\left(A\right) < \operatorname{aleph}_{0}) \lor (\operatorname{lowerRight}\left(A\right) < \operatorname{aleph}_{0}))))$$

*Formalization.* `D5/S3/Arith/Additive/HooshmandG1Refutation.claim` (`✓ std3`).

*Citation.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The quantifiers are over groups on types in universe zero and over all their subsets. The least stabilization index is a natural number when consecutive iterates agree at any finite index. If A is empty, every iterate is empty by induction, whereas the group contains its identity. Thus the hypothesis about the positive union enforces the source’s nonemptiness condition. A cardinal is finite exactly when it is below ℵ₀.

**Theorem 1.11 (The rational parabola refutes the implication).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandG1Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/hooshmand-2026-g1-refutation` (refuted) by `D5/S3/Arith/Additive/HooshmandG1Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hooshmand-2026-g1-refutation","declaration_gid":"D5/S3/Arith/Additive/HooshmandG1Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

Take the additive rational plane, viewed as a multiplicative group, and the graph of t ↦ t². A left difference with first coordinate d has second coordinate (t + d)² − t². The translated square criterion in HooshmandProblem214b.exists_add_sq_sub_sq_eq_iff gives every second coordinate for d ≠ 0, and gives zero at d = 0. The difference of this region with itself is the entire plane. For each d one can choose r from 1 and 2 with d + r ≠ 0, and use the difference of (d + r, e) and (r, 0). The point (1, 0) distinguishes the first iterate from the parabola. The point (0, 1) distinguishes the second from the first. Every later iterate is the full plane, so the positive union is the full plane and the least stabilization index is two. Multiplicative product collisions occur whenever distinct choices have different first coordinates. At a fixed first coordinate the only possible collision comes from equal choices. Thus the maximal direct subsets are exactly the full vertical fibers. Each is in bijection with ℚ, so the actual cardinal spectrum is the singleton {ℵ₀} and its supremum and infimum both equal ℵ₀.

## References

- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.cardinalSpectrum`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.claim`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.direct`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.direct_iff_no_collision`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.iter`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.leftDiff`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.lowerRight`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.positiveUnion`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.result`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.rightSubfactor`
- Truth anchor: `D5/S3/Arith/Additive/HooshmandG1Refutation.upperRight`
- Dependency: [D5/S3/Arith/Additive/HooshmandProblem214b](HooshmandProblem214b.md)
