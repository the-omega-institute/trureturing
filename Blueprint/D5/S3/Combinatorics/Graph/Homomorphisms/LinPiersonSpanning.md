# Spanning for Lin–Pierson H-chromatic symmetric functions

## Abstract

For a finite point-determining target, the coefficient rows of the H-chromatic labeling sum span in every degree up to the target order. The proportion of spanning target isomorphism classes in Lin and Pierson's Question 4.2.10 tends to one, with an explicit bound on the exceptional proportion.

**Theorem 1.1 (Sumner's deletion theorem).**

$$\forall V : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(V\right), \operatorname{Finite}\left(V\right) \land \operatorname{Nonempty}\left(V\right) \land \operatorname{PointDetermining}\left(G\right) \longrightarrow \exists v : V, \operatorname{PointDetermining}\left(\operatorname{induce}\left(G, \{ w : V \mid w \neq v \}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.exists_delete_vertex_neighborSet_injective` (`✓ std3`). ∎

*Citation.* David P. Sumner (1973). *Point determination in graphs*. DOI: [10.1016/0012-365X(73)90109-X](https://doi.org/10.1016/0012-365X(73)90109-X). URL: <https://doi.org/10.1016/0012-365X(73)90109-X>.

*Commentary.*

Sumner proved the deletion theorem for finite simple graphs. The Lean proof selects at most one fewer separating neighborhood coordinates than vertices. Deleting a vertex outside those coordinates preserves separation.

**Theorem 1.2 (Induced bases of prescribed positive order).**

$$\forall V : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(V\right), \forall k : \mathbb{N}, \operatorname{Finite}\left(V\right) \land \operatorname{PointDetermining}\left(G\right) \land 0 < k \land k \leq \lvert V \rvert \longrightarrow \exists s : \operatorname{Finset}\left(V\right), \lvert s \rvert = k \land \operatorname{PointDetermining}\left(\operatorname{induce}\left(G, s\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.exists_induce_card_neighborSet_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* David P. Sumner (1973). *Point determination in graphs*. DOI: [10.1016/0012-365X(73)90109-X](https://doi.org/10.1016/0012-365X(73)90109-X). URL: <https://doi.org/10.1016/0012-365X(73)90109-X>.

*Commentary.*

Repeat deletion to reach the requested order. Induction takes place inside the induced graph on the vertices retained so far.

**Definition 1.3 (Ordinary homomorphism row).**

$$\forall V, W : \operatorname{Type}, \forall H : \operatorname{SimpleGraph}\left(W\right), \forall G : \operatorname{SimpleGraph}\left(V\right), \forall n : \mathbb{N}, \operatorname{Finite}\left(V\right) \longrightarrow \forall p : \operatorname{Partition}\left(n\right), \operatorname{homRow}\left(H, G, n, p\right) = \operatorname{natCard}\left(\{ f : V \to W \mid G \leq \operatorname{comap}\left(H, f\right) \land \operatorname{fiberSizes}\left(f\right) = \operatorname{parts}\left(p\right) \}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.homRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coordinate uses natural cardinality, cast to the rational numbers, for adjacency-preserving functions whose nonempty fiber cardinalities give the multiset of parts. Natural cardinality is zero for an infinite set of functions.

**Definition 1.4 (Exact pullback row).**

$$\forall V, W : \operatorname{Type}, \forall H : \operatorname{SimpleGraph}\left(W\right), \forall G : \operatorname{SimpleGraph}\left(V\right), \forall n : \mathbb{N}, \operatorname{Finite}\left(V\right) \longrightarrow \forall p : \operatorname{Partition}\left(n\right), \operatorname{fullRow}\left(H, G, n, p\right) = \operatorname{natCard}\left(\{ f : V \to W \mid \operatorname{comap}\left(H, f\right) = G \land \operatorname{fiberSizes}\left(f\right) = \operatorname{parts}\left(p\right) \}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.fullRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Equality of the pullback with the source means that the map preserves and reflects adjacency. The coordinate again uses natural cardinality cast to the rationals.

**Theorem 1.5 (Equality of the two rational row spans).**

$$\forall V, W : \operatorname{Type}, \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, \operatorname{Finite}\left(V\right) \land \operatorname{Finite}\left(W\right) \longrightarrow \operatorname{span}_{\mathbb{Q}}\left(\{ \operatorname{homRow}\left(H, G, n\right) \mid G : \operatorname{SimpleGraph}\left(V\right) \}\right) = \operatorname{span}_{\mathbb{Q}}\left(\{ \operatorname{fullRow}\left(H, G, n\right) \mid G : \operatorname{SimpleGraph}\left(V\right) \}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.span_homRow_eq_span_fullRow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Group homomorphisms by their pullback graph on the labeled source vertex set. The ordinary row is the sum of exact rows over those supergraphs. The coefficient of the source's own row is one, so descending induction recovers each exact row.

**Definition 1.6 (Spanning in partition coordinates).**

$$\forall W : \operatorname{Type}, \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, \operatorname{Spans}\left(H, n\right) \iff \operatorname{span}_{\mathbb{Q}}\left(\{ \operatorname{homRow}\left(H, G, n\right) \mid G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right) \}\right) = \mathbb{Q}^{\operatorname{Partition}\left(n\right)}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.Spans` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sources range over all simple graphs on the fixed labeled vertex set. The ambient space consists of all rational rows indexed by the partitions of the degree.

**Theorem 1.7 (Point-determining targets span).**

$$\forall W : \operatorname{Type}, \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, \operatorname{Finite}\left(W\right) \land \operatorname{PointDetermining}\left(H\right) \land n \leq \lvert W \rvert \longrightarrow \operatorname{Spans}\left(H, n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.spans_of_neighborSet_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a partition with k parts, take a point-determining induced base of order k and blow up its vertices by the individual part sizes. Its exact row has a positive entry at the chosen partition. Any fiber multiset with at most k parts that occurs must equal that partition. Descending induction on the number of parts gives all standard coordinate vectors. The empty graph supplies the degree-zero case.

**Definition 1.8 (Representative exponent vector).**

$$\forall n : \mathbb{N}, \forall m : \mathbb{N}, n \leq m \longrightarrow \forall p : \operatorname{Partition}\left(n\right), \forall i : \operatorname{Fin}\left(m\right), \operatorname{partitionExponent}\left(m, p\right)\left(i\right) = \operatorname{get}\left(\operatorname{toList}\left(\operatorname{replicate}\left(m - \operatorname{length}\left(p\right), 0\right) + \operatorname{parts}\left(p\right)\right), i\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.partitionExponent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Pad the multiset of positive parts with as many zeros as the target order minus the number of parts, using natural subtraction. Read the entries of the multiset's chosen list representative using the finite label indices.

**Definition 1.9 (Factorial scale of a monomial coefficient).**

$$\forall n : \mathbb{N}, \forall m : \mathbb{N}, \forall p : \operatorname{Partition}\left(n\right), \operatorname{monomialScale}\left(m, p\right) = (m - \operatorname{length}\left(p\right))! \cdot \prod_{j \in \operatorname{support}\left(p\right)} \operatorname{multiplicity}\left(j, p\right)!$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.monomialScale` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Commentary.*

The length is the number of parts, with multiplicity. The product uses the factorial of each positive part multiplicity. When the part count fits the target, the remaining factorial counts permutations of unused labels as in Eagles et al. Natural subtraction extends the definition to all orders.

**Definition 1.10 (H-chromatic labeling sum).**

$$\forall W : \operatorname{Type}, \operatorname{Finite}\left(W\right) \longrightarrow \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, \forall G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{hChromatic}\left(H, G\right) = \sum_{f : \operatorname{Hom}\left(G, H\right)} \sum_{e \in \operatorname{Equiv}\left(W, \operatorname{Fin}\left(\lvert W \rvert\right)\right)} \prod_{v \in \operatorname{Fin}\left(n\right)} x_{e\left(f\left(v\right)\right)}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.hChromatic` (`✓ std3`).

*Citation.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

The homomorphism sum ranges over maps from the labeled source to the fixed target. Each map contributes one product of variables per bijective labeling of the target. Lin and Pierson define the labeling sum in Section 1. Here the vertex set is finite and the coefficients are rational.

**Theorem 1.11 (Coefficient equals the scaled fiber count).**

$$\forall W : \operatorname{Type}, \operatorname{Finite}\left(W\right) \longrightarrow \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, n \leq \lvert W \rvert \longrightarrow \forall G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \forall p : \operatorname{Partition}\left(n\right), \operatorname{coeff}\left(\operatorname{hChromatic}\left(H, G\right), \operatorname{partitionExponent}\left(\lvert W \rvert, p\right)\right) = \operatorname{monomialScale}\left(\lvert W \rvert, p\right) \cdot \operatorname{homRow}\left(H, G, n, p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.coeff_hChromatic_eq_scale_mul_homRow` (`✓ std3`). ∎

*Citation.* Nancy Mae Eagles, Angèle M. Foley, Alice Huang, Elene Karangozishvili, and Annan Yu (2022). *H-Chromatic Symmetric Functions*. DOI: [10.37236/10011](https://doi.org/10.37236/10011). URL: <https://doi.org/10.37236/10011>.

*Commentary.*

This is the ordinary monomial coefficient formula from Eagles et al., Lemma 2 and Definition 3. A monomial of the prescribed exponent vector arises only from maps with that fiber partition. Labels can be assigned independently within each exponent class, including the class with exponent zero.

**Definition 1.12 (Spanning in ordinary monomial coefficients).**

$$\forall W : \operatorname{Type}, \operatorname{Finite}\left(W\right) \longrightarrow \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, n \leq \lvert W \rvert \longrightarrow (\operatorname{CoefficientSpans}\left(H, n\right) \iff \operatorname{span}_{\mathbb{Q}}\left(\{ (\operatorname{coeff}\left(\operatorname{hChromatic}\left(H, G\right), \operatorname{partitionExponent}\left(\lvert W \rvert, p\right)\right))_{p \in \operatorname{Partition}\left(n\right)} \mid G : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right) \}\right) = \mathbb{Q}^{\operatorname{Partition}\left(n\right)})$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.CoefficientSpans` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each partition use the coefficient of the chosen representative monomial. One row is taken for every simple graph on the fixed labeled source.

**Theorem 1.13 (Monomial coefficients and fiber rows span equivalently).**

$$\forall W : \operatorname{Type}, \operatorname{Finite}\left(W\right) \longrightarrow \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, n \leq \lvert W \rvert \longrightarrow (\operatorname{CoefficientSpans}\left(H, n\right) \iff \operatorname{Spans}\left(H, n\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.coefficientSpans_iff_spans` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The factorial scales are nonzero rational numbers. Coordinatewise multiplication therefore gives a linear automorphism carrying the homomorphism rows to the coefficient rows.

**Theorem 1.14 (The labeling sums span for point-determining targets).**

$$\forall W : \operatorname{Type}, \operatorname{Finite}\left(W\right) \longrightarrow \forall H : \operatorname{SimpleGraph}\left(W\right), \forall n : \mathbb{N}, \operatorname{PointDetermining}\left(H\right) \land n \leq \lvert W \rvert \longrightarrow \operatorname{CoefficientSpans}\left(H, n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.coeff_hChromatic_span_eq_top` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

Apply the fiber-row theorem and the equivalence of the two spanning criteria. The degree may be any natural number at most the order of the target.

**Definition 1.15 (Spanning on unlabeled target classes).**

$$\forall n : \mathbb{N}, \forall H : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{ClassSpans}\left(n, [H]\right) \iff \operatorname{CoefficientSpans}\left(H, n\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.ClassSpans` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Relabeling the target transports homomorphisms and preserves fiber sizes, so the degree equal to the order defines a property of the unlabeled class.

**Theorem 1.16 (The unlabeled criterion in monomial coefficients).**

$$\forall n : \mathbb{N}, \forall H : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{ClassSpans}\left(n, [H]\right) \iff \operatorname{CoefficientSpans}\left(H, n\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.classSpans_mk_iff_coefficientSpans` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

On any representative of an isomorphism class the quotient criterion agrees with spanning by the labeling sum's monomial coefficients in degree equal to the order.

**Theorem 1.17 (Finite bound on nonspanning classes).**

$$\forall n : \mathbb{N}, \lvert \{ g : \operatorname{GraphClass}\left(n\right) \mid \neg \operatorname{ClassSpans}\left(n, g\right) \} \rvert \leq (n - 1) \cdot \operatorname{graphCount}\left(n - 1\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.nonspanningClass_card_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Classes whose targets have distinct open neighborhoods span. The exceptional-class bound applies at every order, with natural subtraction.

**Theorem 1.18 (Finite bounds on the nonspanning proportion).**

$$\forall n : \mathbb{N}, 0 \leq 1 - \operatorname{classProportion}\left(\operatorname{ClassSpans}\left(n\right)\right) \land 1 - \operatorname{classProportion}\left(\operatorname{ClassSpans}\left(n\right)\right) \leq \min\left(1, \frac{(n - 1) \cdot \operatorname{graphCount}\left(n - 1\right)}{\operatorname{graphCount}\left(n\right)}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.one_sub_spanningProportion_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complementary proportion lies between zero and one. The count bound gives the second upper bound after division by the positive class count.

**Theorem 1.19 (The spanning proportion tends to one).**

$$\lim_{n \to \infty} \operatorname{classProportion}\left(\operatorname{ClassSpans}\left(n\right)\right) = 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.spanningProportion_tendsto_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

The denominator is the number of isomorphism classes of simple graphs of order n. The numerator counts the classes whose representatives satisfy the equal-order labeling-sum criterion. BurnsideBounds proves the normalized graph-count limit used here.

**Theorem 1.20 (Asymptotic upper bound on the nonspanning proportion).**

$$\exists c : \mathbb{N} \to \mathbb{R}, \lim_{n \to \infty} c\left(n\right) = 1 \land (\exists N : \mathbb{N}, \forall n : \mathbb{N}, N \leq n \longrightarrow 1 - \operatorname{classProportion}\left(\operatorname{ClassSpans}\left(n\right)\right) \leq c\left(n\right) \cdot n \cdot (n - 1) \cdot (\frac{1}{2})^{n - 1})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.spanningFailure_asymptotic_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

The multiplicative correction tends to one. Asymptotic equivalence holds for the adjacent-order graph-count quotient that bounds the failure proportion.

**Theorem 1.21 (Explicit bound on the nonspanning proportion).**

$$\forall n : \mathbb{N}, 25 \leq n \longrightarrow 1 - \operatorname{classProportion}\left(\operatorname{ClassSpans}\left(n\right)\right) \leq 4 \cdot n \cdot (n - 1) \cdot (\frac{1}{2})^{n}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.one_sub_spanningProportion_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shao Yuan Lin; Laura Pierson (2025). *Distinguishability and linear independence for H-chromatic symmetric functions*. DOI: [10.48550/arXiv.2511.08665](https://doi.org/10.48550/arXiv.2511.08665). URL: <https://arxiv.org/abs/2511.08665v1>.

*Commentary.*

For every order n at least 25, the failure proportion is at most four times n times (n−1) times two to the power −n. The bound uses the same uniform measure on isomorphism classes as Question 4.2.10.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.ClassSpans`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.CoefficientSpans`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.Spans`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.classSpans_mk_iff_coefficientSpans`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.coeff_hChromatic_eq_scale_mul_homRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.coeff_hChromatic_span_eq_top`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.coefficientSpans_iff_spans`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.exists_delete_vertex_neighborSet_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.exists_induce_card_neighborSet_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.fullRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.hChromatic`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.homRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.monomialScale`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.nonspanningClass_card_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.one_sub_spanningProportion_bounds`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.one_sub_spanningProportion_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.partitionExponent`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.span_homRow_eq_span_fullRow`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.spanningFailure_asymptotic_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.spanningProportion_tendsto_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning.spans_of_neighborSet_injective`
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/LinPiersonSpanning/BurnsideBounds](LinPiersonSpanning/BurnsideBounds.md)
- Dependency: [D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup](PointDeterminingBlowup.md)
