# Fixed points of coordinatewise affine maps

## Abstract

The coordinatewise affine maps with fixed points form a family of known size over any finite field. Their forward matrices have an exact span dimension and membership criterion, and two-factor composition has a distinct binary-field boundary.

**Definition 1.1 (Fixed-point family).**

Lean statement: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.hasFixedPoint`

*Formalization.* `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.hasFixedPoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An affine map belongs to the family when it fixes a single whole input. Each coordinate with multiplier one then has translation zero. Any multiplier other than one allows an arbitrary translation and determines a fixed coordinate.

**Definition 1.2 (Forward matrix).**

Lean statement: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.forward`

*Formalization.* `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.forward` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A column is indexed by an input. Its sole unit entry is in the row indexed by that input's output.

**Definition 1.3 (Fixed-point matrix span).**

Lean statement: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.fixedSpan`

*Formalization.* `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.fixedSpan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the linear span of all forward matrices from the fixed-point family over the coefficient field.

**Theorem 1.4 (Family size).**

Lean statement: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.card_fixedPoint`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.card_fixedPoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a field of order q and d axes, the count is (q(q−1)+1)^d. On each axis there are q intercepts for each multiplier other than one, and one identity map.

**Theorem 1.5 (Span dimension).**

Lean statement: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.finrank_fixedSpan`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.finrank_fixedSpan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Mahesh Ramani (2026). *Incidence Rank and Bounded Defect for Linear Hypergraphs with Cograph Line Graphs*. DOI: [10.48550/arXiv.2609.27777](https://doi.org/10.48550/arXiv.2609.27777). URL: <https://arxiv.org/abs/2609.27777v1>.

*Commentary.*

In a coefficient field where q is nonzero, the dimension is ((q−1)^2+2)^d. The one-axis basis takes all constant maps, the identity, and each line of the remaining slopes with nonzero intercept. The sums of complete slope classes agree, and an omitted line of a partial class supplies a reference for isolating coefficients by line sums.

Ramani's affine-plane incidence rank lemma gives the corresponding one-axis rank over the reals. The Lean proof uses the slope-class basis over the stated coefficient field and takes its tensor product, with dimension one on the empty axis set.

**Theorem 1.6 (Membership for individual maps).**

Lean statement: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.mem_fixedSpan_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.mem_fixedSpan_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume q is nonzero in the coefficient field. For q greater than two, the forward matrix of a single map lies in the span exactly when the map has a fixed point. For q equal to two, all individual forward matrices lie in the span.

On each axis, sum over the other output coordinates and evaluate along inputs with all coordinates equal. The linear displacement totals are equal across all nonzero displacements on the whole fixed-point span. A nonzero translation concentrates those totals on its own displacement. Over the binary field, the translation matrix is the sum of the constant-map matrices minus the identity.

**Theorem 1.7 (Two-factor composition).**

Lean statement: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.factor_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.factor_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A map is a product of two members of the fixed-point family exactly when it belongs to the family or the field has more than two elements. A multiplier distinct from zero and one gives the factorization away from the binary field. On a binary axis the two available kinds of fixed-point map are constants and the identity, and composition stays in the family.

The frozen act_comp law preserves a prescribed common fixed point under composition. Conversely, a map fixing c factors as itself and the identity, both fixing c. Evaluation at c plus the all-ones vector then identifies the map, since subtracting c gives its coordinate multipliers. Every multiplier vector occurs.

## References

- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.card_fixedPoint`
- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.factor_iff`
- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.finrank_fixedSpan`
- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.fixedSpan`
- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.forward`
- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.hasFixedPoint`
- Truth anchor: `D5/S3/Algebra/FiniteRings/FixedPointAffineSpan.mem_fixedSpan_iff`
- Dependency: [D5/S3/Algebra/AxiswiseAffineIdempotents](../AxiswiseAffineIdempotents.md)
