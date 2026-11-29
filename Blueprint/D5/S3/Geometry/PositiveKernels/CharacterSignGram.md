# Gram kernels from a rational phase and a sign

## Abstract

When do the weighted readings give a zero, an exact sample rank or a separating kernel?

**Definition 1.1 (The weighted overlap).**

Lean statement: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel`

*Formalization.* `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let G be an additive group. The phase χ takes values in the unitary group of the rational quadratic algebra with J² = −q, and σ is rational-valued. The overlap K(x, y) is (1 + w Re χ(x − y) + (1 − w) σ(x − y))/2. Simultaneous addition on the right preserves x − y and hence the overlap.

**Theorem 1.2 (Which displacements give zero?).**

Lean statement: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take 0 ≤ w ≤ 1 and fix the displacement d = x − y. Require −1 ≤ Re χ(d) when w > 0 and −1 ≤ σ(d) when w < 1. Twice the overlap is w(1 + Re χ(d)) + (1 − w)(1 + σ(d)). Each positively weighted term is nonnegative, so K(x, y) = 0 exactly when every positively weighted reading is −1.

At w = 0 only σ(d) = −1 remains, with q and χ arbitrary. At w = 1 only Re χ(d) = −1 remains, with σ arbitrary. The unitary equation a² + qb² = 1 supplies the phase lower bound for q ≥ 0. For q > 0, a = −1 forces b = 0, so the active phase test is χ(d) = −1. At q = 0 the imaginary coordinate can survive and the test uses the real coordinate.

On C₂ × C₂ let the phase read the first coordinate and the sign the second. At w = 1/2 the displacement (1, 0) has phase −1 and sign +1, so its overlap is 1/2. At (1, 1) both readings are −1 and the overlap is zero.

**Theorem 1.3 (The span of the active columns gives the finite rank).**

Lean statement: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.rank_eq_finrank_activeFeatures`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/CharacterSignGram.rank_eq_finrank_activeFeatures` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite sample v. The real feature columns fₖ are the sampled functions 1, Re χ, Im χ and σ, with respective coefficients cₖ equal to 1/2, w/2, qw/2 and (1 − w)/2. For w ≠ 0 require that Re χ(vᵢ − vⱼ) equal the real coordinate of χ(vᵢ)/χ(vⱼ), namely aᵢaⱼ + qbᵢbⱼ for χ(vᵢ) = aᵢ + bᵢJ. For w ≠ 1 require σ(vᵢ − vⱼ) = σ(vᵢ)σ(vⱼ). These identities range over just the sampled pairs and yield Mᵢⱼ = Σₖ cₖ fₖ(i) fₖ(j).

Require cₖ ≥ 0 whenever fₖ is a nonzero function on the chosen sample. An identically zero sampled column permits any coefficient. Take B with columns √cₖ fₖ. Their outer products are cₖ fₖ fₖᵀ, including when fₖ is zero, so M = BBᵀ. The rank of BBᵀ equals the rank of B, hence the real dimension of the span of the unscaled columns with nonzero coefficient and nonzero sampled column. Their square-root scalings are invertible.

At w = 0 on C₂ with parity sign, two copies of the same point give coincident or opposite constant and sign columns of span dimension one. Sampling the two distinct points gives span dimension two. At w = 1 the sign coefficient vanishes, and at q = 0 the imaginary coefficient vanishes. At q = −1 and w = 1/2 a constant phase on the sample has zero imaginary column despite its coefficient −1/4. For cyclic points (0, 0) and (3, 0), the constant and parity columns then give rank two.

**Theorem 1.4 (Positivity and the rank-four bound).**

Lean statement: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the sampled identities and nonnegativity on nonzero sampled columns, the factor BBᵀ is positive semidefinite, since its quadratic form is a sum of squares. The exact span calculation bounds its rank by four. The same argument applies to repeated points and to the empty sample. For example, five repetitions of a point with unit self-overlap give an all-ones matrix of rank one.

The nonnegativity condition matters when a negative coefficient multiplies a nonzero column. With the cyclic phase, parity and the sample (0, 0), (1, 0), weight 4/3 gives an all-ones matrix of rank one and an active span of dimension two. At weight two, the vector (1, −1) gives quadratic value −1.

**Theorem 1.5 (When does the overlap give a separating Gram kernel?).**

Lean statement: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.isGramKernel_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/PositiveKernels/CharacterSignGram.isGramKernel_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On 0 ≤ w ≤ 1, require q ≥ 0 and the phase subtraction law when w > 0, and the sign subtraction law when w < 1. Each required law ranges over all pairs of group inputs. The rank-four Gram certificate holds exactly when σ(0) = 1 if w < 1 and the only g with every positively weighted reading equal to 1 is g = 0.

The phase law gives χ(0) = 1 where used. The sign law at equal arguments gives σ(g)² = σ(0), so active sign normalization makes its values ±1. Together with the unitary real-part bound this puts K in [0, 1]. Equality to one is the vanishing of the weighted nonnegative deficits from one. Apply separation at (g, 0) for necessity and use d = x − y for sufficiency. The weighted dot product gives symmetry and the finite Gram result supplies positive semidefiniteness and the rank bound on every sample.

At q > 0 an active real-part identity Re χ(g) = 1 is equivalent to χ(g) = 1. At q = 0 a faithful unitary phase can have real part constantly one. At w = 0 the sign alone supplies normalization and separation. At w = 1 the sign is unrestricted. The identically zero sign satisfies its subtraction law and fails normalization whenever its weight is positive. On C₂ × C₂ with the phase and sign reading the first and second coordinates respectively, parity excludes (0, 1) from the identity test at w = 1/2.

On C₆ × ℤ, the order-six rotation and an infinite-order lag rotation give a faithful phase and cyclic parity gives the sign. At (3, 0) both readings are −1. The rational conic branches t(2 − t) = 3r² and 1 − t² = 3s² for 0 < t < 1 provide the weights 1/(2 − t) and 1/(1 + t). Each yields K(0, g) = t and K(0, h) = K(g, h) = 1/2 with the same antipode zero and a rank-four certificate on the carrier.

For the four consecutive cyclic points at zero lag the determinant is 27w²(1 − w)/16. Both conic weights are interior, so both realizations attain rank four on that fixed sample. On the same four points the endpoint ranks are two at w = 0 and three at w = 1.

Closed-interval and sampled-column calculations https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7251708168

Conic realization and finite-sample attainment https://github.com/the-omega-institute/trureturing/issues/35300#issuecomment-7251708501

## References

- Truth anchor: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.isGramKernel_iff`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel_eq_zero_iff`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.kernel_gram`
- Truth anchor: `D5/S3/Geometry/PositiveKernels/CharacterSignGram.rank_eq_finrank_activeFeatures`
- Dependency: [D5/S3/Geometry/FixedCarrierGramRank/Upper](../FixedCarrierGramRank/Upper.md)
