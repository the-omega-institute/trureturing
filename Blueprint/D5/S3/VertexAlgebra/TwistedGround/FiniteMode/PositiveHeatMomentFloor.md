# Sharp Positive Heat Moment Ground-Mass Feasibility

## Abstract

Sharp Positive Heat Moment Ground-Mass Feasibility

**Theorem 1.1 (Summable positive heat readings).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.law_of_summable`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.law_of_summable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an arbitrary q with 0 < q < 1 and a nonnegative summable sequence p on all levels n ≥ 0 with total mass one, the first two positive geometric heat readings are represented by the exact HasSum readings used by the feasibility theorem. No head, energy, spectator, or finite-support cutoff is assumed.

**Theorem 1.2 (Necessary sharp ground-mass bounds).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.necessary`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every law with readings m1 = Σ p_n q^n and m2 = Σ p_n (q^n)^2 has a ground mass w = p_0 satisfying w ≥ 0, w ≥ (m2 − q m1)/(1 − q), and every adjacent secant bound w ≤ [m2 − (q^j+q^(j+1))m1 + q^(2j+1)]/[(1−q^j)(1−q^(j+1))] for j ≥ 1. The lower bound is attained exactly when the excited tail is concentrated at the first excited level, equivalently m1 − m2 = q(1 − m1).

**Theorem 1.3 (The m1 = 1 boundary).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.ground_only`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.ground_only` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the first reading is one, positivity and q < 1 force all mass onto level zero, so the ground mass is one and the second reading is one.

**Theorem 1.4 (Geometric adjacent bracket).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.adjacent_bracket`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.adjacent_bracket` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every r with 0 < r < q lies between two consecutive positive spectral values q^(j+1) ≤ r ≤ q^j, with j ≥ 1. This is the finite interpolation pair used by the sharp witness construction.

**Theorem 1.5 (Finite-support sufficiency in the sharp interval).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.sufficient`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.sufficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let d = 1 − m1 and r = (m1−m2)/d. When 0 < r < q, choose an adjacent pair q^(j+1) ≤ r ≤ q^j. Every nonnegative candidate w strictly above the lower endpoint (m2−q m1)/(1−q) and at or below the adjacent secant upper endpoint is realized by an actual finitely supported nonnegative law with the prescribed two readings and p0 = w. The proof first uses the adjacent pair for the maximal endpoint, then mixes it with a finite pair {q,q^k} whose secant endpoint lies below w; all coefficients and the support cutoff are explicit. The theorem's input has no finite-support restriction.

**Theorem 1.6 (Exact ground-mass set).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.sharp_iff`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.sharp_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < r < q and d > 0, existence of any nonnegative summable law with the prescribed readings and ground mass w is equivalent to 0 ≤ w ≤ U and L < w, where U is the secant of an adjacent bracket of r and L = (m2−q m1)/(1−q). The reverse implication produces a finite-support witness. Thus, for feasible input, U is attained, the endpoint L is excluded when L ≥ 0, and zero is attained when L < 0.

**Theorem 1.7 (Finite boundary witnesses).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.two_level_witness`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.two_level_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every 0 ≤ w ≤ 1 the actual two-level law with weights w at zero and 1−w at one has readings w+(1−w)q and w+(1−w)q². This includes the ground-only endpoint w = 1.

**Theorem 1.8 (Feasible ratio range).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.ratio_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.ratio_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every feasible input with m1 ≠ 1 has d = 1−m1 > 0 and 0 < r = (m1−m2)/d ≤ q. The proof uses the full summable law, not a finite truncation.

**Theorem 1.9 (The r = q boundary).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.boundary`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For feasible input satisfying m1−m2 = q(1−m1), the ground mass equals L uniquely, and a two-level finite witness has exactly the same readings. Together with the ground-only and sharp-interval theorems, this covers all feasible inputs.

Scope: these declarations are scalar moment results for one fixed original column when its positive heat readings are available. They do not claim the original exterior geometry, a numerical value of the original cap, a phase, a spectator cutoff, or a construction of the physical source column. The finite witnesses certify feasibility of the level masses only.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.adjacent_bracket`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.boundary`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.ground_only`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.law_of_summable`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.necessary`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.ratio_bounds`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.sharp_iff`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.sufficient`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/PositiveHeatMomentFloor.two_level_witness`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/FiniteMode/DiscreteSpectralHeat](DiscreteSpectralHeat.md)
