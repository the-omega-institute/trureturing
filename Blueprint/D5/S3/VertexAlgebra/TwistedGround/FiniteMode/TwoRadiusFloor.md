# Sharp Two-Radius Heat Extraction

## Abstract

Sharp Two-Radius Heat Extraction

**Theorem 1.1 (Exact diagonal coefficient).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_coeff`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At level n the radial coefficient is ((aq)^n − q a^n)/(1−q), multiplied by the common unit-modulus collar character at that level.

**Theorem 1.2 (Exact preservation of the ground).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_zero`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The normalized difference of the two diagonal heat collars is the identity on the ground projection. The proof uses the exact complex coefficient action on the full Hilbert space.

**Theorem 1.3 (Exact cancellation of level one).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_one`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At level one the factors aq and qa cancel before rescaling. All basis multiplicities in that shell are included.

**Theorem 1.4 (Uniform tail error).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix decay factors 0 ≤ a ≤ 1 and 0 < q < 1. If a(1+q) ≤ 1, the operator-norm distance from the ground projection is at most qa². The absolute multiplier on energy n ≥ 2 is qaⁿ times the finite geometric sum from zero through n − 2. The successive terms are nonincreasing under the stated radius condition. The result allows infinite or repeated Hilbert-basis labels.

**Theorem 1.5 (Attainment at an occupied level two).**

Lean statement: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor_eq_of_level_two`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor_eq_of_level_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If some Hilbert-basis vector has level two, evaluating the error on that unit vector attains qa². In the intended opposite-flux Q134 comparison set a = exp(−u) and q = exp(−δ) for the shifted complementary generator Hₒ − 4/3. The physical application requires the original sector identification and phase-bearing same-source readings with H30 opposite/right, K23 ordinary/left, and the full spectator. The stress extraction retains the order exp(−tHₚ) C₂ C₄ Aext s.

## References

- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_coeff`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_one`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_comp_shell_zero`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor`
- Truth anchor: `D5/S3/VertexAlgebra/TwistedGround/FiniteMode/TwoRadiusFloor.twoRadius_floor_eq_of_level_two`
- Dependency: [D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressFilters](BoundedStressFilters.md)
