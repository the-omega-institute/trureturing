# Quadratic forms on two differences

## Abstract

What does any four-point table measure on its two pairwise differences?

**Theorem 1.1 (A discriminant criterion with arbitrary coefficients).**

Lean statement: `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.binary_quadratic_nonneg_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.binary_quadratic_nonneg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary rational a, b, c, the form q = au² + buv + cv² is nonnegative on every pair exactly when a and c are nonnegative and b² ≤ 4ac. The proof also works over a linearly ordered commutative ring. The mixed coefficient may be odd over the integers.

The two axis tests give a and c. Twice q has symmetric matrix with rows (2a,b) and (b,2c), so Cauchy–Schwarz gives b² ≤ 4ac. Conversely 4aq = (2au + bv)² + (4ac − b²)v². A positive a permits cancellation. At a = 0 the bound forces b = 0 and the form is cv².

For any four-by-four table G, put p = e₀ − e₁ and r = e₂ − e₃. The coefficients are a = pᵀGp, b = pᵀGr + rᵀGp and c = rᵀGr. With arbitrary G the two mixed readings both contribute. For example, a table whose sole nonzero entry is G₀₂ = 1 gives q = uv. The upper bound is attained by q = (u + v)². Each axis condition is necessary by testing the corresponding coordinate vector.

**Theorem 1.2 (Two differences in a normalized reflected sample).**

Lean statement: `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.reflected_balanced_nonneg_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.reflected_balanced_nonneg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be symmetric and rational with unit diagonal and G₀₃ = G₁₂, G₁₃ = G₀₂. Write A = 1 − G₀₁, C = 1 − G₂₃ and d = G₀₂ − G₁₂. The form on (u,−u,v,−v) is nonnegative for every pair exactly when A and C are nonnegative and d² ≤ AC.

The sample identities give a = 2A, b = 4d and c = 2C. Substitution reduces the binary discriminant bound to d² ≤ AC. Normalization, symmetry and the interchanged entries describe the readings of the reflected transport sample. The general algebraic criterion above takes arbitrary coefficients and applies on the whole difference plane.

The geometric identities can be weakened jointly. Under symmetry and unit diagonal the mixed coefficient is 2(G₀₂ − G₀₃ − G₁₂ + G₁₃). The single relation G₁₃ − G₀₃ = G₀₂ − G₁₂ therefore suffices to identify it with 4d. Together the two reflection identities give this relation by identifying the readings at the transported points.

To drop one assumption at a time, start each test from the all-ones table. In every test A = C = d = 0, so the three scalar inequalities hold. Changing only G₀₀ to 0 breaks normalization and gives −1 at (u,v) = (1,0). Changing only G₁₀ to 2 breaks symmetry and gives −1 at (1,0). Setting G₀₃ = G₃₀ = 0 breaks the first reflection identity and gives −2 at (1,−1). Setting G₁₃ = G₃₁ = 0 breaks the second and gives −2 at (1,1). Each modification preserves the other three assumptions.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.binary_quadratic_nonneg_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/TransportedContrastEndpoints.reflected_balanced_nonneg_iff`
