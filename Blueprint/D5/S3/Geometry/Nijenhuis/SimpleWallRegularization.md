# Canonical regularization at a simple zero-eigenvalue wall

## Abstract

The simple zero-eigenvalue wall of the Bolsinov–Konyaev–Matveev companion Hamiltonian.

**Theorem 1.1 (The evaluated companion potential).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.potential_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.potential_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The companion matrix of Bolsinov–Konyaev–Matveev, arXiv:2611.39065v1, §4.1 and §4.3, has characteristic polynomial (s−x)(s−y) in the coordinates w=−x−y and z=xy. For distinct nonzero x and y, multiplying the degree-one interpolant of c(s)/s by s agrees with c at both roots. Cayley–Hamilton then gives the original matrix potential c(M)M⁻¹ for every real polynomial c.

**Theorem 1.2 (The two separated integrals).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.separated_integrals`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.separated_integrals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write A=p²/2+c(x)/x and B=r²/2+c(y)/y. In the cotangent coordinates, the paper's Hamiltonian is (A−B)/(x−y) and its first integral is xH−A=yH−B. The latter comes from f₀−g₂.

**Theorem 1.3 (The canonical square-root lift).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.canonical_regularization`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.canonical_regularization` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set y=−u² and P=−2ur. For x≠0, u≠0, and x+u²≠0, the pullback of the original tautological covector is p dx+P du. The rescaled Hamiltonian is K=[u²(A−E(x+u²))+c(−u²)−P²/8]/(x+u²). The exact identity u²(F−(xE−A))=xK identifies the second integral on the zero set of K.

**Theorem 1.4 (The two common levels in the lift).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.folded_levels`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.folded_levels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For x≠0, u≠0, and x+u²≠0, the original equations H=E and F=J are equivalent to xE−A=J and P²=8(c(−u²)−Ju²−Eu⁴). Both prescribed levels are arbitrary reals.

**Theorem 1.5 (Analytic extension of the Hamiltonian).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.analytic_liftedHamiltonian`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.analytic_liftedHamiltonian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Polynomial evaluation and rational composition give a real-analytic Hamiltonian wherever x≠0 and x+u²≠0. This includes the lifted wall u=0 at any nonzero x.

**Theorem 1.6 (Finite wall data and the normal Hamiltonian derivative).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.wall_data`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.wall_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At x=a≠0 and u=0 the common level equations K=0 and xE−A=J are equivalent to P²=8c(0) and A=aE−J. The signed root velocity is −P/(4a). It is nonzero exactly when P≠0, or equivalently when c(0)>0 on K=0.

**Theorem 1.7 (A transverse lifted Hamiltonian curve).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_transverse_lifted_curve`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_transverse_lifted_curve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a>0 with c(0)>0 and P²=8c(0), the lifted Hamiltonian field has a local integral curve through ((a,0),(p,P)) for every real p. The curve stays in x>0 and on K=0. Its signed root coordinate has nonzero derivative −P/(4a) at zero and its punctured slope tends to that value.

In the real stationary Camassa–Holm setting, Gesztesy–Holden, arXiv:nlin/0208021v1, Theorem 5.11 and equations (5.81)–(5.92), use a signed square root and a cubic spatial clock to derive the cusp at a zero spectral endpoint.

**Theorem 1.8 (Derivative of the second level).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.liftedIntegral_field_derivative`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.liftedIntegral_field_derivative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On x≠0 and x+u²≠0, the Fréchet derivative of L=xE−A in the canonical K-field direction is −pK/(x+u²). In the chain rule, the Lₓ terms from Kₚ and Kₓ cancel. The identity includes u=0 and p=0.

**Theorem 1.9 (Conservation through the lifted wall).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.liftedIntegral_constant`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.liftedIntegral_constant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Along an integral curve of the lifted field on a connected open time interval in the rational chart, K=0 forces the time derivative of L to vanish. Hence L has the same value at any two times in the interval, including a wall time.

**Theorem 1.10 (Transverse curves at the two prescribed levels).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_common_level_lifted_curve`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_common_level_lifted_curve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a>0 with c(0)>0, P²=8c(0) and A(a,p)=aE−J, a local lifted curve has x>0, K=0 and L=J throughout. Its signed root velocity at zero is −P/(4a)≠0. Along the curve P²=8(c(−u²)−Ju²−Eu⁴). At each point where u≠0, projection into the original cotangent chart gives H=E and F=J. Both signs of P and vanishing p are allowed.

**Theorem 1.11 (Physical time through a simple zero).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_physicalClock_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_physicalClock_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a continuous signed root path with u(0)=0 and a nonzero punctured slope at zero, define T(τ) as the integral of u(v)² from 0 to τ. On a smaller interval T is strictly increasing, has derivative u(τ)², and has derivative zero at the wall. The continuous inverse sends 0 to 0 and has derivative 1/u² at the corresponding lifted time at every nonzero time in its domain.

**Theorem 1.12 (Transport to the original Hamiltonian field).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.original_field_transport`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.original_field_transport` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On x≠0, u≠0, x+u²≠0 and K=0, the derivative of the fold followed by the companion cotangent map sends X_K to u² times X_H. Both chart derivatives preserve the canonical symplectic pairing. Differentiating K=u²(H−E) after pulling back H leaves the factor u² on the zero-energy surface.

**Theorem 1.13 (Original Hamiltonian trajectories on both open sides).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_original_physical_branches`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_original_physical_branches` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a>0 with c(0)>0, P²=8c(0) and A(a,p)=aE−J, a lifted trajectory through ((a,0),(p,P)) stays on K=0 and L=J. Its signed root velocity at zero equals −P/(4a)≠0. Integrating u² defines a strictly increasing time map on a smaller interval about zero. Its continuous inverse S sends zero to zero. At each nonzero time in the range, projecting the state at lifted time S(t) solves the original companion Hamilton equations with H=E and F=J. As physical time tends to zero through either side, (w,z,πw) tends to (−a,0,−p), and uπz tends to −P/(2a).

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.analytic_liftedHamiltonian`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.canonical_regularization`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_common_level_lifted_curve`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_original_physical_branches`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_physicalClock_inverse`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_transverse_lifted_curve`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.folded_levels`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.liftedIntegral_constant`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.liftedIntegral_field_derivative`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.original_field_transport`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.potential_eq`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.separated_integrals`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.wall_data`
