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

Set y=−u² and P=−2ur. Off u=0 the pullback of the original tautological covector is p dx+P du. The rescaled Hamiltonian is K=[u²(A−E(x+u²))+c(−u²)−P²/8]/(x+u²). The exact identity u²(F−(xE−A))=xK identifies the second integral on the zero set of K.

**Theorem 1.4 (The two common levels in the lift).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.folded_levels`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.folded_levels` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Off u=0, the original equations H=E and F=J are equivalent to xE−A=J and P²=8(c(−u²)−Ju²−Eu⁴). Both prescribed levels are arbitrary reals.

**Theorem 1.5 (Analytic extension of the Hamiltonian).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.analytic_liftedHamiltonian`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.analytic_liftedHamiltonian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two denominators in K are nonzero throughout x>0. Polynomial evaluation and rational composition give a real-analytic Hamiltonian on this chart, including u=0.

**Theorem 1.6 (Finite wall data and the normal Hamiltonian derivative).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.wall_data`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.wall_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At x=a>0 and u=0 the level equations are P²=8c(0) and A=aE−J. If c(0)>0, the normal velocity in signed root coordinates is −P/(4a) and is nonzero on K=0. The tangential momentum can vanish.

**Theorem 1.7 (A transverse lifted Hamiltonian curve).**

Lean statement: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_transverse_lifted_curve`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_transverse_lifted_curve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The lifted Hamiltonian field admits a local integral curve through the finite wall data. It lies on K=0 near the wall and its signed root coordinate divided by lifted time tends to −P/(4a).

In the real stationary Camassa–Holm setting, Gesztesy–Holden, arXiv:nlin/0208021v1, Theorem 5.11 and equations (5.81)–(5.92), use a signed square root and a cubic spatial clock to derive the cusp at a zero spectral endpoint.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.analytic_liftedHamiltonian`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.canonical_regularization`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.exists_transverse_lifted_curve`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.folded_levels`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.potential_eq`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.separated_integrals`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/SimpleWallRegularization.wall_data`
