# Spherical mean and angular fidelity loss

## Abstract

Spherical mean and angular fidelity loss

**Theorem 1.1 (Uniform spherical mean twenty-three twenty-eighths).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere.uniform_bloch_fidelity_mean`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere.uniform_bloch_fidelity_mean` (`✓ std3`). ∎

*Citation.* loning (2026). *Preparation error for the five-copy cube antipode*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7428705188>.

*Commentary.*

Use height and azimuth with normalized area measure. The azimuthal integral gives a polynomial in the height, whose integral gives the exact fidelity mean.

**Theorem 1.2 (A uniform angular estimate near every vertex).**

Lean statement: `D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere.infidelity_vertex_angular_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere.infidelity_vertex_angular_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* loning (2026). *Preparation error for the five-copy cube antipode*. URL: <https://github.com/the-omega-institute/trureturing-books/issues/7351#issuecomment-7428705188>.

*Commentary.*

For any nonnegative angle, the loss differs from thirteen twelfths times the squared angle by at most the cubed angle times an explicit polynomial in the angle. Through one radian its coefficient is at most 529/48. The estimate holds for every unit tangent direction.

## References

- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere.infidelity_vertex_angular_error`
- Truth anchor: `D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere.uniform_bloch_fidelity_mean`
- Dependency: [D5/S3/Quantum/PureState/CubeAntipodeFidelityPolynomial](CubeAntipodeFidelityPolynomial.md)
