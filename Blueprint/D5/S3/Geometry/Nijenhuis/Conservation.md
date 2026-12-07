# Conservation in the original companion coordinates

## Abstract

The companion flow conserves the paper's two integrals and satisfies a lower-root identity throughout its real invertible domain.

**Definition 1.1 (Potential in coefficient coordinates).**

Lean statement: `D5/S3/Geometry/Nijenhuis/Conservation.quintic`

*Formalization.* `D5/S3/Geometry/Nijenhuis/Conservation.quintic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev (2026). *Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry*. DOI: [10.48550/arXiv.2611.39065](https://doi.org/10.48550/arXiv.2611.39065). URL: <https://arxiv.org/abs/2611.39065v1>.

*Commentary.*

For real a₀ through a₅, quintic is the polynomial with these coefficients in increasing degree from zero through five. The leading coefficient is allowed to vanish.

**Theorem 1.2 (Both levels follow from the Hamiltonian equation).**

Lean statement: `D5/S3/Geometry/Nijenhuis/Conservation.levels_of_hamiltonian_equation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/Conservation.levels_of_hamiltonian_equation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev (2026). *Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry*. DOI: [10.48550/arXiv.2611.39065](https://doi.org/10.48550/arXiv.2611.39065). URL: <https://arxiv.org/abs/2611.39065v1>.

*Commentary.*

Choose any real coefficients a₀ through a₅ and let c be their polynomial. Let I be an open preconnected set of real times, σ a real number, and η a phase curve. At every t in I assume z ≠ 0 and that η has derivative σ times the original H-Hamiltonian field at η(t). For every s in I and every t in I, H(η(t)) = H(η(s)) and F(η(t)) = F(η(s)). The discriminant is unrestricted.

For η = ((w,z),(L,R)), the Hamiltonians are H = LR + wR²/2 + g₁ and F = (−L²−2wLR+(z−w²)R²)/2−g₂. Reduction of c(M)M⁻¹ to g₁M+g₂Id gives ∂wg₂ = −z ∂zg₁ and ∂zg₂ = ∂wg₁ + w ∂zg₁. These identities make the derivatives of H and F vanish along the original Hamiltonian field.

**Theorem 1.3 (Lower separation identity on the closed real domain).**

Lean statement: `D5/S3/Geometry/Nijenhuis/Conservation.lower_root_level`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Nijenhuis/Conservation.lower_root_level` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev (2026). *Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry*. DOI: [10.48550/arXiv.2611.39065](https://doi.org/10.48550/arXiv.2611.39065). URL: <https://arxiv.org/abs/2611.39065v1>.

*Commentary.*

For any real a₀ through a₅ and any phase point with w²−4z ≥ 0 and z ≠ 0, let c be the associated polynomial, x and y the upper and lower roots of s²+ws+z, and r = −L+xR. Then −yr² = 2(c(y)+F y−H y²) at that phase point. The identity includes the case x = y.

## References

- Truth anchor: `D5/S3/Geometry/Nijenhuis/Conservation.levels_of_hamiltonian_equation`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/Conservation.lower_root_level`
- Truth anchor: `D5/S3/Geometry/Nijenhuis/Conservation.quintic`
- Dependency: [D5/S3/Geometry/Nijenhuis/WallReflection](WallReflection.md)
