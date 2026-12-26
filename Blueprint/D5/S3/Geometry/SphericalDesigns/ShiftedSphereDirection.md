# Directions of a translated sphere

## Abstract

Translation by an interior displacement followed by radial projection changes round measure by an explicit angular density. On the unit three-sphere its antipodal average is quadratic.

**Theorem 1.1 (Direction density).**

Lean statement: `D5/S3/Geometry/SphericalDesigns/ShiftedSphereDirection.map_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/SphericalDesigns/ShiftedSphereDirection.map_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Serena Dipierro, Giovanni Giacomin, and Enrico Valdinoci (2023). *The fractional Malmheden theorem*. DOI: [10.3934/mine.2023024](https://doi.org/10.3934/mine.2023024). URL: <https://www.aimspress.com/aimspress-data/mine/2023/2/PDF/mine-05-02-024.pdf>.

*Commentary.*

In a real inner product space of finite positive dimension n, take a displacement v with norm strictly below one. For a unit direction y, write a = ⟨v,y⟩, d = √(1 − ‖v‖² + a²), and R = d + a. The direction y of a round unit vector plus v has density R^(n−1)/d relative to normalized round measure. The norm condition puts the origin inside the translated sphere and makes the positive radial intersection single-valued. At ‖v‖ = 1 the original point u = −v is sent to the origin and has no radial direction.

The map x ↦ x + ‖x‖v carries the punctured unit ball to the translated ball with the origin removed. The positive radial extent of the image in direction y is R. Its derivative is identity plus a rank-one operator. At an input direction u and its image direction y, the determinant is 1 + ⟨v,u⟩ = R d. Haar polar integration supplies the radial factor R^n and division by the positive determinant gives the angular density.

Lemma 3.1 of Dipierro, Giacomin and Valdinoci gives the surface Jacobian in dimensions n ≥ 2. The pushforward theorem here holds on Borel sets and also covers dimension one.

**Theorem 1.2 (Even observables on the three-sphere).**

Lean statement: `D5/S3/Geometry/SphericalDesigns/ShiftedSphereDirection.integral_shift_even`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/SphericalDesigns/ShiftedSphereDirection.integral_shift_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Serena Dipierro, Giovanni Giacomin, and Enrico Valdinoci (2023). *The fractional Malmheden theorem*. DOI: [10.3934/mine.2023024](https://doi.org/10.3934/mine.2023024). URL: <https://www.aimspress.com/aimspress-data/mine/2023/2/PDF/mine-05-02-024.pdf>.

*Commentary.*

In any real inner product space of dimension four, for ‖v‖ < 1 and a real round-integrable observable invariant under the antipode almost everywhere, its shifted expectation equals its round expectation weighted by 1 − ‖v‖² + 4⟨v,y⟩². Integrability justifies averaging the two weighted integrals, and the continuous density is bounded on the sphere.

The antipode preserves round measure. In the averaged density, the odd terms in the two cubes (d+a)^3 and (d−a)^3 cancel. The remaining expression is d²+3a², giving the quadratic weight.

## References

- Truth anchor: `D5/S3/Geometry/SphericalDesigns/ShiftedSphereDirection.integral_shift_even`
- Truth anchor: `D5/S3/Geometry/SphericalDesigns/ShiftedSphereDirection.map_shift`
