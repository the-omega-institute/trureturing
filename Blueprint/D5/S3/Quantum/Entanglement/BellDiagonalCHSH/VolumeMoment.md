# Volume means of the squared CHSH half-score

## Abstract

The mean squared optimized CHSH half-score under uniform Bell-diagonal volume.

**Theorem 1.1 (Mean in the separable octahedron).**

$$\frac{\int_{O}Q(p)\,dp}{V(O)}=\frac{13}{45}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment.octahedron_score_second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

Let O be the separable octahedron and Q the maximum of the three pair sums of squared correlation coordinates. The Horodecki criterion gives Q as the square of the optimized spin CHSH half-score. Use ordinary three-dimensional Lebesgue measure, divided by the volume of O.

Reflections preserve Q and identify the eight octants up to their null coordinate-plane boundaries. In a nonnegative octant, the sum s of the coordinates ranges from zero to one. The coordinates (s,x,y) map to (x,y,s−x−y) with determinant one. The projected section is the unit triangle dilated by s. Its area scales by s² and Q scales by s². The zero chart has area 1/2 and mean 13/27, so the section integral is (13/54)s⁴. Its integral in s is 13/270. Eight copies give 52/135. Dividing by the octahedron volume 4/3 yields 13/45.

**Theorem 1.2 (Mean in the Bell tetrahedron).**

$$\frac{\int_{T}Q(p)\,dp}{V(T)}=\frac{47}{90}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment.tetrahedron_score_second_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ryszard Horodecki, Paweł Horodecki, Michał Horodecki (1995). *Violating Bell inequality by mixed spin-1/2 states - necessary and sufficient condition*. DOI: [10.1016/0375-9601(95)00214-N](https://doi.org/10.1016/0375-9601(95)00214-N). URL: <https://www.sciencedirect.com/science/article/pii/037596019500214N>.

*Commentary.*

Use normalized three-dimensional Lebesgue volume on the entire physical Bell tetrahedron T. It is the union of the separable octahedron and four disjoint positive-concurrence corners. In each corner the winning Bell weight exceeds one half.

The sum chart in signed coordinates has s=1+2c for concurrence c. The projected area is (1−c)²/2, the projected mean is (19c²+22c+13)/27, and ds=2 dc. The endpoints have zero three-dimensional volume. Integrating the resulting polynomial gives 34/135 in each corner. Adding the octahedron integral gives 188/135, and dividing by the tetrahedron volume 8/3 yields 47/90.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment.octahedron_score_second_moment`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/VolumeMoment.tetrahedron_score_second_moment`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport](CornerTransport.md)
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Moment](Moment.md)
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Octahedron](Octahedron.md)
