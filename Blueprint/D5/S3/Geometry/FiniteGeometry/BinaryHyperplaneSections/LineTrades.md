# Equal-degree trades on nine binary points

## Abstract

Equal-degree trades on nine binary points.

**Definition 1.1 (Is line).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.IsLine`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.IsLine` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A binary projective line is a set of three nonzero vectors closed under sums of distinct members.

**Theorem 1.2 (Eq triple).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.eq_triple`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.eq_triple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Two distinct members express the line as the two vectors and their sum.

**Theorem 1.3 (Eq of two).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.eq_of_two`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.eq_of_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Two lines containing the same two distinct points are equal.

**Theorem 1.4 (Exists ne).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.exists_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.exists_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

A binary line contains a point distinct from any specified vector.

**Definition 1.5 (Degree).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.degree`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.degree` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The degree of a point counts the lines of a finite family that contain it.

**Theorem 1.6 (Sum refinement).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.sum_refinement`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.sum_refinement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

On a line through distinct points x and y, the three quadratic values sum to the polar value at x and y.

**Definition 1.7 (Binary).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.Binary`

*Formalization.* `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.Binary` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

The binary field is the integers modulo two.

**Theorem 1.8 (Traces eq).**

Lean statement: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.traces_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.traces_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2026). *Alpha-points of a putative binary q-analog of the Fano plane*. DOI: [10.48550/arXiv.2611.30333](https://doi.org/10.48550/arXiv.2611.30333). URL: <https://arxiv.org/html/2611.30333v1>.

*Commentary.*

Two equal-degree line families agree if their differing lines are supported on at most nine points and the two differences are respectively isotropic and nonisotropic for an alternating form. Summing a quadratic refinement by point degrees makes the size of the nonisotropic side even. Four lines through a point would exhaust the support and force four binary quotient directions to be covered by lines among them. Each degree is therefore at most one, and a nonempty trade would give three lines on each side, contrary to parity.

## References

- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.Binary`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.IsLine`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.degree`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.eq_of_two`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.eq_triple`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.exists_ne`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.sum_refinement`
- Truth anchor: `D5/S3/Geometry/FiniteGeometry/BinaryHyperplaneSections/LineTrades.traces_eq`
