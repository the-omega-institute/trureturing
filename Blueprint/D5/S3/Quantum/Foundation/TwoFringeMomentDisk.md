# The disk of two complex fringe moments

## Abstract

Which pair of complex fringe readings can the same positive phase distribution produce at unit and double gain?

**Definition 1.1 (Four measured coordinates).**

Lean statement: `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.quadratures`

*Formalization.* `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.quadratures` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Put the real and imaginary parts of the first and second complex fringes in the coordinate order of TrigonometricMomentGap.body. Each deterministic phase z contributes the pair (z,z²). The original body takes the real convex hull of these four-coordinate points.

**Definition 1.2 (A law supported on two circle points).**

Lean statement: `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.OnChord`

*Formalization.* `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.OnChord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

OnChord gives two unit complex numbers and a weight p between zero and one. Their weighted mean is m and their weighted second moment is n. Repeated points and zero weights include a single deterministic phase.

**Theorem 1.3 (Exact disk and sharp support counts).**

Lean statement: `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.disk_and_chord`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.disk_and_chord` (`✓ std3`). ∎

*Citation.* Adhemar Bultheel, Leyla Daruis, and Pablo González-Vera (2009). *Quadrature formulas on the unit circle with prescribed nodes and maximal domain of validity*. DOI: [10.1016/j.cam.2009.05.019](https://doi.org/10.1016/j.cam.2009.05.019). URL: <https://nalag.cs.kuleuven.be/papers/ade/lobatto/preprint.pdf>.

*Commentary.*

At fixed m, the allowed second moment n satisfies |n−m²|≤1−|m|². Equality holds exactly when at least one law supported on at most two phases produces the specified pair. For |m|<1 choose a unit direction u whose square has the phase of n−m². The intersections m+tu with the unit circle give both endpoints. Their unique barycentric weights give mean m. When |m|=1 the law is deterministic.

For an interior pair, prescribe any phase z. Subtract a mass a at z from both moments before dividing by 1−a. The continuous residual disk test changes from strictly inside at a=0 to strictly outside at a=1 after clearing denominators. An intermediate root gives a positive a<1 and a boundary residual with two phases. The reverse boundary implication excludes a representation on fewer than three distinct phases for the interior. Three is the minimum number of phases among matching laws. A physical source can use a different law with more phases. This is the degree-two case of classical positive quadrature with a prescribed node.

For the experiment the two settings use the same random phase multiplied by calibrated gains one and two. Each complex fringe is divided by its own independently calibrated nonzero baseline. For certified complex error radii e₁,e₂ around estimates m̂,n̂, the triangle inequality applied to n−m² and |m|≤1 gives the written exclusion test |n̂−m̂²|+|m̂|²−1 > e₂+2e₁(1+|m̂|). Meeting it excludes every shared positive drive in the stated calibration model. An instrumental phase change or a gain-dependent law changes the model.

## References

- Truth anchor: `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.OnChord`
- Truth anchor: `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.disk_and_chord`
- Truth anchor: `D5/S3/Quantum/Foundation/TwoFringeMomentDisk.quadratures`
