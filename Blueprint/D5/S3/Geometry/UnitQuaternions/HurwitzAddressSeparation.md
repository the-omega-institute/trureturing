# A calibrated comparison of bilateral Hurwitz addresses

## Abstract

For a fixed orthonormal pair of rational unit inputs with denominator nine, one cross-route scalar product detects equality of the two bilateral Hurwitz addresses.

**Definition 1.1 (First calibrated input).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.directInput`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.directInput` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the ordered real, i, j, k coordinates the first input is (2,−6,−5,−4)/9.

**Definition 1.2 (Second calibrated input).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.brokenInput`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.brokenInput` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In the same frame the second input is (5,6,−2,−4)/9.

**Definition 1.3 (Euclidean scalar product).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.dot`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.dot` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The scalar product is the sum of products of corresponding real quaternion coordinates.

**Definition 1.4 (Cross-route scalar readout).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.cross`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.cross` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each address is an ordered pair of sign triples. An input q at address (a,b) becomes unit(a) q star(unit(b)), by the existing one-letter quaternion word action. Take the dot product after applying the first address to the first calibrated input and the second address to the second input.

**Theorem 1.5 (Zero occurs exactly at equal addresses).**

$$\forall s \in \mathit{Gate},\; \forall t \in \mathit{Gate},\; \left(\operatorname{cross}\left(s, t\right) = 0 \Leftrightarrow s = t\right) \land \left(\left(s \ne t \Rightarrow \frac{5}{162} \le \left|\operatorname{cross}\left(s, t\right)\right|\right) \land \left(\left(\exists a \in \mathit{Gate},\; \exists b \in \mathit{Gate},\; a \ne b \land \left|\operatorname{cross}\left(a, b\right)\right| = \frac{5}{162}\right) \land \left(\operatorname{dot}\left(\mathit{directInput}, \mathit{directInput}\right) = 1 \land \left(\operatorname{dot}\left(\mathit{brokenInput}, \mathit{brokenInput}\right) = 1 \land \operatorname{dot}\left(\mathit{directInput}, \mathit{brokenInput}\right) = 0\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.calibrated_address_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There are 64 addresses and 4096 ordered comparisons. The prepared inputs have squared length one and dot product zero. Clearing the input denominator and the two half-unit factors multiplies each output by 36, so the integer dot product is 1296 times the real reading.

A kernel-checked finite calculation shows that the integer dot product vanishes exactly on the diagonal and otherwise has absolute value at least 40. In the sign order left triple followed by right triple, (−,−,+,−,−,−) paired with (+,−,+,+,−,+) gives −40. Hence 5/162 is the least nonzero absolute real reading for these fixed inputs.

The comparison uses a common calibrated frame for both preparations and access to the scalar product of the two real outputs. The inputs and the optional separate search over integer frames of smaller radii are documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7293385605.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.brokenInput`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.calibrated_address_gap`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.cross`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.directInput`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzAddressSeparation.dot`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](HurwitzEndpointMoment.md)
