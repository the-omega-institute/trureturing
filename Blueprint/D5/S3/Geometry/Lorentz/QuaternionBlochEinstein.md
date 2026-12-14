# The Einstein action of one quaternion filter

## Abstract

A strict pure imaginary quaternion filter has positive raw trace on the closed Bloch ball and acts by left Einstein addition in fixed Pauli coordinates.

Request #2056 connects the one-filter formula and fixed-axis transport to Quantum Geometry §§39.10.2 and 39.12.1. [Request #2056](https://github.com/the-omega-institute/trureturing-requests/issues/2056) · [Filter strength](https://github.com/the-omega-institute/trureturing-books/blob/41196c942b2faf7d91c0b5c1fa80350daffcdade/books/quantum-geometry/en/ch39-s40-gr-qm-geometric-unification-and-purity-curvature-identity.md#L110) · [Ordered filters](https://github.com/the-omega-institute/trureturing-books/blob/41196c942b2faf7d91c0b5c1fa80350daffcdade/books/quantum-geometry/en/ch39-s42-rfog-axioms-foveal-connection-and-rational-bell-tsirelson.md#L129-L135)

**Theorem 1.1 (Positive trace and the normalized Pauli coordinates).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.spinFilter_einstein_coordinates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.spinFilter_einstein_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let w be a pure imaginary real quaternion with normSq(w) < 1 and let x satisfy ‖x‖ ≤ 1. Set u = 2 xyz(w)/(1 + normSq(w)), d = u·x and H = √(1 − ‖u‖²). The real trace of A ρ Aᴴ is positive for A = spinFilter(w) and ρ = blochMatrix(1,x). For each of the three coordinates i, the normalized output is (H xᵢ + (1 + d/(1 + H)) uᵢ)/(1 + d).

**Theorem 1.2 (Vector form of the single-filter action).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.spinFilter_einstein`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.spinFilter_einstein` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under the same hypotheses the vector theorem gives the positive real trace and the normalized vector equality blochFilter(spinFilter(w), x) = (H x + (1 + d/(1 + H)) u)/(1 + d). The proof specializes the ordered normalized action to the second filter parameter zero. [QuaternionBlochNoncentral.outgoing_on_input](https://github.com/the-omega-institute/trureturing/blob/e6eb3891817ce8eaf6c075ed8eac488cc34b2767/D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral.lean#L180-L198)

**Theorem 1.3 (Transport from the fixed −k axis to i).**

Lean statement: `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.axis_bridge`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.axis_bridge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For p = 1 − j, conjugation C(q) = p q p⁻¹ sends the components of q to (q.re, −q.imK, q.imJ, q.imI) and sends −k to i. For every pair of real quaternions w and q it transports filter(−k, w, q) to filter(i, C(w), C(q)).

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.axis_bridge`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.spinFilter_einstein`
- Truth anchor: `D5/S3/Geometry/Lorentz/QuaternionBlochEinstein.spinFilter_einstein_coordinates`
- Dependency: [D5/S3/Geometry/Lorentz/QuaternionBlochNoncentral](QuaternionBlochNoncentral.md)
