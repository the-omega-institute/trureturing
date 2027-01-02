# Alekseyev–Khomovsky §7

## Abstract

The exact recurrence order of odd-distance Toeplitz determinants over Q(X).

**Definition 1.1 (Order of the recurrence).**

$$\forall m \in \mathbb{N},\; \operatorname{oddDistanceOrder}\left(m\right) = \operatorname{NatDiv}\left((2 \cdot m \cdot m + 1) \cdot 3^{m} + 1, 2\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/Toeplitz/ExactRationalRecurrence.oddDistanceOrder` (`✓ std3`).

*Citation.* Max A. Alekseyev, Dmitry I. Khomovsky (2026). *Dodgson Condensation and Vaporisation: Recurrences for Structured Determinants*. DOI: [10.48550/arXiv.2611.40011](https://doi.org/10.48550/arXiv.2611.40011). URL: <https://arxiv.org/abs/2611.40011v1>.

*Commentary.*

Equation (122) gives the order bound. The quotient is natural-number division, and the numerator is even.

**Theorem 1.2 (Exact order from zero and on every tail).**

$$\forall m \in \mathbb{N},\; 0 < m \Rightarrow ((\exists E \in \operatorname{LinearRecurrence}\left(\operatorname{RatFunc}\left(\mathbb{Q}\right)\right),\; \operatorname{order}\left(E\right) = \operatorname{oddDistanceOrder}\left(m\right) \land \operatorname{IsSolution}\left(E, (n: \mathbb{N} \mapsto \operatorname{originalDet}\left((2 \cdot m - 1), n, X\right))\right)) \land (\forall E \in \operatorname{LinearRecurrence}\left(\operatorname{RatFunc}\left(\mathbb{Q}\right)\right),\; \forall N \in \mathbb{N},\; \operatorname{IsSolution}\left(E, (n: \mathbb{N} \mapsto \operatorname{originalDet}\left((2 \cdot m - 1), (N + n), X\right))\right) \Rightarrow \operatorname{oddDistanceOrder}\left(m\right) \le \operatorname{order}\left(E\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/Toeplitz/ExactRationalRecurrence.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Max A. Alekseyev, Dmitry I. Khomovsky (2026). *Dodgson Condensation and Vaporisation: Recurrences for Structured Determinants*. DOI: [10.48550/arXiv.2611.40011](https://doi.org/10.48550/arXiv.2611.40011). URL: <https://arxiv.org/abs/2611.40011v1>.

*Commentary.*

The matrix in (108) has diagonal X and entry |i−j| raised to the odd power p away from the diagonal. The empty determinant is one. A monic constant-coefficient recurrence of the stated order holds from size zero over the rational function field. For every starting size N, a recurrence valid at all sizes N+n has at least this order.

At small positive transcendental parameters, the Day expansion has distinct nonzero signed bases and nonzero polynomial envelopes of exact degree. The complex shift relation descends along an embedding of the rational function field by a linear retraction of its scalar line. Any proposed smaller rational recurrence specializes on its original tail away from finitely many poles, contradicting the scalar lower bound.

The orders at exponents 1, 3, and 5 are 5, 41, and 257, as in Theorem 5.15. The section 7 question concerns all higher odd powers.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/Toeplitz/ExactRationalRecurrence.oddDistanceOrder`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/Toeplitz/ExactRationalRecurrence.result`
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/DaySignedEnvelope](DaySignedEnvelope.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/ReciprocalModes](ReciprocalModes.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/Toeplitz/RecurrenceTheory](RecurrenceTheory.md)
