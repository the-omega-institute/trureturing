# Mathar's six-term recurrence for OEIS A025272

## Abstract

Mathar's integer recurrence for the original convolution sequence A025272.

**Definition 1.1 (The convolution sequence).**

$$\left(\left(\left(\left(\operatorname{a}\left(0\right) = 0 \land \operatorname{a}\left(1\right) = 1\right) \land \operatorname{a}\left(2\right) = 1\right) \land \operatorname{a}\left(3\right) = 1\right) \land \operatorname{a}\left(4\right) = 2\right) \land (\forall n \in \mathbb{N},\; 5 \le n \Rightarrow \operatorname{a}\left(n\right) = \sum_{i = 1}^{n - 1} \operatorname{a}\left(i\right) \cdot \operatorname{a}\left(n - i\right))$$

*Formalization.* `D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.a025272` (`✓ std3`).

*Citation.* Clark Kimberling; R. J. Mathar; Václav Kotešovec; OEIS Foundation Inc. (2014). *OEIS A025272 — Mathar's six-term recurrence for the convolution sequence*. URL: <https://oeis.org/A025272/internal>.

*Commentary.*

The published sequence starts at index one with 1, 1, 1, 2. The Lean definition extends it by zero at index zero. For n at least five, the finite sum ranges from 1 through n minus 1, with both endpoints included.

**Theorem 1.2 (The six-term recurrence).**

$$\forall n \in \mathbb{N},\; 6 \le n \Rightarrow (n:\mathbb{Z}) \cdot \operatorname{a}\left(n\right) + ((n:\mathbb{Z}) + 1) \cdot \operatorname{a}\left(n - 1\right) + 10 \cdot (-2 \cdot (n:\mathbb{Z}) + 5) \cdot \operatorname{a}\left(n - 2\right) + 2 \cdot (2 \cdot (n:\mathbb{Z}) - 9) \cdot \operatorname{a}\left(n - 3\right) + 2 \cdot (12 \cdot (n:\mathbb{Z}) - 67) \cdot \operatorname{a}\left(n - 4\right) + 20 \cdot ((n:\mathbb{Z}) - 7) \cdot \operatorname{a}\left(n - 5\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.mathar_recurrence` (`✓ std3`). ∎

*Resolves.* `Problems/mathar-a025272-six-term-recurrence` (proved) by `D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.mathar_recurrence`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mathar-a025272-six-term-recurrence","declaration_gid":"D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.mathar_recurrence","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling; R. J. Mathar; Václav Kotešovec; OEIS Foundation Inc. (2014). *OEIS A025272 — Mathar's six-term recurrence for the convolution sequence*. URL: <https://oeis.org/A025272/internal>.

*Commentary.*

The coefficient polynomials and sequence values are integers. Index six is the first index for which all six terms lie in the published sequence. The convolution gives A² − A = −X + X³ + X⁴ for the ordinary formal generating series A. Differentiate and multiply by 2A − 1. Coefficient extraction gives the four-term recurrence credited to Václav Kotešovec in OEIS A025272, valid from index five. Its left-hand side at n plus five times its left-hand side at n − 1 gives Mathar's identity.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.a025272`
- Truth anchor: `D5/S1/Recurrence/Algebraic/MatharA025272SixTermRecurrence.mathar_recurrence`
