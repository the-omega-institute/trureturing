# Necessity in Conjecture 5.4 for at most three factors

## Abstract

Unimodality forces the divisibility or floor bound for products with at most three ordinary factors.

**Theorem 1.1 (Small-factor necessity).**

Lean statement: `D5/S3/Combinatorics/Polynomials/QProductSmallNecessity.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polynomials/QProductSmallNecessity.result` (`✓ std3`). ∎

*Resolves.* `Problems/connelly-2026-q-fibonomial-small-factor-necessity` (proved) by `D5/S3/Combinatorics/Polynomials/QProductSmallNecessity.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"connelly-2026-q-fibonomial-small-factor-necessity","declaration_gid":"D5/S3/Combinatorics/Polynomials/QProductSmallNecessity.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Brendan B. Connelly; Ezekiel Ito; Thomas C. Martinez; Olha Shevchenko; Kacey Yang (2026). *Unimodality of q-Fibonomial coefficients for small cases*. URL: <https://arxiv.org/html/2605.12822v1>.

*Commentary.*

Conjecture 5.4, section 5.2, says “Moreover, if k ≤ 3 or r ≤ 3, this condition is also necessary.” For every stride r at least two and every factor count k from one to three, take positive lengths a(i) for i in Fin k and positive b. If the coefficients of the product of the ordinary q-integers [a(i)] and the stride factor [b] at q to the power r are weakly unimodal, then r divides some a(i) or b is at most one plus the sum of the floors of a(i) divided by r. The existential reading of the divisibility condition follows Corollary 4.3.

When all residues are positive and the floor bound fails, pad to three factors with q-integers of length one. In weak residue order u ≤ v ≤ w, let Q be the sum of the quotients. At N = rQ + u + w − 1 the coefficient drops by exactly min(u, r − w). Removing a quotient unit and a stride term leaves the difference unchanged because the remaining ordinary summand has equal coefficients at the two inspected indices. When Q is zero, the difference comes from the first two stride windows. Twice N is at most the degree. The reciprocal symmetry of each factor reflects the drop into a later rise.

Proposition 5.3 proves the one-factor case, and Proposition 4.5 proves the two-factor case at stride two. The remaining two-factor strides and all three-factor strides follow from the same coefficient calculation. The uniform stride-at-most-three branch is refuted by the six-factor product at stride three.

## References

- Truth anchor: `D5/S3/Combinatorics/Polynomials/QProductSmallNecessity.result`
- Dependency: [D5/S0/Certificates/Polynomials/QProductNecessityRefutation](../../../S0/Certificates/Polynomials/QProductNecessityRefutation.md)
