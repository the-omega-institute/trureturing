# Lag residues in the Isgur–Kuznetsov–Tanny recurrence

## Abstract

Summing a nested ceiling identity over a complete period determines the lag residues.

**Definition 1.1 (Integer ceiling division).**

Lean statement: `D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.ceilDiv`

*Formalization.* `D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.ceilDiv` (`✓ std3`).

*Citation.* Abraham Isgur, Vitaly Kuznetsov, and Stephen M. Tanny (2012). *Nested Recursions with Ceiling Function Solutions*. DOI: [10.48550/arXiv.1204.6714](https://doi.org/10.48550/arXiv.1204.6714). URL: <https://arxiv.org/pdf/1204.6714v1#page=8>.

*Commentary.*

For positive q, the ceiling of x/q is the Euclidean quotient of x + q − 1 by q for every integer x.

**Theorem 1.2 (Conjecture 3.2 with global lag-residue counts).**

Lean statement: `D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.conjecture_3_2`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.conjecture_3_2` (`✓ std3`). ∎

*Resolves.* `Problems/isgur-kuznetsov-tanny-2012-conjecture-3-2` (proved) by `D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.conjecture_3_2`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"isgur-kuznetsov-tanny-2012-conjecture-3-2","declaration_gid":"D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.conjecture_3_2","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Abraham Isgur, Vitaly Kuznetsov, and Stephen M. Tanny (2012). *Nested Recursions with Ceiling Function Solutions*. DOI: [10.48550/arXiv.1204.6714](https://doi.org/10.48550/arXiv.1204.6714). URL: <https://arxiv.org/pdf/1204.6714v1#page=8>.

*Commentary.*

Let q ≥ 2. Substitute the ceiling of n/q into equation (1.1), with q outer terms, q − 1 inner terms per outer term, and additive constant zero. Assume the resulting identity for every integer n above a fixed threshold. The shifts and lags are integers, which includes the positive lags of the source.

Across the whole array, the zero residue occurs zero times and each nonzero residue occurs exactly q times. In particular, q divides none of the lags, and q times the sum of the shifts equals the sum of the lags.

Write each lag as q times its Euclidean quotient plus its remainder. At n = qm + r, each inner ceiling is m minus that quotient plus the indicator that its remainder is less than r. Sum the reduced identity over q consecutive values of m inside the tail.

At r = 0 the period sum fixes the sum of the quotient-adjusted shifts. For 1 ≤ r ≤ q it gives exactly q(r − 1) remainders less than r. Consecutive differences give the residue counts. Summing these thresholds by lag recovers the remainder sum, which gives the shift balance.

## References

- Truth anchor: `D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.ceilDiv`
- Truth anchor: `D5/S1/Recurrence/MetaFibonacci/IsgurCeilingRecurrence.conjecture_3_2`
