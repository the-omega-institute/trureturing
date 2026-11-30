# Interval continuants and their defects

## Abstract

Telescoping against a leading reference gives a finite scalar recurrence for every interval coefficient.

**Definition 1.1 (Continuant from the right endpoint).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Write K(s,n) for the actual continuant on vertices [s,s + n) with real edge weights b. Then K(s,0) = 1, K(s,1) = 1 + X, and K(s,n + 2) = (1 + X)·K(s,n + 1) − X·C(b(s + n + 1))·K(s,n). Edge h joins h − 1 and h, and C embeds a real scalar as a constant polynomial.

**Theorem 1.2 (Equivalent expansion from the left endpoint).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_step_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_step_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For every s and n, K(s,n + 2) = (1 + X)·K(s + 1,n + 1) − X·C(b(s + 1))·K(s + 2,n).

**Definition 1.3 (Leading reference continuant).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Write E(n) for the length-n interval continuant started at vertex zero using the reference weights a in place of b.

**Theorem 1.4 (Leading reference recurrence).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For any real reference sequence a, E(n + 2) = (1 + X)·E(n + 1) − X·C(a(n + 1))·E(n).

**Theorem 1.5 (Telescoping against the reference).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_telescope`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_telescope` (`✓ std3`). ∎

*Citation.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For length n + 1 the continuant is E(n + 1) plus a sum over 0 ≤ i < n. Its summand is X·C(a(i + 1) − b(s + i + 1))·E(i)·K(s + i + 2,n − (i + 1)). The selected edge joins s + i and s + i + 1, so the remaining interval starts at s + i + 2. This is Zeng's Lemma 2.1 with the reference indices starting afresh at the left endpoint.

**Definition 1.6 (Recursion on the first chosen edge).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.resetReference`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.resetReference` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Write T(s,n) for the reset sum with weights a and b. Its empty-interval value is one. At length n + 1 use the telescoping sum with T in place of K on the suffix. The leading term E(n + 1) selects no edge. Iteration selects edges with disjoint endpoints and restarts the reference indices at each new suffix.

**Theorem 1.7 (Equality with the actual continuant).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_eq_resetReference`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_eq_resetReference` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For arbitrary real a and b and every s and n, K(s,n) = T(s,n), including n = 0.

**Theorem 1.8 (Constant coefficient).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_succ_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_succ_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

At length n + 1, the degree-zero coefficient of T(s,n + 1) is the degree-zero coefficient of E(n + 1). Every chosen-edge term carries a factor X.

**Theorem 1.9 (Coefficient convolution after a chosen edge).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_succ_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_succ_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

At degree d + 1 and length n + 1, start with the degree-(d + 1) coefficient of E(n + 1). For each 0 ≤ i < n, add a(i + 1) − b(s + i + 1) times the sum over natural p + q = d of the degree-p coefficient of E(i) times the degree-q coefficient of T(s + i + 2,n − (i + 1)). The factor X uses one degree.

**Definition 1.10 (Scalar recursion with a reference table).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.resetReferenceCoeff`

*Formalization.* `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.resetReferenceCoeff` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

For a table e(m,d), write U(s,n,d) for the scalar reset formula. At n = 0 its value is one for d = 0 and zero otherwise. At positive length n + 1 and degree zero it is e(n + 1,0). At degree d + 1 it is e(n + 1,d + 1) plus, for each 0 ≤ i < n, the defect a(i + 1) − b(s + i + 1) times the sum of e(i,p)·U(s + i + 2,n − (i + 1),q) over all natural p + q = d.

**Theorem 1.11 (All interval coefficients).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_intervalContinuant_eq_resetReferenceCoeff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_intervalContinuant_eq_resetReferenceCoeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

If e(m,d) is the degree-d coefficient of E(m) for all m and d, the degree-d coefficient of K(s,n) equals U(s,n,d) for all natural s, n and d. The identity includes the empty interval and degrees beyond the polynomial's support.

**Theorem 1.12 (Nonnegative reset coefficients).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Assume every coefficient of E(m) is nonnegative for m ≤ n, and b(h) ≤ a(h − u) whenever s ≤ u < h < s + n. Then every coefficient of T(s,n) is nonnegative. The dominance condition applies at each suffix start u and includes exactly the eligible edge positions.

**Theorem 1.13 (Nonnegative actual interval coefficients).**

Lean statement: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_intervalContinuant_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_intervalContinuant_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jiang Zeng (2026). *Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation*. DOI: [10.48550/arXiv.2610.19548](https://doi.org/10.48550/arXiv.2610.19548). URL: <https://arxiv.org/html/2610.19548v3>.

*Commentary.*

Under the same reference coefficient and suffix dominance hypotheses, every coefficient of K(s,n) is nonnegative by its equality with T(s,n).

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_intervalContinuant_eq_resetReferenceCoeff`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_intervalContinuant_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_succ_succ`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.coeff_resetReference_succ_zero`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_eq_resetReference`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_step_left`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_telescope`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference_step`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.resetReference`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.resetReferenceCoeff`
