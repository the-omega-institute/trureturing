# Interval continuants and their defects

## Abstract

Telescoping against a leading reference expresses an interval continuant using strictly shorter suffixes.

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

## References

- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_step_left`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.intervalContinuant_telescope`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference`
- Truth anchor: `D5/S3/Combinatorics/Hankel/ContinuousNarayana/IntervalDefects.leadingReference_step`
