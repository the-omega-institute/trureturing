# McGarvey's Fibonacci-exponent recurrence

## Abstract

McGarvey's Fibonacci-exponent recurrence has the conjectured double-exponential asymptotic.

**Definition 1.1 (The sequence A135422).**

Lean statement: `D5/S1/Recurrence/Asymptotic/McGarveyA135422.sequence`

*Formalization.* `D5/S1/Recurrence/Asymptotic/McGarveyA135422.sequence` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gerald McGarvey (2007). *OEIS A135422, Fibonacci-exponent recurrence*. URL: <https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A135/A135422.seq>.

*Commentary.*

Write F for the Fibonacci sequence with F(0)=0 and F(1)=1. The natural-valued sequence starts at a(1)=1. For each natural n≥2, a(n) sums a(k) raised to F(n−k) over the natural indices 1≤k<n. The auxiliary value a(0)=0 is outside the range of the recurrence.

**Definition 1.2 (The exact shift).**

Lean statement: `D5/S1/Recurrence/Asymptotic/McGarveyA135422.exponentShift`

*Formalization.* `D5/S1/Recurrence/Asymptotic/McGarveyA135422.exponentShift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gerald McGarvey (2007). *OEIS A135422, Fibonacci-exponent recurrence*. URL: <https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A135/A135422.seq>.

*Commentary.*

Let φ=(1+√5)/2 and let log denote the natural logarithm. The real shift c is 4 + log(√5·log(φ)/log(4))/log(φ). Its decimal expansion begins 3.47348961175710091.

**Theorem 1.3 (The double-exponential equivalent).**

Lean statement: `D5/S1/Recurrence/Asymptotic/McGarveyA135422.result`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Asymptotic/McGarveyA135422.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a135422-mcgarvey-double-exponential` (proved) by `D5/S1/Recurrence/Asymptotic/McGarveyA135422.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a135422-mcgarvey-double-exponential","declaration_gid":"D5/S1/Recurrence/Asymptotic/McGarveyA135422.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Gerald McGarvey (2007). *OEIS A135422, Fibonacci-exponent recurrence*. URL: <https://github.com/oeis/oeisdata/blob/1adc65f9f1fda16f4c380b63a2d49e283518ee11/seq/A135/A135422.seq>.

*Commentary.*

As the natural index n tends to infinity, the quotient φ raised to φ raised to (n−c), divided by a(n), tends to 1. Here n is cast to a real before subtracting c. Both powers of φ and the division are over the reals.

The index k=4 contributes exactly 4 raised to F(n−4). Fibonacci addition gives a uniform exponent gap for every 7≤k<n under the inductive upper bound on a(k). The number of indices is at most 2 raised to F(n−8)+1, so the entire tail fits within the induction budget. The fixed indices give separate exact or bounded powers of two. The normalized error is at most 7 divided by 2 raised to F(n−9) for n≥9.

Binet's formula changes the ratio of the proposed numerator and the k=4 term into a power of 4 whose exponent is ((1−√5)/2) raised to (n−4), divided by √5. That exponent tends to zero, while the sequence divided by its k=4 term tends to one. Their quotient gives McGarvey's limit.

## References

- Truth anchor: `D5/S1/Recurrence/Asymptotic/McGarveyA135422.exponentShift`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/McGarveyA135422.result`
- Truth anchor: `D5/S1/Recurrence/Asymptotic/McGarveyA135422.sequence`
