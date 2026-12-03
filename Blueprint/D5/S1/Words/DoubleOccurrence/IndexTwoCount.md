# Conjecture 6.1 from Pattern Recurrence Indices of Double Occurrence Words

## Abstract

The index-two count of leximin double occurrence words is the cubic of Conjecture 6.1.

**Theorem 1.1 (The number of leximin words of index two).**

$$\forall n: \mathbb{N}, n \geq 3 \implies a_{n,2} = \frac{7 n^{3} - 18 n^{2} - 7 n + 30}{3}$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/DoubleOccurrence/IndexTwoCount.conjecture_6_1` (`✓ std3`). ∎

*Resolves.* `Problems/cohen-rider-riehl-wang-hu-2026-index-two` (proved) by `D5/S1/Words/DoubleOccurrence/IndexTwoCount.conjecture_6_1`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cohen-rider-riehl-wang-hu-2026-index-two","declaration_gid":"D5/S1/Words/DoubleOccurrence/IndexTwoCount.conjecture_6_1","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu (2026). *Pattern Recurrence Indices of Double Occurrence Words*. URL: <https://arxiv.org/abs/2612.00880v1>.

*Commentary.*

“For every integer $n \geq 3$, the number of leximin DOWs of size $n$ with pattern recurrence index two is $a_{n,2} = \frac{7}{3} n^{3} - 6 n^{2} - \frac{7}{3} n + 10$.” (Section 6, Conjecture 6.1, equation (2).)

The subtype counts length twice n, and every occurring letter has multiplicity two, so size is n. Its leximin condition counts one word in each class under relabeling. The two-step reduction condition excludes a one-step reduction. The polynomial numerator is nonnegative and divisible by three on the stated range.

## References

- Truth anchor: `D5/S1/Words/DoubleOccurrence/IndexTwoCount.conjecture_6_1`
- Dependency: [D5/S1/Words/DoubleOccurrence/Arithmetic](Arithmetic.md)
- Dependency: [D5/S1/Words/DoubleOccurrence/Histogram](Histogram.md)
- Dependency: [D5/S1/Words/DoubleOccurrence/Summation](Summation.md)
