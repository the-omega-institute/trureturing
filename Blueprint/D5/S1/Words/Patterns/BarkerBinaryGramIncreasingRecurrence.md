# The OEIS A181270 increasing binary Gram-row recurrence

## Abstract

Barker's recurrence for strictly increasing binary rows and Gram rows.

**Definition 1.1 (The literal matrix count).**

$$\forall n \in Nat,\; a181270\left(n\right) = card\left(\{m : Fin\left(n\right) \to Bool \times Bool \mid rowsIncreasing\left(m\right) \land gramIncreasing\left(gram\left(m\right)\right)\}\right)$$

*Formalization.* `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.a181270` (`✓ std3`).

*Citation.* R. H. Hardin (2010). *OEIS A181270, binary matrices with increasing input rows and mod-2 Gram rows*. URL: <https://oeis.org/A181270>.

*Commentary.*

R. H. Hardin's OEIS A181270 entry (Oct 10 2010) defines the count in its NAME field. A function from Fin n to Bool × Bool lists the n columns of one binary 2-by-n matrix, with false representing zero. List.Lex compares the input rows in column order. The dot product uses conjunction to multiply bits and XOR to add them. For rows x and y the Gram triple is (p,q,r) = (x·x,x·y,y·y). Its Gram rows (p,q) and (q,r) are compared with the same strict lexicographic order. The filter counts each matrix once.

**Theorem 1.2 (The recurrence at every width at least five).**

$$\forall n \in Nat,\; 5 \le n \Rightarrow a181270\left(n\right) + 16 \cdot a181270\left(n - 3\right) = 4 \cdot a181270\left(n - 1\right) + 4 \cdot a181270\left(n - 2\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a181270-barker-binary-gram-increasing-recurrence` (proved) by `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a181270-barker-binary-gram-increasing-recurrence","declaration_gid":"D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin (2010). *OEIS A181270, binary matrices with increasing input rows and mod-2 Gram rows*. URL: <https://oeis.org/A181270>.

*Commentary.*

Colin Barker's FORMULA conjecture (Mar 27 2018) states the recurrence for n > 4. The increasing Gram comparison accepts exactly 001, 010 and 011. The eight-character expansion of its indicator has coefficients 3 when the last two mask bits vanish and −1 otherwise, before division by eight. For fixed mask (a,b,c), equal columns have total weight U = 1 + (−1)^(a+b+c), the first unequal column 01 has weight V = (−1)^c, and unrestricted columns have total weight W = U + (−1)^a + (−1)^c. The geometric convolution comes from choosing the first unequal column. The (2,0) and (0,2) convolutions cancel with opposite coefficients. For n ≥ 2 the remaining terms yield 16a(n) = 3·4^n − 3·2^n − (−2)^n. This is 16 times Václav Kotěšovec's empirical FORMULA (Nov 27 2012), 3·4^(n−2) − (3 + (−1)^n)·2^(n−4), for the same widths. Each power satisfies Barker's recurrence, and at n ≥ 5 all four indices are at least two. The negative summand is moved to the left.

**Theorem 1.3 (The discrepancy at width four).**

$$a181270\left(4\right) + 16 \cdot a181270\left(1\right) = 4 \cdot a181270\left(3\right) + 4 \cdot a181270\left(2\right) + 8$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.width_four_residual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* R. H. Hardin (2010). *OEIS A181270, binary matrices with increasing input rows and mod-2 Gram rows*. URL: <https://oeis.org/A181270>.

*Commentary.*

The same convolution gives a(1) = 1. The closed formula gives the counts at widths two through four. Substitution gives the positive residual eight.

## References

- Truth anchor: `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.a181270`
- Truth anchor: `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.result`
- Truth anchor: `D5/S1/Words/Patterns/BarkerBinaryGramIncreasingRecurrence.width_four_residual`
