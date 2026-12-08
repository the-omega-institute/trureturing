# Linear recurrences for fixed-multiplicity Schreier multisets

## Abstract

A determinant recurrence for fixed-multiplicity Schreier counts and the four printed lag equations.

**Definition 1.1 (Ground multiset).**

$$\operatorname{ground}\left(s, n\right) = \Sigma_{1 \le i < n} \operatorname{replicate}\left(s, i\right) + \{n\}$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.ground` (`✓ std3`).

*Citation.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Each integer from 1 through n−1 has multiplicity s. The entry n has multiplicity one.

**Definition 1.2 (Admissible submultisets).**

$$\operatorname{A}\left(s, p, q, n\right) = \{F \mid F \subseteq \operatorname{ground}\left(s, n\right) \land n \in F \land p\left|F\right| \le q\,\min F\}$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.family` (`✓ std3`).

*Citation.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Choose a submultiset F of the ground multiset containing n and satisfying p times its multiset cardinality at most q times its minimum. The occurrence of n supplies nonemptiness. Taking the finite set of powerset entries makes equal submultisets count once.

**Definition 1.3 (Counting sequence).**

$$\begin{aligned}a_{n} = \left|\operatorname{A}\left(s, p, q, n\right)\right|\quad n > 0\\a_{0} = 0\end{aligned}$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.a` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

At positive n the term is the cardinality of the admissible family at n. Its extension at n = 0 is zero.

**Definition 1.4 (Composition parts).**

$$w_{j} = q + pj\quad0 \le j \le s$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.weight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

The part associated to digit j is q + pj, where j ranges from 0 through s.

**Definition 1.5 (Ordered composition counts).**

$$\begin{aligned}c_{m} = \left|\{L \mid \operatorname{sum}\left(L\right) = m, \forall w \in L, w \in \{w_{0}, ..., w_{s}\}\}\right|\quad m \ge 0\\c_{m} = 0\quad m < 0\end{aligned}$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.c` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

At a nonnegative integer m, count lists of digits whose associated parts sum to m. Positive p makes the parts distinct. The count at a negative integer is zero.

**Definition 1.6 (Companion dimension).**

$$d = q + ps$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.order` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

The dimension d = q + ps is the largest part and bounds the recurrence order.

**Definition 1.7 (Integer companion matrix).**

$$\begin{aligned}M_{i,j} \in \{0,1\}\\M_{i,j} = 1\quad \iff\quad(i = 0 \land j + 1 \in \{w_{0}, ..., w_{s}\}) \lor i = j + 1\end{aligned}$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.companion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

With zero-based row and column indices, the first row is one at column i exactly when i + 1 is a part. The subdiagonal is one. The other entries are zero.

**Definition 1.8 (Determinant polynomial).**

$$\operatorname{D}\left(X\right) = \operatorname{det}\left(I - X \cdot M^{q}\right)$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.D` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

For the companion matrix M, the polynomial is det(I − X M^q) over the integers.

**Theorem 1.9 (Problem 2. The determinant recurrence).**

$$\begin{aligned}\forall s,p,q \ge 1,\quad \operatorname{D}\left(X\right) = \operatorname{det}\left(I - X \cdot M^{q}\right)\\D_{0} = 1\quad \operatorname{deg}\left(D\right) \le d\\a_{n} = -\sum_{i = 1}^{d} D_{i} a_{n - i}\quad \forall n > d\\a_{0} = 0\quad a_{d} = -\sum_{i = 1}^{d} D_{i} a_{d - i}\\a_{n} = \sum_{r = 0}^{q - 1} c_{q \cdot n - p - r}\quad \forall n \ge 0\\c_{0} = 1\quad c_{m} = 0\quad \forall m < 0\\c_{m} = \sum_{j = 0}^{s} c_{m - w_{j}}\quad \forall m > 0\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.problem2_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

For every positive s, p and q, the polynomial has constant coefficient one and degree at most d. At every n > d, each lag uses a positive source index. The zero extension gives the equation at n = d. For an admissible F, set t = ceil(p times the cardinality of F divided by q) and r = qt − p times that cardinality. Reading each multiplicity j at t through n−1 as q + pj gives a list of total qn − p − r. In reverse, a list of length L places its digits starting at n−L and restores the single n. The total and 0 ≤ r < q recover t and ensure admissibility. The initial-value formula sums composition counts at qn − p − r over the tags. The empty list gives c(0) = 1. Deleting the first part gives the recurrence at positive m. The companion-vector identity, geometric matrix sum and adjugate give the polynomial divisibility. A degree bound then gives the recurrence by coefficient extraction.

**Theorem 1.10 (Item 2. The (2, 1, 3) recurrence).**

$$a_{n} = 3a_{n - 1} - 3a_{n - 2} + 4a_{n - 3} - 2a_{n - 4} + a_{n - 5}\quad \forall n \ge 6$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item2_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 4, −2, 1. The quotient in the polynomial certificate has degree at most 12.

**Theorem 1.11 (Item 3. The (2, 1, 4) recurrence).**

$$a_{n} = 3a_{n - 1} - 3a_{n - 2} + 3a_{n - 3} + 2a_{n - 4} + a_{n - 5}\quad \forall n \ge 6$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item3_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 3, 2, 1. The quotient in the polynomial certificate has degree at most 17.

**Theorem 1.12 (Item 4. The (2, 1, 5) recurrence).**

$$a_{n} = 5a_{n - 1} - 10a_{n - 2} + 10a_{n - 3} - 4a_{n - 5} + a_{n - 6} + a_{n - 7}\quad \forall n \ge 8$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item4_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Printed page 20. For n ≥ 8, the lag coefficients in order are 5, −10, 10, 0, −4, 1, 1. The quotient in the polynomial certificate has degree at most 32.

**Theorem 1.13 (Item 5. The (2, 3, 2) recurrence).**

$$a_{n} = a_{n - 1} + 2a_{n - 4} + a_{n - 5} + a_{n - 6} + a_{n - 7}\quad \forall n \ge 8$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item5_positive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Printed page 20. For n ≥ 8, the lag coefficients in order are 1, 0, 0, 2, 1, 1, 1. The quotient in the polynomial certificate has degree at most 7.

Each printed equation starts where all displayed lags are in the positive-index sequence. In each certificate the lag polynomial evaluated at X^q times the tag polynomial is divisible over the integers by the composition denominator.

## References

- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.D`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.a`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.c`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.companion`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.family`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.ground`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item2_positive`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item3_positive`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item4_positive`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item5_positive`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.order`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.problem2_positive`
- Truth anchor: `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.weight`
