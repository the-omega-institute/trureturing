# Linear recurrences for fixed-multiplicity Schreier multisets

## Abstract

A determinant recurrence for fixed-multiplicity Schreier counts and the four printed lag equations.

**Definition 1.1 (Ground multiset).**

$$\forall s \in \mathbb{N}, n \in \mathbb{N},\; \operatorname{ground}\left(s, n\right) = \sum_{i \in \operatorname{Icc}\left(1, n - 1\right)} \operatorname{replicate}\left(s, i\right) + \{n\}$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.ground` (`✓ std3`).

*Citation.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Each natural number from 1 through n−1 has multiplicity s. The sum adds multisets, and the entry n is added once.

**Definition 1.2 (Admissible submultisets).**

$$\forall s \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N}, n \in \mathbb{N},\; \operatorname{family}\left(s, p, q, n\right) = \left\{F \in \operatorname{Multiset}\left(\mathbb{N}\right) \mid (\forall x \in \mathbb{N},\; \operatorname{count}\left(x, F\right) \le \operatorname{count}\left(x, \operatorname{ground}\left(s, n\right)\right)) \land n \in F \land p \cdot \left|F\right| \le q \cdot \min \operatorname{support}\left(F\right)\right\}$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.family` (`✓ std3`).

*Citation.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Choose a submultiset F of the ground multiset containing n and satisfying p times its multiset cardinality at most q times the minimum of its support. The occurrence of n supplies nonemptiness. Taking the finite set of powerset entries makes equal submultisets count once.

**Definition 1.3 (Counting sequence).**

$$\forall s \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N}, n \in \mathbb{N},\; \left(a_{s,p,q}\right)\left(n\right) = \left\{\begin{aligned}0,\quad&n = 0\\\left|\operatorname{family}\left(s, p, q, n\right)\right|,\quad&0 < n\end{aligned}\right.$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.a` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

At positive n the term is the cardinality of the admissible family at n. Its extension at n = 0 is zero.

**Definition 1.4 (Composition parts).**

$$\forall p \in \mathbb{N}, q \in \mathbb{N}, s \in \mathbb{N}, j \in \operatorname{Fin}\left(s + 1\right),\; \left(w_{s,p,q}\right)\left(j\right) = q + p \cdot \operatorname{val}\left(j\right)$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.weight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

The digit j has natural value val(j) from 0 through s. Its weight is q + p times that value.

**Definition 1.5 (Ordered composition counts).**

$$\forall s \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N},\; (0 < q) \implies (\forall m \in \mathbb{Z},\; \left(c_{s,p,q}\right)\left(m\right) = \left\{\begin{aligned}\left|\left\{L \in \operatorname{List}\left(\operatorname{Fin}\left(s + 1\right)\right) \mid \operatorname{sum}\left(\operatorname{map}\left(w_{s,p,q}, L\right)\right) = \operatorname{toNat}\left(m\right)\right\}\right|,\quad&0 \le m\\0,\quad&m < 0\end{aligned}\right.)$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.c` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

For q > 0 the set of digit lists at each nonnegative total is finite. Mapping the weights over a list preserves the order and each occurrence. When p > 0 the weights distinguish the digits, so the count then also counts ordered lists of weights with that total.

**Definition 1.6 (Companion dimension).**

$$\forall s \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N},\; \operatorname{order}\left(s, p, q\right) = q + p \cdot s$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.order` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

The dimension d = q + ps is the largest part and bounds the recurrence order.

**Definition 1.7 (Integer companion matrix).**

$$\forall s \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N},\; \forall i \in \operatorname{Fin}\left(\operatorname{order}\left(s, p, q\right)\right), j \in \operatorname{Fin}\left(\operatorname{order}\left(s, p, q\right)\right),\; \operatorname{M}\left(s, p, q\right)_{i,j} = \left\{\begin{aligned}1,\quad&(\operatorname{val}\left(i\right) = 0 \land (\exists k \in \operatorname{Fin}\left(s + 1\right),\; \operatorname{val}\left(j\right) + 1 = \left(w_{s,p,q}\right)\left(k\right))) \lor \operatorname{val}\left(i\right) = \operatorname{val}\left(j\right) + 1\\0,\quad&\text{otherwise}\end{aligned}\right.$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.companion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

With zero-based row and column indices, the first row is one at column j exactly when j + 1 is a part. The subdiagonal is one. The other entries are zero.

**Definition 1.8 (Determinant polynomial).**

$$\forall s \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N},\; \operatorname{D}\left(s, p, q\right) = \operatorname{det}\left(I - X \cdot \operatorname{map}\left(C, \operatorname{M}\left(s, p, q\right)^{q}\right)\right)$$

*Formalization.* `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.D` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

The determinant is a polynomial in X over the integers. Here I is the identity matrix of the companion dimension and C embeds integers as constant polynomials. The map applies C entrywise to the powered matrix.

**Theorem 1.9 (Problem 2. The determinant recurrence).**

$$\begin{aligned}&\forall s \in \mathbb{N}, p \in \mathbb{N}, q \in \mathbb{N},\; (0 < s \land 0 < p \land 0 < q) \implies \\&\quad\text{let} d = \operatorname{order}\left(s, p, q\right), P = \operatorname{D}\left(s, p, q\right) \text{in}\\&\quad\left(\begin{aligned}&P = \operatorname{det}\left(I - X \cdot \operatorname{map}\left(C, \operatorname{M}\left(s, p, q\right)^{q}\right)\right)\\&\land (\operatorname{coeff}\left(P, 0\right) = 1)\\&\land (\operatorname{natDegree}\left(P\right) \le d)\\&\land (\forall n \in \mathbb{N},\; (d < n) \implies (\operatorname{int}\left(\left|\operatorname{family}\left(s, p, q, n\right)\right|\right) = -\sum_{i \in \operatorname{Icc}\left(1, d\right)} \operatorname{coeff}\left(P, i\right) \cdot \operatorname{int}\left(\left|\operatorname{family}\left(s, p, q, n - i\right)\right|\right)))\\&\land (\left(a_{s,p,q}\right)\left(0\right) = 0)\\&\land (\operatorname{int}\left(\left(a_{s,p,q}\right)\left(d\right)\right) = -\sum_{i \in \operatorname{Icc}\left(1, d\right)} \operatorname{coeff}\left(P, i\right) \cdot \operatorname{int}\left(\left(a_{s,p,q}\right)\left(d - i\right)\right))\\&\land (\forall n \in \mathbb{N},\; \left(a_{s,p,q}\right)\left(n\right) = \sum_{r \in \operatorname{Fin}\left(q\right)} \left(c_{s,p,q}\right)\left(\operatorname{int}\left(q\right) \cdot \operatorname{int}\left(n\right) - \operatorname{int}\left(p\right) - \operatorname{int}\left(\operatorname{val}\left(r\right)\right)\right))\\&\land (\left(c_{s,p,q}\right)\left(0\right) = 1)\\&\land (\forall m \in \mathbb{Z},\; (m < 0) \implies (\left(c_{s,p,q}\right)\left(m\right) = 0))\\&\land (\forall m \in \mathbb{N},\; (0 < m) \implies (\left(c_{s,p,q}\right)\left(\operatorname{int}\left(m\right)\right) = \sum_{j \in \operatorname{Fin}\left(s + 1\right)} \left(c_{s,p,q}\right)\left(\operatorname{int}\left(m\right) - \operatorname{int}\left(\left(w_{s,p,q}\right)\left(j\right)\right)\right)))\end{aligned}\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.problem2_positive` (`✓ std3`). ∎

*Resolves.* `Problems/chu-2026-schreier-multiset-problem-two` (proved) by `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.problem2_positive`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chu-2026-schreier-multiset-problem-two","declaration_gid":"D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.problem2_positive","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

For every positive s, p and q, the polynomial has constant coefficient one and degree at most d. At every n > d, each lag uses a positive source index. The zero extension gives the equation at n = d. The function int embeds natural counts and values into the integers. Subtraction on natural lag indices is natural subtraction. For an admissible F, set t = ceil(p times the cardinality of F divided by q) and r = qt − p times that cardinality. Reading each multiplicity j at t through n−1 as q + pj gives a list of total qn − p − r. In reverse, a list of length L places its digits starting at n−L and restores the single n. The total and 0 ≤ r < q recover t and ensure admissibility. The initial-value formula sums composition counts at qn − p − r over the tags. The empty list gives c(0) = 1. Deleting the first part gives the recurrence at positive m. The companion-vector identity, geometric matrix sum and adjugate give the polynomial divisibility. A degree bound then gives the recurrence by coefficient extraction.

**Theorem 1.10 (Item 2. The (2, 1, 3) recurrence).**

$$\begin{aligned}&\forall n \in \mathbb{N},\; 6 \le n \implies \\&\quad\text{let} A = (m \in \mathbb{N} \mapsto \operatorname{int}\left(\left|\operatorname{family}\left(2, 1, 3, m\right)\right|\right)) \text{in}\\&\quad\operatorname{A}\left(n\right) = 3\cdot\operatorname{A}\left(n - 1\right) - 3\cdot\operatorname{A}\left(n - 2\right) + 4\cdot\operatorname{A}\left(n - 3\right) - 2\cdot\operatorname{A}\left(n - 4\right) + \operatorname{A}\left(n - 5\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item2_positive` (`✓ std3`). ∎

*Resolves.* `Problems/chu-2026-schreier-multiset-item-2` (proved) by `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item2_positive`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chu-2026-schreier-multiset-item-2","declaration_gid":"D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item2_positive","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 4, −2, 1. The quotient in the polynomial certificate has degree at most 12.

**Theorem 1.11 (Item 3. The (2, 1, 4) recurrence).**

$$\begin{aligned}&\forall n \in \mathbb{N},\; 6 \le n \implies \\&\quad\text{let} A = (m \in \mathbb{N} \mapsto \operatorname{int}\left(\left|\operatorname{family}\left(2, 1, 4, m\right)\right|\right)) \text{in}\\&\quad\operatorname{A}\left(n\right) = 3\cdot\operatorname{A}\left(n - 1\right) - 3\cdot\operatorname{A}\left(n - 2\right) + 3\cdot\operatorname{A}\left(n - 3\right) + 2\cdot\operatorname{A}\left(n - 4\right) + \operatorname{A}\left(n - 5\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item3_positive` (`✓ std3`). ∎

*Resolves.* `Problems/chu-2026-schreier-multiset-item-3` (proved) by `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item3_positive`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chu-2026-schreier-multiset-item-3","declaration_gid":"D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item3_positive","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Printed page 19. For n ≥ 6, the lag coefficients in order are 3, −3, 3, 2, 1. The quotient in the polynomial certificate has degree at most 17.

**Theorem 1.12 (Item 4. The (2, 1, 5) recurrence).**

$$\begin{aligned}&\forall n \in \mathbb{N},\; 8 \le n \implies \\&\quad\text{let} A = (m \in \mathbb{N} \mapsto \operatorname{int}\left(\left|\operatorname{family}\left(2, 1, 5, m\right)\right|\right)) \text{in}\\&\quad\operatorname{A}\left(n\right) = 5\cdot\operatorname{A}\left(n - 1\right) - 10\cdot\operatorname{A}\left(n - 2\right) + 10\cdot\operatorname{A}\left(n - 3\right) - 4\cdot\operatorname{A}\left(n - 5\right) + \operatorname{A}\left(n - 6\right) + \operatorname{A}\left(n - 7\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item4_positive` (`✓ std3`). ∎

*Resolves.* `Problems/chu-2026-schreier-multiset-item-4` (proved) by `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item4_positive`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chu-2026-schreier-multiset-item-4","declaration_gid":"D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item4_positive","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Hùng Việt Chu; Yubo Geng; Julian King; Steven J. Miller; Garrett Tresch; Zachary Louis Vasseur (2026). *Linear Recurrences from Counting Schreier-Type Multisets*. DOI: [10.5281/zenodo.19949535](https://doi.org/10.5281/zenodo.19949535). URL: <https://math.colgate.edu/~integers/aa53/aa53.pdf>.

*Commentary.*

Printed page 20. For n ≥ 8, the lag coefficients in order are 5, −10, 10, 0, −4, 1, 1. The quotient in the polynomial certificate has degree at most 32.

**Theorem 1.13 (Item 5. The (2, 3, 2) recurrence).**

$$\begin{aligned}&\forall n \in \mathbb{N},\; 8 \le n \implies \\&\quad\text{let} A = (m \in \mathbb{N} \mapsto \operatorname{int}\left(\left|\operatorname{family}\left(2, 3, 2, m\right)\right|\right)) \text{in}\\&\quad\operatorname{A}\left(n\right) = \operatorname{A}\left(n - 1\right) + 2\cdot\operatorname{A}\left(n - 4\right) + \operatorname{A}\left(n - 5\right) + \operatorname{A}\left(n - 6\right) + \operatorname{A}\left(n - 7\right)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item5_positive` (`✓ std3`). ∎

*Resolves.* `Problems/chu-2026-schreier-multiset-item-5` (proved) by `D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item5_positive`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chu-2026-schreier-multiset-item-5","declaration_gid":"D5/S1/Recurrence/SchreierMultisets/ChuSchreierMultisetProblemTwo.item5_positive","resolution_kind":"proved"} -->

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
