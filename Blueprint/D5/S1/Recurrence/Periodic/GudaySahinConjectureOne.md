# Güday–Sahin Conjecture 1

## Abstract

One real sequence solving a period-four, order-five recurrence defeats every choice of signs at arbitrarily large indices.

**Definition 1.1 (The proposed signed recurrence).**

$$claim \Leftrightarrow \left(\forall r \in \mathbb{N},\; \forall m \in \mathbb{N},\; 0 < r \Rightarrow \left(r < m \Rightarrow \left(\forall a \in \operatorname{Fin}\left(r\right) \to \left(\operatorname{Fin}\left(m + 1\right) \to \mathbb{R}\right),\; \forall q \in \mathbb{N} \to \mathbb{R},\; \left(\forall i \in \operatorname{Fin}\left(r\right),\; \operatorname{a}\left(i, 0\right) = 1\right) \Rightarrow \left(\operatorname{sourceRecurrence}\left(a, q\right) \Rightarrow \left(\exists b \in \operatorname{LagVector}\left(r, m\right) \to Bool,\; \forall n \in \mathbb{N},\; m \cdot r \le n \Rightarrow \operatorname{signedRecurrenceAt}\left(a, q, b, n\right)\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.claim` (`✓ std3`).

*Citation.* Emre Güday, Murat Sahin (2026). *Linear Recurrence Relations Satisfied by the General Conditional Sequences*. DOI: [10.5281/zenodo.18154045](https://doi.org/10.5281/zenodo.18154045). URL: <https://math.colgate.edu/~integers/aa5/aa5.pdf>.

*Commentary.*

The natural numbers r and m satisfy 0 < r < m. The real rows a have zero-based row indices 0 through r − 1 and lag indices 0 through m. The lag-zero entries are one, as in Example 4. The real sequence q has arbitrary initial values q(0), …, q(m − 1). The predicate sourceRecurrence requires q(n) = Σ from j = 1 to m of a(n mod r, j) q(n − j) at every n ≥ m, as in equation (1).

A lag vector in LagVector(r,m) chooses one lag in 0 through m for each row. Conjecture 1 defines A(d) for degrees d = 0, r, …, mr. The coefficient A(d) sums the signed products of the corresponding row entries over all vectors with total lag d. For each row i from 1 through r − 1 the lag at i must be incongruent modulo r to the lag at row zero plus i. The Boolean function b assigns a sign independently to each vector, with true selecting −1 and false selecting +1. Each vector belongs to a unique degree, and the same function is used at every sequence index.

The predicate signedRecurrenceAt requires q(n) = Σ from j = 1 to m of A(jr) q(n − jr) with those coefficients. The displayed recurrence in Conjecture 1 has largest lag mr. The formal claim requires the equality for every n ≥ mr, the natural range for all of those sequence terms. The right-hand side uses only the positive degrees r, 2r, …, mr. Section 3.2 reuses A(d) in Conjecture 2 for the count of admissible ordered triples when r = 3.

**Theorem 1.2 (Refutation at arbitrarily large indices).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.result` (`✓ std3`). ∎

*Resolves.* `Problems/guday-sahin-2026-conjecture-1` (refuted) by `D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"guday-sahin-2026-conjecture-1","declaration_gid":"D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Emre Güday, Murat Sahin (2026). *Linear Recurrence Relations Satisfied by the General Conditional Sequences*. DOI: [10.5281/zenodo.18154045](https://doi.org/10.5281/zenodo.18154045). URL: <https://math.colgate.edu/~integers/aa5/aa5.pdf>.

*Commentary.*

Fix r = 4 and m = 5. Take initial values (2, 1, 2, 2, 2) and every positive-lag entry equal to 2 except a(1,3) = 3, a(1,4) = 5 and a(3,1) = 7. The last entry of each row is 2. Define the sequence by equation (1) over the integers. Strong induction gives odd values exactly at indices congruent to 1 modulo 4.

Among the admitted lag vectors of degrees 4, 8, 12, 16 and 20, there are two odd products in degree 4 and zero in each higher degree. The two vectors are (0, 3, 0, 1) and (0, 4, 0, 0). Both signs reduce to 1 modulo 2, so all five coefficients are even for every sign assignment.

Cast the fixed rows and sequence to the reals. This preserves the original recurrence, and injectivity of the cast pulls any proposed signed equality back to the integers. At every n ≥ 20 congruent to 1 modulo 4, the equality would equate an odd term with an even sum for every assignment of signs. For any natural start s, the index 4(s + 5) + 1 is in this class and is at least s. The Lean proof uses this arbitrary-start contradiction with start mr.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.claim`
- Truth anchor: `D5/S1/Recurrence/Periodic/GudaySahinConjectureOne.result`
