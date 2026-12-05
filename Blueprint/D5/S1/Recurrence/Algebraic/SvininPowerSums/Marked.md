# Marked weak tuples and ordered power coefficients

## Abstract

A rank-preserving shift counts marked weak tuples and expands the ordered tuple generator.

**Definition 1.1 (Weak tuple carrier).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.WeakTuples`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.WeakTuples` (`✓ std3`).

*Citation.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For naturals m and j, these are the monotone functions from Fin j to the integer interval of natural values from 1 through m. This gives the paper’s carrier B_{j,jn} at m = jn.

**Definition 1.2 (Final shifted position).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.lastPoint`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.lastPoint` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n and j, the upper bound of the shifted interval is j(n + 1) − 1, with natural subtraction.

**Definition 1.3 (Signed power-sum argument).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedExponent`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedExponent` (`✓ std3`).

*Citation.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n and j, a weak tuple λ of length j in [1,jn], and a zero-based position i in Fin j, this is the integer λᵢ − in.

**Definition 1.4 (Marked tuple polynomial).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedLaurent`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedLaurent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n and j, sum the Laurent monomial with exponent markedExponent(λ,i) over the weak tuples in [1,jn] and all their positions.

**Theorem 1.5 (Exact multiplicity at a marked point).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedLaurent_eq_sum`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedLaurent_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For every natural n and j, put L = lastPoint(n,j). The marked Laurent polynomial is the sum over 1 ≤ b ≤ L and 0 ≤ a < j of z raised to b − (n + 1)a, with coefficient choose(b − 1,a) times choose(L − b,j − 1 − a). The shift sends λᵢ to λᵢ + i, with zero-based i. Its inverse subtracts the sorted position. At mark b with rank a, the points below and above b can be chosen independently.

**Definition 1.6 (Ordered entries).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedEntryEquiv`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedEntryEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, this equivalence between Fin n and the interval [1,n] adds one on the way to the interval and subtracts one on the way back.

**Definition 1.7 (Single-entry polynomial).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedGenerator`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedGenerator` (`✓ std3`).

*Citation.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, the polynomial over the naturals is the sum of X^(d+1) for d in Fin n. This is the base polynomial in Equation (2.1).

**Definition 1.8 (Count at a prescribed total).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedCoefficient`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedCoefficient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, r and q, count the ordered r-tuples of digits from Fin n whose digit sum is q. Adding one to each digit gives ordered entries in [1,n] with total r + q.

**Theorem 1.9 (Coefficient as a count).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.coeff_orderedGenerator_pow`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.coeff_orderedGenerator_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For all natural n, r and q, the coefficient of degree r + q in the rth power of the single-entry polynomial equals orderedCoefficient(n,r,q). Expand the product by choosing one monomial per coordinate and retain the terms of degree r + q.

**Theorem 1.10 (Complete coefficient range).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedGenerator_pow_eq_sum_coefficients`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedGenerator_pow_eq_sum_coefficients` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n and r, the rth power of the single-entry polynomial equals the sum of orderedCoefficient(n,r,q) times X^(r+q), for 0 ≤ q ≤ r(n − 1). Group the expansion by digit sum. This bound includes every ordered tuple.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.WeakTuples`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.coeff_orderedGenerator_pow`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.lastPoint`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedExponent`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedLaurent`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.markedLaurent_eq_sum`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedCoefficient`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedEntryEquiv`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedGenerator`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked.orderedGenerator_pow_eq_sum_coefficients`
