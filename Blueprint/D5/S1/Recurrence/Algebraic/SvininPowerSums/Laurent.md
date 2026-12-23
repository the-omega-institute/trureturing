# The signed Laurent identity

## Abstract

The marked-subset Laurent sum has the same antisymmetric part as the weighted ordered powers.

**Definition 1.1 (Laurent ring).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.Laurent`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.Laurent` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

The coefficient ring is the integers, and exponents of the Laurent variable z are integers.

**Definition 1.2 (Single-entry Laurent polynomial).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.Q`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.Q` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, Q(n) is the sum of z powers with exponents 1 through n.

**Definition 1.3 (Reflected entry polynomial).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.R`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.R` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, R(n) is Q(n) with inversion z ↦ z⁻¹.

**Definition 1.4 (Binomially weighted powers).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.H`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.H` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural N and m and an integer Laurent polynomial w, H(N,m,w) sums choose(N,q) times w^(m+1−q) over 0 ≤ q ≤ m.

**Definition 1.5 (Signed monomials from marked subsets).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.marked`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.marked` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, L and m, sum over 0 ≤ b < L and natural a,c with a + c = m. Each term is choose(b,a) times choose(L − 1 − b,c) times the Laurent monomial of exponent b + 1 − (n + 1)a.

**Theorem 1.6 (Antidiagonal as a single range).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.marked_eq_sum_range`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.marked_eq_sum_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For every natural n, L and m, the same marked sum runs over 0 ≤ b < L and 0 ≤ a ≤ m, with c set to m − a in the summand.

**Theorem 1.7 (Antisymmetric marked-subset expansion).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.signed_marked`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.signed_marked` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For all natural n and m set L = (m + 1)n + m. The Laurent polynomial marked(n,L,m) minus its inversion equals H(L + 1,m,Q(n)) minus H(L + 1,m,R(n)). The auxiliary coefficient tracks exactly m selected points besides the mark. A finite geometric telescoping identity removes the auxiliary variable and Pascal’s identity gives the top index L + 1. Reflecting the marked point while interchanging the two selection counts sends exponent t to n + 1 − t.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.H`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.Laurent`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.Q`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.R`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.marked`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.marked_eq_sum_range`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent.signed_marked`
