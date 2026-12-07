# Svinin’s Conjecture 3.1

## Abstract

Svinin’s original coefficient-defined odd-power identity holds for all positive n and j and natural k.

**Definition 1.1 (Coefficient in Equation (2.1)).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceC`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceC` (`✓ std3`).

*Citation.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, r and q, take the coefficient of X^(r+q) in (X + ⋯ + Xⁿ)^r. The polynomial expansion uses the range 0 ≤ q ≤ r(n − 1).

**Definition 1.2 (Odd moment of the coefficients).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceLittleS`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceLittleS` (`✓ std3`).

*Citation.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, r and k, weight the source coefficients in that range by the integer powers (r + q)^(2k+1). This is the paper’s s_{k,r}(n).

**Definition 1.3 (Shifted weak tuple sum).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceTildeS`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceTildeS` (`✓ std3`).

*Citation.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, j and k, sum (λᵢ − in)^(2k+1) in the integers over weakly increasing j-tuples in [1,jn] and zero-based i in Fin j.

**Definition 1.4 (Binomial coefficient sum).**

Lean statement: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceS`

*Formalization.* `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceS` (`✓ std3`).

*Citation.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

For natural n, j and k, sum choose(j(n + 1),q) times sourceLittleS(n,j − q,k) in the integers for 0 ≤ q < j.

**Theorem 1.5 (Original odd-power identity for every tuple length).**

$$\forall n \in \mathbb{N},\; \forall j \in \mathbb{N},\; \forall k \in \mathbb{N},\; 1 \le n \implies 1 \le j \implies \operatorname{sourceTildeS}\left(n, j, k\right) = \operatorname{sourceS}\left(n, j, k\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.conjecture_3_1` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrei K. Svinin (2018). *Conjectures Involving a Generalization of the Sums of Powers of Integers*. DOI: [10.1080/10586458.2017.1306815](https://doi.org/10.1080/10586458.2017.1306815). URL: <https://arxiv.org/abs/1610.05387v2>.

*Commentary.*

The equality is Conjecture 3.1, Equation (3.2), in arXiv:1610.05387v2. The signed Laurent identity compares the polynomials for weak tuples and ordered powers. The additive moment sends each monomial of exponent t to t^(2k+1) and negates under inversion. Both antisymmetric expressions therefore evaluate to twice the corresponding source sum. Cancelling two in the integers gives the claimed equality, including k = 0. The source establishes lengths one and two. Historical priority for the full identity in the single-author 2019 follow-up remains unresolved.

## References

- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.conjecture_3_1`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceC`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceLittleS`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceS`
- Truth anchor: `D5/S1/Recurrence/Algebraic/SvininPowerSums/Original.sourceTildeS`
- Dependency: [D5/S1/Recurrence/Algebraic/SvininPowerSums/Laurent](Laurent.md)
- Dependency: [D5/S1/Recurrence/Algebraic/SvininPowerSums/Marked](Marked.md)
