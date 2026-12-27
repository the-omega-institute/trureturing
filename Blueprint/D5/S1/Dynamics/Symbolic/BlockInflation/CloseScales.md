# Close Pairs in a Multiplicative Set of Integers

## Abstract

A set of positive integers that contains 1, is closed under multiplication and has two multiplicatively independent members contains large pairs with a relatively small gap divisible by a prescribed integer.

The powers of 2 become sparse: each one is twice the one before, so the relative gap never gets small. The numbers of the form 2^m 3^n behave differently. Among them are 8 and 9, 243 and 256, 2048 and 2187, and the ratio of neighbours tends to 1. This difference between one generator and two independent ones is the reason why two independent scales restrict a rule so much more than one.

For the application the gap has to satisfy a congruence as well, and this can be arranged by an argument with pigeonholes.

**Definition 1.1 (Sets with close pairs).**

$$\begin{aligned}&\forall S \leq (\mathbb{N}, \cdot), \quad \operatorname{HasClosePairs}\left(S\right) \Leftrightarrow \forall K, B, h \in \mathbb{N}, \;0 < h \Rightarrow\\&\quad \exists b \in S, \;t \in \mathbb{N}, \;1 \leq t \land b+t \in S \land B \leq b \land h \mid t \land K \cdot t \leq b\end{aligned}$$

*Formalization.* `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales.HasClosePairs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Here S is a set of natural numbers that contains 1 and is closed under multiplication. The pair is b and b + t. The number K controls the relative size of the gap, B is a lower bound for the pair, and h is a prescribed divisor of the gap.

**Theorem 1.2 (Two independent members give close pairs).**

$$\begin{aligned}&\forall S \leq (\mathbb{N}, \cdot), \;\alpha , \beta \in S, \;2 \leq \alpha \land 2 \leq \beta \land \operatorname{MultIndep}\left(\alpha, \beta\right) \Rightarrow\\&\quad \forall h, K, B \in \mathbb{N}, \;0 < h \Rightarrow\\&\quad \quad \exists b \in S, \;t \in \mathbb{N}, \;1 \leq t \land b+t \in S \land B \leq b \land h \mid t \land K \cdot t \leq b\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales.exists_close_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Freddie Manners (2015). *A solution to the pyjama problem*. DOI: [10.1007/s00222-014-0571-7](https://doi.org/10.1007/s00222-014-0571-7). URL: <https://arxiv.org/abs/1305.1514v2>.

*Commentary.*

The quotient of the logarithms of alpha and beta is irrational. So there are products of integer powers of alpha and beta that are larger than 1 and as close to 1 as one likes. Write such a product as u / v with u and v in S. Multiply the h + 1 numbers u^i v^(h-i), for i from 0 to h, by a large member of S. They increase with i, and the quotient of any two of them is close to 1. Two of them have the same remainder modulo h, and these two are the pair.

Without the condition on h, and for the numbers 2^r 3^s, the statement also follows from the lemma cited here, which is related to a lemma of Furstenberg: small multiples of the set of these numbers come close to every point of the unit interval.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales.HasClosePairs`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales.exists_close_pair`
- Dependency: [D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets](ScaleSets.md)
