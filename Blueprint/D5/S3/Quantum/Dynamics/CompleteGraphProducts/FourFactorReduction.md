# Four-factor adjacency and finite reduction

## Abstract

Four complete graph factors admit a split recurrence and bounded reduction.

All orders are shifted by one, so a represents K_(a+1). The direct return amplitude splits along the last factor into the triple spectrum at time d times t and the triple spectrum at time minus t with weight d, divided by d+1. The reverse triangle inequality gives both the signed dominance floor and the recurrence floor. Under the mixed-pair floor hypothesis, a direct return zero for shifted orders 2 ≤ a ≤ b ≤ c ≤ d implies a ≤ 5, b ≤ 9 and c ≤ 30. The two exceptional pairs require a floor of 1/9. With the additional triple-floor evidence, the rational bound caps the fourth shifted order at d ≤ 1010. The table entries specify analytic inequalities for the triple spectrum.

For shifted orders a,b,c,d, let H(a,b,c,d) mean 2 ≤ a ≤ b ≤ c ≤ d, V denote the corresponding vertex set, A the direct return amplitude and R(a,b,c,d) the finite admissibility predicate. M is MixedPairFloor and T is TripleFloorEvidence. The predicate R includes the four cutoffs, the numeric dominance constraint and the rational selected floor constraint d L ≤ 1.

**Theorem 1.1 (Finite admissibility).**

$$\forall a,b,c,d \in \mathbb{N}, (M \land T \land \operatorname{H}\left(a, b, c, d\right)) \Rightarrow \forall u \in \operatorname{V}\left(a, b, c, d\right), \forall t \in \mathbb{R}, \operatorname{A}\left(a, b, c, d, u, t\right) = 0 \Rightarrow \operatorname{R}\left(a, b, c, d\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction.four_zero_admissible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the hypotheses and conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction.four_zero_admissible`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/Classification](Classification.md)
