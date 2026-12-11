# Four complete graph products

## Abstract

Four complete factors give sedentary Cartesian and direct products exactly when every order is at least three.

The normalized direct spectrum is invariant under permutation of shifted orders. A factor of order two makes the direct spectrum real with zero integral over one period and value one at time zero. It therefore has a zero at a positive time. The Cartesian amplitude factors into the single- and triple-product amplitudes, with a zero at π/2 if a factor has order two. When all four orders are at least three, the strict triple floors reduce the direct nonvanishing proof to a bounded domain. Common prime divisors and exact modular reciprocal certificates rule out zeros there. Continuity and periodicity then give a positive return floor.

The shifted orders a, b, c and d are the actual graph orders minus one. P(a,b,c,d) means all four shifted orders are at least one, and H(a,b,c,d) means all four are at least two. B and D are the Cartesian and direct products of the complete graphs with the indicated shifted orders, V is their common vertex set, and S is sedentariness at a vertex.

**Theorem 1.1 (Four-factor classification).**

$$\forall a,b,c,d \in \mathbb{N}, \operatorname{P}\left(a, b, c, d\right) \Rightarrow ((\forall u \in \operatorname{V}\left(a, b, c, d\right), \operatorname{S}\left(\operatorname{B}\left(a, b, c, d\right), u\right)) \Leftrightarrow \operatorname{H}\left(a, b, c, d\right)) \land ((\forall u \in \operatorname{V}\left(a, b, c, d\right), \operatorname{S}\left(\operatorname{D}\left(a, b, c, d\right), u\right)) \Leftrightarrow \operatorname{H}\left(a, b, c, d\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification.four_family_sedentariness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

This gives the equivalence asked in Section 9 of Sedentariness in Cayley graphs for exactly four complete factors of order at least two.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification.four_family_sedentariness`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificate](FourCertificate.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor](MixedPairFloor.md)
