# Four complete graph products

## Abstract

The finite four-factor certificate obligations imply both graph classifications.

The normalized direct spectrum is invariant under permutation of shifted orders. A factor of order two makes the direct spectrum real with zero integral over one period and value one at time zero. It therefore has a zero at a positive time. The Cartesian amplitude factors into the single- and triple-product amplitudes. For all shifted orders at least two, the finite certificate hypotheses rule out direct zeros, and continuity and periodicity produce a positive return floor.

T is TripleFloorEvidence and C is FourCertificateEvidence. P(a,b,c,d) means all four shifted orders are at least one, and H(a,b,c,d) means all four are at least two. B and D are the Cartesian and direct products of the complete graphs with the indicated shifted orders, V is their common vertex set, and S is sedentariness at a vertex.

**Theorem 1.1 (Four-factor classification).**

$$\forall a,b,c,d \in \mathbb{N}, (T \land C \land \operatorname{P}\left(a, b, c, d\right)) \Rightarrow ((\forall u \in \operatorname{V}\left(a, b, c, d\right), \operatorname{S}\left(\operatorname{B}\left(a, b, c, d\right), u\right)) \Leftrightarrow \operatorname{H}\left(a, b, c, d\right)) \land ((\forall u \in \operatorname{V}\left(a, b, c, d\right), \operatorname{S}\left(\operatorname{D}\left(a, b, c, d\right), u\right)) \Leftrightarrow \operatorname{H}\left(a, b, c, d\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification.four_family_sedentariness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the hypotheses and conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification.four_family_sedentariness`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial](FourFactorPolynomial.md)
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/MixedPairFloor](MixedPairFloor.md)
