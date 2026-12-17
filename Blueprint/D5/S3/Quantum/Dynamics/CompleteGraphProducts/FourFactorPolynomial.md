# The four-factor reciprocal polynomial

## Abstract

The shifted four-factor polynomial and its reduction inherit a reciprocal prime sieve.

For shifted orders 2 ≤ a ≤ b ≤ c ≤ d the integral numerator has leading degree (a+1)bcd. The recurrence yields the polynomial as an expanded triple numerator plus d times its reciprocal shifted by bc(d-a). The second summand has strictly lower degree. Modulo a prime dividing d, the second summand vanishes and the reciprocal is the reciprocal triple expanded by the same power substitution.

Let M denote MixedPairFloor, T denote TripleFloorEvidence, C denote FourCertificateEvidence, and H(a,b,c,d) denote 2 ≤ a ≤ b ≤ c ≤ d. F(a,b,c,d,t) is the normalized four-factor spectrum.

**Theorem 1.1 (Conditional sorted nonvanishing).**

$$\forall a,b,c,d \in \mathbb{N}, (M \land T \land C \land \operatorname{H}\left(a, b, c, d\right)) \Rightarrow \forall t \in \mathbb{R}, \operatorname{F}\left(a, b, c, d, t\right) \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial.four_nonzero_sorted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

The statement uses the hypotheses and conventions above.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorPolynomial.four_nonzero_sorted`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorReduction](FourFactorReduction.md)
