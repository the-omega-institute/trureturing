# The Landau Identity and Even Trace Moments

## Abstract

Four finite complex matrix involutions satisfy the Landau square identity and an even trace expansion in terms of the local commutators.

Let Alice and Bob each have two complex matrices on their own finite index type with decidable equality. Write S for the CHSH combination with signs plus, plus, plus, minus. Write C for minus the Kronecker product of the two local commutators. Each of the four local matrices squares to its identity.

**Theorem 1.1 (The CHSH square for arbitrary matrix involutions).**

$$S^{2}=4I+C$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/LandauIdentity/Involutions.landau_identity_of_sq_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Expand the four-term square using the mixed-product rule for Kronecker products. Apply the four square-one equations. The diagonal contribution is four times the identity, and the surviving cross terms form C.

**Theorem 1.2 (Even CHSH trace moments factor through the local commutators).**

$$\operatorname{Tr}(S^{2r})=\sum_{j\in E_{r}}\operatorname{choose}(r,j)\,4^{r-j}\,\operatorname{Tr}(K^{j})\,\operatorname{Tr}(L^{j})$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/LandauIdentity/Involutions.trace_even_pow_of_sq_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Z. Yin; A. W. Harrow; M. Horodecki; M. Marciniak; A. Rutkowski (2017). *Random and free observables saturate the Tsirelson bound for CHSH inequality*. DOI: [10.1103/PhysRevA.95.032101](https://doi.org/10.1103/PhysRevA.95.032101). URL: <https://arxiv.org/abs/1512.00223v3>.

*Commentary.*

The four square-one hypotheses remain in force. The order r is a natural number, E_r consists of the even indices from zero through r, and K and L are Alice's and Bob's local commutators. All traces are ordinary matrix traces. Apply the commuting binomial expansion to the square. Conjugation by Alice's first matrix reverses the sign of K, so its odd powers have zero trace. The trace of each surviving tensor power splits as the product of the local traces.

## References

- Truth anchor: `D5/S3/QuantumBounds/LandauIdentity/Involutions.landau_identity_of_sq_eq_one`
- Truth anchor: `D5/S3/QuantumBounds/LandauIdentity/Involutions.trace_even_pow_of_sq_eq_one`
