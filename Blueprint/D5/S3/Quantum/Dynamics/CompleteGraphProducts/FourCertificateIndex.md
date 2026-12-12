# Exact candidate index

## Abstract

Exact enumeration and typed coverage of the bounded four-factor domain.

For each sorted initial pair the row enumerates the third shifted order up to 30. Solving the dominance inequality in the fourth shifted order restricts its range before the gcd and rational floor filters. The resulting list is compared to the indices of the typed witnesses.

**Theorem 1.1 (Membership in the candidate index).**

$$I \Leftrightarrow A$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateIndex.mem_rowIndices_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Karen Meagher, Hermie Monterde, Tung T. Nguyen (2026). *Sedentariness in Cayley graphs*. DOI: [10.48550/arXiv.2611.00567](https://doi.org/10.48550/arXiv.2611.00567). URL: <https://arxiv.org/abs/2611.00567v1>.

*Commentary.*

I states that the final two indices are in the row for the initial pair. A states IsAdmissibleFour and that the gcd of all four shifted orders is one.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateIndex.mem_rowIndices_iff`
- Dependency: [D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourCertificateSupport](FourCertificateSupport.md)
