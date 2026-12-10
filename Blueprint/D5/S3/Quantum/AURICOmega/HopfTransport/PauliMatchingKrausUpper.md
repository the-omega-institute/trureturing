# Upper bound on the singlet matching gap

## Abstract

An upper bound on the singlet matching gap for finite Kraus families.

**Theorem 1.1 (The bound for a finite trace-preserving Kraus family).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingKrausUpper.kraus_matching_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingKrausUpper.kraus_matching_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a finite trace-preserving two-qubit Kraus family and a Bell label t. If p and r are the marginals of its trace-squared Pauli weight table, the Born probability for a singlet input to exit at t, minus the sum over i of min(p(i), r(i XOR t)), is at most 3(1 + √129)/64.

Select the smaller marginal at each label and split the resulting cut penalty by Bell displacement. Singleton cuts and their complements reduce to the sharp scalar ellipse bound. Two-element cuts give an upper bound of 9/16. Empty or full cuts give a nonpositive difference.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingKrausUpper.kraus_matching_upper`
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors](PauliBellKrausSectors.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HopfTransport/PauliMatchingScalarBound](PauliMatchingScalarBound.md)
