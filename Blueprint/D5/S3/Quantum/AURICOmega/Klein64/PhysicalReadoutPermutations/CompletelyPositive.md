# One-copy completely positive branches for exact cell permutations

## Abstract

One-copy completely positive branches for exact cell permutations

**Theorem 1.1 (Scaled monomial conjugation for a successful physical readout permutation).**

Lean statement: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/CompletelyPositive.completely_positive_monomial`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/CompletelyPositive.completely_positive_monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a completely positive map on matrices in a finite nonempty basis and one ordered-cell permutation. The output has trace at most one on each density and preserves the squared-modulus readout under this permutation exactly when the map has the following form. The diagonal slots determine one basis permutation, and every off-diagonal cell goes to one direction of the corresponding unordered edge.

There is a single probability p in (0,1] and one unit complex phase for each input label. The map acts on every matrix as p times conjugation by the monomial unitary sending each basis vector to its image label with the corresponding phase. The output trace on each density is p, so a trace-preserving branch has p equal to one.

An exact readout has a nonzero cell, so the positive output has strictly positive trace. A Kraus representation and the basis probes force each column to its output ray. Balanced-pair probes fix the Gram entry moduli, and complex Cauchy–Schwarz gives one unit phase per ray. Conversely, monomial conjugation preserves purity and permutes entry moduli. Positive rescaling preserves the normalized readout.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations/CompletelyPositive.completely_positive_monomial`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations](../PhysicalReadoutPermutations.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteKrausRepresentation](../../../Foundation/FiniteKrausRepresentation.md)
- Dependency: [D5/S3/Quantum/Matrix/MonomialDiagonalPreserving](../../../Matrix/MonomialDiagonalPreserving.md)
