# A dyadic obstruction to finite Pell threshold equality

## Abstract

Two modulo-eight residue roots exclude the exact threshold for every nonempty Pell gate word.

**Definition 1.1 (Claim of a Pell threshold hit in the specified residue classes).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.has_hit_at_mod8_root`

*Formalization.* `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.has_hit_at_mod8_root` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The claim asks for a nonempty finite word on the fixed 64 native addresses at a shared retention c in [0, 1] whose squared Bell score equals 196/25. It requires a primitive integer polynomial with irreducible rational image, a real root at (1 − c)/2, and a root at 2 or 6 modulo 8.

**Theorem 1.2 (The nonempty finite threshold hit is excluded).**

Lean statement: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.no_hit_at_mod8_root`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.no_hit_at_mod8_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reachable terminal reader either has magnitude at most two or is a signed matching Bell reader with a side row. At a threshold hit the first bound gives a contradiction. The matching case fixes the vanishing sign using the real block inequalities.

Cancel the positive scale over the reals and use primitive divisibility to pass the root to the integer comparison polynomial. The closed residue computation gives value four modulo eight at both allowed roots for every final side row. The contradiction applies at every positive finite length.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.has_hit_at_mod8_root`
- Truth anchor: `D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicThreshold.no_hit_at_mod8_root`
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryDyadicBlockTransport](PellLaboratoryDyadicBlockTransport.md)
- Dependency: [D5/S3/Quantum/AURICOmega/SheetBeat/PellLaboratoryThresholdPolynomial](PellLaboratoryThresholdPolynomial.md)
