# Noncommuting Bloch marginals near the physical Hadamard kernel frame

## Abstract

Noncommuting Bloch marginals near the physical Hadamard kernel frame

**Theorem 1.1 (The two signed Heron constraints give the sharp coordinate bound).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For three zero-sum physical site dots, the signed Heron inequalities force (x squared plus three) squared at most twelve. The upper bound of eleven sixteenths leaves room for error in the scalar frame readouts.

**Theorem 1.2 (The two shared columns retain the signed shear correction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.modeGram_twoModeCap`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NearHadamardBell.modeGram_twoModeCap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two explicit real symmetric two-by-two matrices carry the actual signed shears. Assume positive diagonals and nonnegative determinants, and assume that the trace of the product plus twice the square root of its determinant is at most four. The resulting scalar cap uses the same signed shears.

**Theorem 1.3 (At least one sheared two-mode Bell cap must fail).**

Lean statement: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.near_hadamard_readout_obstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/NearHadamardBell.near_hadamard_readout_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The comparison parameter is at most one eight-hundredth. Nine visible-weight readings supply paired Heron, the errors bounded by eight and sixteen times the comparison parameter, and a proxy equal to either sign of one minus half the weight. The three fourth-mode weights r, s and t sum to three. The pairings are (x,s,t), (y,t,r) and (z,r,s). For each shear the absolute half-sum and half-difference with its companion are bounded by eight times the comparison parameter. Each pair also supplies nonnegative block determinants and the cap on the two-mode product. The observations bound the normalized shears by one twenty-fourth and force one pair to violate its cap. The theorem takes the scalar comparison readouts as input.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.modeGram_twoModeCap`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.near_hadamard_readout_obstruction`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/NearHadamardBell.sharp_Heron`
- Dependency: [D5/S3/Quantum/FourierCircuit/DoubleTranspositionBellReduction](DoubleTranspositionBellReduction.md)
- Dependency: [D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity](PairedHeronKernelParity.md)
