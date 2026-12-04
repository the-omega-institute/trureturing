# Disjoint-block bound on the excited compression

## Abstract

Disjoint-block bound on the excited compression

**Theorem 1.1 (Disjoint-block bound on the excited compression).**

Lean statement: `D5/S3/Quantum/SpinChains/FerydouniNachtergaele/DensityBounds.excitedTripletMax_block_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/SpinChains/FerydouniNachtergaele/DensityBounds.excitedTripletMax_block_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fixed blocks give an upper estimate for the maximal excited triplet expectation. Each block costs its ground maximum plus a tolerance and a penalty proportional to its singlet expectation. Summing the singlet penalties costs a bounded amount at fixed block size because the trial state has singlet energy equal to the finite-chain gap.

## References

- Truth anchor: `D5/S3/Quantum/SpinChains/FerydouniNachtergaele/DensityBounds.excitedTripletMax_block_upper`
- Dependency: [D5/S3/Quantum/SpinChains/FerydouniNachtergaele/SlopeExpansions](SlopeExpansions.md)
