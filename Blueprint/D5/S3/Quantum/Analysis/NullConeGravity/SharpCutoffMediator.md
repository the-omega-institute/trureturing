# The omitted cosine pair at a sharp cutoff

## Abstract

A single omitted Laurent cosine mode contributes to the sharp cutoff pairing.

**Theorem 1.1 (The omitted mediator overlap for two ordered tests).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/SharpCutoffMediator.sharp_cutoff_mediator`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/SharpCutoffMediator.sharp_cutoff_mediator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Represent a cosine as one half the sum of the positive and negative Laurent monomials. Use their constant coefficient to form the triple-cosine overlap, with the Euler derivatives on the two varying modes and an overall minus sign for the spatial derivative overlap.

Let i and j be positive natural test frequencies with i less than j and j at most the cutoff R. Use R for the retained position frequency and R plus i minus j for the retained momentum frequency.

Sum the position–momentum overlap minus its reverse over discarded positive frequencies above R and at most twice R. Add the mass coefficient to the product of the gradient coefficient, R, and the sum of R and i. Multiply this sum by the kinetic coefficient and divide by sixteen.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/SharpCutoffMediator.sharp_cutoff_mediator`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/WeightedFrozenJacobi](WeightedFrozenJacobi.md)
