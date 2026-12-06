# Fixed-axis Hopf descent fails for the rational spherical holonomy

## Abstract

A rational shortest-edge holonomy separates two representatives of one fixed-axis Hopf ray.

**Definition 1.1 (The fixed-axis descent claim).**

Lean statement: D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.claim

*Source.* Repository-derived.

*Commentary.*

The fixed-axis Hopf readout of the two representatives 1 and i should agree after the rational shortest-edge holonomy recorded in chapter 39. The holonomy rotates the i,j coordinates by cosine 15/17 and sine 8/17.

**Theorem 1.2 (The exact counterexample).**

Lean statement: D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.result

*Proof.* Machine-checked in Lean as D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.result (✓ std3). ∎

*Source.* Repository-derived.

*Commentary.*

The two input representatives have the same fixed-axis Hopf ray, while their transported outputs have different i coordinates. Exact rational arithmetic therefore refutes fixed-axis descent for this holonomy. The result is a concrete boundary for composing the spherical transport with the single-qubit ray kernel.

## References

- Truth anchor: D5/S3/Quantum/AURICOmega/HopfHolonomyDescentRefutation.result
