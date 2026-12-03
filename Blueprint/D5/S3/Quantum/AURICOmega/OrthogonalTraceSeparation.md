# Closed transport separates the two and three leg chains

## Abstract

Exact half-angle inequalities for clock-matched orthogonal normal chains.

**Theorem 1.1 (The matched three-leg chain has the larger closed tangent trace).**

Lean statement: `D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation.matched_trace_gaps`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation.matched_trace_gaps` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let x, y and z be the positive half-angle tangents of three acute normal legs, with xy+xz+yz<1. The pair cosine sum is encoded by its nonnegative denominator-cleared value and the exact squared relation for equal angle sum and cosine product. Positive factorizations give both the cosine-sum gap with one spectator and the complete three-versus-two trace gap. In the regular inverse-Gauss carrier the positive normal-plane rotations fix the unused tangent directions, so the latter gap compares the closed tangent traces.

**Theorem 1.2 (The strict gap persists inside a longer orthogonal chain).**

Lean statement: `D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation.matched_trace_gap_in_chain`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation.matched_trace_gap_in_chain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The total overlap product divided by the original triple's product lies in [0,1]. At that ratio the denominator-cleared gap is an affine combination of the two previous strict gaps. The statement compares normal transport and leaves physical equal-length mounting to the geometry of the chosen carrier.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation.matched_trace_gap_in_chain`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation.matched_trace_gaps`
