# Finite-site bounds on the strict ordinate tail

## Abstract

A finite set of readout marks saves at most a logarithmically smaller term per mark on the strict tail.

**Theorem 1.1 (Uniform lower bound for finite readout grids).**

Lean statement: `D5/S3/Weil/ZetaTail/TailFiniteSites.referenceLaw_tail_finite_sites_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/TailFiniteSites.referenceLaw_tail_finite_sites_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a real exponent s > 2 and use the readout F(u) = u/(log u)ˢ. There exists C > 0 such that, for every sufficiently large H and every nonempty finite set of real marks, the integral of the distance to its nearest mark on (H,∞) is at least the integral of F there minus C times the number of marks times (log H)^(1−s). Both integrals use the original reference measure.

The positive reduction in absolute error from a mark r is at most r when r > 0 and vanishes when F(u) ≤ r/2. For r > 0 put R = r/2 and B = max(H,R). The first condition for positive reduction forces u > R and then u > R(log B)ˢ. Use the strict mass bound above the larger of H and R(log B)ˢ. In both cases the mass times r is bounded by a constant multiple of (log H)^(1−s). A nonpositive mark has zero positive reduction.

At each ordinate the positive gains of all marks dominate the improvement from using the nearest mark. Integrate the finite sum and apply the uniform gain bound to each term. A finite first moment and finite tail mass justify the integrals.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/TailFiniteSites.referenceLaw_tail_finite_sites_lower`
- Dependency: [D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass](PositiveOrdinateStrictMass.md)
