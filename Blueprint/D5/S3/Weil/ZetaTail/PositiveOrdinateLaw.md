# The logarithmic moment of the corrected positive zero spectrum

## Abstract

The corrected positive zero spectrum has a sharp logarithmic moment threshold.

**Definition 1.1 (The corrected reference measure).**

Lean statement: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw`

*Formalization.* `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the multiplicity-weighted zero counting measure to the positive real ray. Write M for firstLiMass, twice the actual first Li coefficient. Weight the restricted measure at t by 2/[M(t²+1/4)].

**Theorem 1.2 (Normalization and strict logarithmic moment tail).**

Lean statement: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_logMomentTail`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_logMomentTail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact RiemannHypothesis input proves that the reference measure is a probability. For the tail estimate, there is an unconditional cutoff G ≥ 2. For g ≥ G and s ≥ 0, let T be the extended nonnegative integral of t/(log t)^s against that measure on (g,∞). For s > 2 write I = (log g)^(2−s)/[(s−2)log 2]. Then T is at least (1/M)[I/(4π 2^(s+1))] and at most (2/M)[((log g)^(1−s)+I)/π]. If s ≤ 2 then T is infinite.

The proof identifies the right-closed interval mass of the counting measure with Ncount, including analytic multiplicities. The actual positive spectrum agrees with this measure after restriction and reweighting. The zeroth centered Li kernel sums to M/2 on the positive ordinates, so the weight normalizes the measure. The limiting counts at x and 2x give the two-sided dyadic estimates. On the strict tail the weighted readout kernel lies between 1/M and 2/M times the kernel of the dyadic logarithmic moment theorem.

The frozen riemannHypothesis from D5.S3.Zeros.GRH gives Re(ρ) = 1/2 for each counted strip zero. This identifies the critical-line coordinates in the positive-spectrum Li kernel. The recovery modulus also uses the survival observation and a transport argument.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw`
- Truth anchor: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_logMomentTail`
- Dependency: [D5/S3/Weil/ZeroData/ActualReciprocalSquareBounds](../ZeroData/ActualReciprocalSquareBounds.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Decomposition](../ZeroData/CenteredLi/Decomposition.md)
- Dependency: [D5/S3/Weil/ZetaAnalytic/RiemannPoissonDensity](../ZetaAnalytic/RiemannPoissonDensity.md)
- Dependency: [D5/S3/Weil/ZetaTail/DyadicLogMoment](DyadicLogMoment.md)
