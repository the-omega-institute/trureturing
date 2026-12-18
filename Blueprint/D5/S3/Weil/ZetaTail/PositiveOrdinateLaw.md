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

The frozen riemannHypothesis from D5.S3.Zeros.GRH gives Re(ρ) = 1/2 for each counted strip zero. This identifies the critical-line coordinates in the positive-spectrum Li kernel.

**Theorem 1.3 (Two-term asymptotic at a strict cutoff).**

Lean statement: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_logMomentTail_twoTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_logMomentTail_twoTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard P. Brent, David J. Platt and Timothy S. Trudgian (2021). *Accurate estimation of sums over zeros of the Riemann zeta-function*. DOI: [10.1090/mcom/3652](https://doi.org/10.1090/mcom/3652). URL: <https://arxiv.org/abs/2009.13791v1>.

*Commentary.*

Fix a real exponent s > 2 and let Wₛ(G) be the integral of t/(log t)^s against the corrected reference measure on the strict tail (G,∞). There exist G₀ > 1 and C ≥ 0 such that for every G ≥ G₀, the absolute difference between Wₛ(G) and [(log G)^(2−s)/(s−2) − log(2π)(log G)^(1−s)/(s−1)]/(πM) is at most C(log G)^(2−s)/G.

Apply partial summation to the multiplicity-counting measure on (G,V]. The cumulative zero-count residual controls both the endpoint term and its integral against the derivative of the logarithmic weight. The smooth density integrates to the two displayed terms. The correction from t² to t²+1/4 is bounded by 1/(4G²) times the uncorrected tail integral.

The two-term estimate and its error bound are unconditional. Probability normalization uses the frozen critical-line theorem as above. Theorem 1 and Lemma 3 of the cited source use half weights at endpoint zero ordinates. Here the right-closed count gives the boundary term for a strict lower cutoff.

**Theorem 1.4 (Strict tail probability of the corrected reference measure).**

Lean statement: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_strictMass_twoTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_strictMass_twoTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard P. Brent, David J. Platt and Timothy S. Trudgian (2021). *Accurate estimation of sums over zeros of the Riemann zeta-function*. DOI: [10.1090/mcom/3652](https://doi.org/10.1090/mcom/3652). URL: <https://arxiv.org/abs/2009.13791v1>.

*Commentary.*

Write M for firstLiMass. There exist G₀ > 1 and C ≥ 0 such that for every G ≥ G₀, the absolute difference between the reference measure of (G,∞) and [log(G/(2π))+1]/(πMG) is at most C(log G)²/G².

Integrate the identity 1/u² = ∫ from u to infinity of 2/t³ dt over u > G. Tonelli gives the count on (G,t] inside the integral. The cumulative count residual enters through its difference at t and G. The two residual terms have integrable logarithmic-square bounds. The smooth count integrates explicitly to the stated main term. Replacing u² by u²+1/4 introduces a relative error at most 1/(4G²). The interval (G,t] excludes any atom at the cutoff G.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw`
- Truth anchor: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_logMomentTail`
- Truth anchor: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_logMomentTail_twoTerms`
- Truth anchor: `D5/S3/Weil/ZetaTail/PositiveOrdinateLaw.referenceLaw_strictMass_twoTerms`
- Dependency: [D5/S3/Weil/ZeroData/ActualReciprocalSquareBounds](../ZeroData/ActualReciprocalSquareBounds.md)
- Dependency: [D5/S3/Weil/ZeroData/CenteredLi/Decomposition](../ZeroData/CenteredLi/Decomposition.md)
- Dependency: [D5/S3/Weil/ZeroData/CumulativeRvmError](../ZeroData/CumulativeRvmError.md)
- Dependency: [D5/S3/Weil/ZetaAnalytic/RiemannPoissonDensity](../ZetaAnalytic/RiemannPoissonDensity.md)
- Dependency: [D5/S3/Weil/ZetaTail/DyadicLogMoment](DyadicLogMoment.md)
