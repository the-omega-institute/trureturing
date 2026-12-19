# Strict probability tails of positive zeta ordinates

## Abstract

Strict positive-ordinate probability tails have a two-term expansion.

**Theorem 1.1 (Strict tail probability of the corrected reference measure).**

Lean statement: `D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass.referenceLaw_strictMass_twoTerms`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass.referenceLaw_strictMass_twoTerms` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Richard P. Brent, David J. Platt and Timothy S. Trudgian (2021). *Accurate estimation of sums over zeros of the Riemann zeta-function*. DOI: [10.1090/mcom/3652](https://doi.org/10.1090/mcom/3652). URL: <https://arxiv.org/abs/2009.13791v1>.

*Commentary.*

Write M for firstLiMass. There exist G₀ > 1 and C ≥ 0 such that for every G ≥ G₀, the absolute difference between the reference measure of (G,∞) and [log(G/(2π))+1]/(πMG) is at most C(log G)²/G².

Integrate the identity 1/u² = ∫ from u to infinity of 2/t³ dt over u > G. Tonelli gives the count on (G,t] inside the integral. The cumulative count residual enters through its difference at t and G. The two residual terms have integrable logarithmic-square bounds. The smooth count integrates explicitly to the stated main term. Replacing u² by u²+1/4 introduces a relative error at most 1/(4G²). The interval (G,t] excludes any atom at the cutoff G.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass.referenceLaw_strictMass_twoTerms`
- Dependency: [D5/S3/Weil/ZetaTail/PositiveOrdinateLaw](PositiveOrdinateLaw.md)
