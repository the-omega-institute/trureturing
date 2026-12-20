# The necessary site budget at the critical ordinate-tail exponent

## Abstract

The critical absolute distortion has an inverse-square lower bound for every fixed budget multiple.

**Theorem 1.1 (Lower bound under a fixed multiple of the critical budget).**

Lean statement: `D5/S3/Weil/ZetaTail/TailCriticalSitesLower.referenceLaw_tail_critical_sites_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/TailCriticalSitesLower.referenceLaw_tail_critical_sites_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix positive κ and K and the readout F(x) = x/(log x)^3. For all sufficiently large L, take H = exp(κL). Every measurable assignment Q to a finite set of at most K L²(log L)² real sites strictly above H has integral of |F(x) − F(Q(x))| over (H,∞) at least C/L² against PositiveOrdinateLaw.referenceLaw. The constant C is positive and may depend on κ and K.

For the logarithmic band (b,2b], its core (5b/4,7b/4] has readout-weighted mass at least a constant times 1/b. Use the cumulative zero count to bound the weighted mass of short relative windows. This retains an exponentially small residual from the discrete ordinate count. A site outside the band stays separated from the core. Remove the windows around the m sites inside the band and use the absolute readout difference on the remaining core. The band contributes at least a constant times 1/(b+m+1).

The dyadic bands are disjoint and share the same site budget. Cauchy–Schwarz sums their contributions. There are order log L bands with sum of starting heights of order L². The site budget absorbs the exponential count residual. This proves necessity of the logarithmic factor for vanishing normalized absolute distortion. The result applies to original ordinate sites as a special case.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/TailCriticalSitesLower.referenceLaw_tail_critical_sites_lower`
- Dependency: [D5/S3/Weil/ZetaTail/TailAdaptiveSites](TailAdaptiveSites.md)
