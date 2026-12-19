# The site budget at the critical ordinate-tail exponent

## Abstract

At the critical exponent, equal allowances across logarithmic bands give inverse-height error.

**Theorem 1.1 (Upper bound for original sites at the critical exponent).**

Lean statement: `D5/S3/Weil/ZetaTail/TailCriticalSites.referenceLaw_tail_critical_sites_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/ZetaTail/TailCriticalSites.referenceLaw_tail_critical_sites_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use F(u) = u/(log u)^3. For every full-measure set S and all sufficiently large H for that set, let Y ≥ log H and take J = ceil(log_2(Y/log H)). A measurable map on the real line takes values in at most C Y(1+J)^2+1 sites in S above H. Its absolute distortion on the strict tail is at most C/Y under the original reference measure. The same C works for all S, H and Y in this range.

Give the band beginning at b_j a logarithmic width b_j/[Y(1+J)]. The rounded cell count is at most 2Y(1+J) per band. Each band contributes at most a constant times 1/[Y(1+J)] to the error. The strict outer tail contributes at most a constant times 1/Y through one allowed anchor. When J = 0, the anchor covers the strict tail.

## References

- Truth anchor: `D5/S3/Weil/ZetaTail/TailCriticalSites.referenceLaw_tail_critical_sites_upper`
- Dependency: [D5/S3/Weil/ZetaTail/TailAdaptiveSites](TailAdaptiveSites.md)
