# Thinning a host with robust macroscopic cuts

## Abstract

Deleting a fixed number of vertices removes only a linear number of crossing pairs.

For each n let νₙ be any probability law on host pair statuses and read Hₙ from its stage-one cut. Fix real γ, positive ρ, and natural r. Mₙ is the event that some side with both sides of size at least γn has fewer than ρn² host crossing edges. Bₙ is the event that a side of the same size has at most r external neighbors after thinning the host independently at probability pₙ. Write Ber(pₙ) for the product law of the independent retention marks.

**Theorem 1.1 (Thinning a host with robust macroscopic cuts).**

$$\begin{aligned}\rho > 0, \forall n, 0 \le p_n \le 1, (p_n \ge \log(n)/(2n) eventually),\\\nu_n(M_n)\to0 \implies (\nu_n \times Ber(p_n))(B_n)\to0.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/MacroscopicCuts.sampledHost_macroCut_prob_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Deleting a fixed number of vertices removes only a linear number of crossing pairs. The host supplies quadratically many crossing edges before thinning. Priority thinning and a union bound over the cut and deletion choices then give vanishing failure probability.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/MacroscopicCuts.sampledHost_macroCut_prob_tendsto_zero`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/PairArrivals](PairArrivals.md)
