# Macroscopic cuts in a sampled graphon host

## Abstract

Dyadic step approximation and simultaneous empirical cell-count control transfer the fractional cut gap to all balanced vertex sets.

Let Hₙ be the graphon host obtained from n independent uniform types and independent threshold marks on distinct unordered pairs. Mₙ(γ,ρ) is the event that a cut with both sides of size at least γn has fewer than ρn² host crossing edges. The graphon is measurable for the Borel product structure and connected through the positive crossing-integral condition.

**Theorem 1.1 (Macroscopic cuts in a sampled graphon host).**

$$\begin{aligned}W : I^2\to I, Symmetric(W), Measurable(W), Connected(W), \gamma > 0\\\implies \exists \rho > 0, \lim_{n\to\infty} P_W(M_n(\gamma,\rho))=0.\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Graphon/SampledHostCuts.graphonHost_badCut_tendsto_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dyadic step approximation and simultaneous empirical cell-count control transfer the fractional cut gap to all balanced vertex sets. Conditional edge concentration then transfers the weighted cut bound to the actual host.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Graphon/SampledHostCuts.graphonHost_badCut_tendsto_zero`
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/KernelCutGap](KernelCutGap.md)
- Dependency: [D5/S3/Combinatorics/Graph/Graphon/MacroscopicCuts](MacroscopicCuts.md)
