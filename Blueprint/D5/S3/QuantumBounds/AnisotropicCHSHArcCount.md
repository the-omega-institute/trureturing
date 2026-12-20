# Planar CHSH arc counts

## Abstract

The distribution of the number of nonempty strict Bob violation arcs for uniform Alice orientation.

**Theorem 1.1 (Arc count probabilities over a projective period).**

$$\begin{aligned}0 \le b \le a \le 1\\U = m+d(A\operatorname{cos}\left(x\right)+B\operatorname{sin}\left(x\right)), \quad V = m+d(A\operatorname{cos}\left(x\right)-B\operatorname{sin}\left(x\right))\\E = C \cup D, \quad \operatorname{Disjoint}\left(C, D\right)\\C \neq \emptyset \iff 1 < U, \quad D \neq \emptyset \iff 1 < V\\\operatorname{N}\left(\gamma\right) = \operatorname{indicator}\left(1 < U\right)+\operatorname{indicator}\left(1 < V\right)\\R > 0 \quad (P_{0},P_{1},P_{2}) = (1-\frac{2h}{\pi}+j,\frac{2h}{\pi}-2j,j)\\R = 0, \quad m > 1 \quad (P_{0},P_{1},P_{2}) = (0,0,1)\\R = 0, \quad m \le 1 \quad (P_{0},P_{1},P_{2}) = (1,0,0)\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/AnisotropicCHSHArcCount.arc_count_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Yeong-Cherng Liang; Nicholas Harrigan; Stephen D. Bartlett; Terry Rudolph (2010). *Nonclassical correlations from randomly chosen local measurements*. DOI: [10.1103/PhysRevLett.104.050401](https://doi.org/10.1103/PhysRevLett.104.050401). URL: <https://arxiv.org/abs/0909.0990v3>.

*Acknowledgement.* Michael J. W. Hall; Shuming Cheng (2022). *Generalising the Horodecki criterion to nonprojective qubit observables*. DOI: [10.1088/1751-8121/ac44ee](https://doi.org/10.1088/1751-8121/ac44ee). URL: <https://arxiv.org/abs/2109.09890v3>.

*Commentary.*

Take real openings α and β and a diagonal tensor diag(a,b) with 0 ≤ b ≤ a ≤ 1. Alice's transformed directions p and q use angles γ and γ + α, and Bob's directions use θ and θ + β. For each real γ, the rotation law gives the strict Bob violation set E as the disjoint union of the ordered arcs C and D. The two squared half-amplitudes U and V come from the ordered pairs (p,q) and (q,p). The count N is the sum of the indicators of the two nonempty arcs. Threshold equality contributes zero to its corresponding indicator.

The bound a ≤ 1 makes both transformed directions have squared length at most one under 0 ≤ b ≤ a, as required by the Bob rotation law and its disjointness clause. In a symbolic example, take a = b = 2 and α = β = 0. Then p = q and both ordered squared half-amplitudes equal 4, so the two arcs coincide and are nonempty.

Set x = 2γ + α, A = cos α, B = sin α cos β, m = (a² + b²)/2 + ab |sin α sin β|, d = (a² − b²)/2, and R = d √(A² + B²). The two harmonics have center separation 2δ in the doubled coordinate, where δ = arccos((A² − B²)/(A² + B²))/2 when R > 0. Let h = arccos((1 − m)/R), with arccos taking value zero above one and π below minus one. Each strict threshold has marginal mass h/π. Their intersection wraps around the circle in up to two pieces whose combined normalized mass is j = ((h − δ)₊ + (h − (π − δ))₊)/π, with z₊ = max(z,0). Open and closed arcs at these widths agree for purposes of measure. The count maintains the strict threshold at every orientation.

The sign condition 0 ≤ b, together with b ≤ a, permits ab to serve as the magnitude factor |ab| in the determinant term of m. In a symbolic example with a = 1, b = −1 and α = β = π/2, that contribution is 1, while using ab gives −1. The ordering b ≤ a gives d ≥ 0 in the nonnegative range, so the chosen radius R = d √(A² + B²) is nonnegative. Reversing the order when A² + B² > 0 would make this expression negative.

The frequencies P₀, P₁ and P₂ divide the Lebesgue masses on (t,t + π] by π. Every real t yields the same tuple. For R = 0 the tuple is (0,0,1) if m > 1 and (1,0,0) if m ≤ 1.

The Bob arc decomposition uses the sign-pattern exclusivity of Liang et al., Eq. (6) and Supplementary Materials §I.2, Eq. (23), of arXiv:0909.0990v3. Hall and Cheng, Theorem 1 in §3.2 and Appendix A of arXiv:2109.09890v3, give the attained optimized fixed-opening peak for unbiased observables. Here the statistic is the count of Bob arcs across Alice orientations.

## References

- Truth anchor: `D5/S3/QuantumBounds/AnisotropicCHSHArcCount.arc_count_law`
- Dependency: [D5/S3/QuantumBounds/AnisotropicCHSHRotation](AnisotropicCHSHRotation.md)
