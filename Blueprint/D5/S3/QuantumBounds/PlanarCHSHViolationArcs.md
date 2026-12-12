# Planar CHSH violation arcs

## Abstract

The largest planar cosine CHSH score has an attained peak and an exact strict violation window.

Alice chooses angles 0 and α. Bob chooses angles θ and θ + β. The scalar correlator for settings a and b is v cos(a − b), with both openings in [0, π] and visibility v (denoted η in Lean) in [0, 1]. Each single-minus score sums the four correlations after negating one entry. The score M is the largest magnitude of these four sums. The fixed operator construction in CHSHWitness gives the orthogonal Tsirelson benchmark.

**Theorem 1.1 (Exact pointwise envelope).**

$$\operatorname{M}\left(\theta\right)=2v(\operatorname{cos}\left(\kappa\right)\lvert\operatorname{cos}\left(x\right)\rvert+\operatorname{sin}\left(\sigma\right)\lvert\operatorname{sin}\left(x\right)\rvert)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_eq_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joel J. Wallman; Yeong-Cherng Liang; Stephen D. Bartlett (2011). *Generating nonclassical correlations without fully aligning measurements*. DOI: [10.1103/PhysRevA.83.022110](https://doi.org/10.1103/PhysRevA.83.022110). URL: <https://arxiv.org/abs/1012.1737v2>.

*Commentary.*

Center the rotation at κ = (α − β)/2, so x = θ − κ, and write σ = (α + β)/2. The off-diagonal scores use cos κ and sin σ, and the diagonal scores use cos σ and sin κ. Both differences of squared coefficients are sin α sin β. The triangle inequality bounds all four scores by 2v(cos κ |cos x| + sin σ |sin x|). An off-diagonal score attains the bound by aligning the signs of its two contributions. For α = β = π/2 and v = 1, this reduces to 2(|cos x| + |sin x|), the maximum of the two nonzero score expressions in Wallman, Liang and Bartlett, Eq. (13), with their azimuth convention.

**Theorem 1.2 (Half-turn invariance).**

$$\operatorname{M}\left(\theta+\pi\right)=\operatorname{M}\left(\theta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding π to θ negates all four scalar correlations and thus preserves the magnitudes of the four CHSH scores. This gives a projective period of length π.

**Theorem 1.3 (Sharp peak and an attaining angle).**

$$(\forall \theta, \operatorname{M}\left(\theta\right)\leq2vR) \land \operatorname{M}\left(\kappa+\psi\right)=2vR$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_peak` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michael Seevinck; Jos Uffink (2007). *Local commutativity versus Bell inequality violation for entangled states and versus non-violation for separable states*. DOI: [10.1103/PhysRevA.76.042105](https://doi.org/10.1103/PhysRevA.76.042105). URL: <https://arxiv.org/abs/quant-ph/0703134v3>.

*Acknowledgement.* Lawrence J. Landau (1987). *On the violation of Bell's inequality in quantum theory*. DOI: [10.1016/0375-9601(87)90075-2](https://doi.org/10.1016/0375-9601(87)90075-2).

*Commentary.*

The coefficient vector (cos κ, sin σ) has length R = √(1 + sin α sin β). Its first-quadrant direction is ψ = arccos(cos κ/R). For nonnegative visibility, the envelope is at most 2vR for every rotation and attains that bound at θ = κ + ψ. At v = 1 the peak value agrees with the fixed-openings optimum of Seevinck and Uffink, Sec. III A, Eqs. (14) and (18), where the observables are fixed and the state phase varies. They credit Landau with tightness of the Bell-operator bound. Here the cosine correlator is fixed and the attaining angle rotates Bob's settings.

**Theorem 1.4 (Empty strict violation set at or below threshold).**

$$vR\leq1 \Rightarrow V=\emptyset$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John F. Clauser; Michael A. Horne; Abner Shimony; Richard A. Holt (1969). *Proposed Experiment to Test Local Hidden-Variable Theories*. DOI: [10.1103/PhysRevLett.23.880](https://doi.org/10.1103/PhysRevLett.23.880).

*Commentary.*

Let V = {x ∈ [−π/2, π/2) | M(x + κ) > 2}, using the local bound 2 from the CHSH inequality. When vR ≤ 1, including equality, there are no violating phases. This covers zero visibility and degenerate openings. If either opening is 0 or π, then R = 1.

**Theorem 1.5 (Two disjoint open arcs above threshold).**

$$1<vR \Rightarrow V=(\psi-\delta,\psi+\delta) \cup (-\psi-\delta,-\psi+\delta) \land \operatorname{Disjoint}\left((\psi-\delta,\psi+\delta), (-\psi-\delta,-\psi+\delta)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_arcs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When vR > 1, put δ = arccos(1/(vR)). For x in [−π/2, π/2), M(x + κ) is 2vR cos(|x| − ψ), so strict violation is equivalent to the distance from |x| to ψ being less than δ. The constraints δ ≤ ψ and δ ≤ π/2 − ψ give the two disjoint open intervals (ψ − δ, ψ + δ) and (−ψ − δ, −ψ + δ) inside this period. Their endpoints remain excluded at full visibility, including when an arc reaches 0 or the boundary of the chosen period.

**Theorem 1.6 (Normalized length of the strict violation set).**

$$\frac{\operatorname{vol}\left(V\right)}{\pi}=0 \quad \operatorname{if} vR\leq1, \quad \frac{\operatorname{vol}\left(V\right)}{\pi}=\frac{4\delta}{\pi} \quad \operatorname{if} 1<vR$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_normalized_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Joel J. Wallman; Yeong-Cherng Liang; Stephen D. Bartlett (2011). *Generating nonclassical correlations without fully aligning measurements*. DOI: [10.1103/PhysRevA.83.022110](https://doi.org/10.1103/PhysRevA.83.022110). URL: <https://arxiv.org/abs/1012.1737v2>.

*Commentary.*

For uniform projective rotation, divide the Lebesgue length by π. The fraction is zero at or below threshold and 4δ/π above threshold, since each of the two disjoint intervals has length 2δ. In the orthogonal case R = √2. For two parties under local dephasing, v = (1 − ν)², and the fraction agrees with Wallman, Liang and Bartlett, Eq. (58), on its stated range 0 ≤ ν ≤ 1 − 2^(−1/4). At unit visibility the fraction is one, with the two centered phases 0 and −π/2 excluded by strictness.

**Theorem 1.7 (Strict violation probability at any starting angle).**

$$\forall a, \frac{\operatorname{vol}\left(V_{a}\right)}{\pi}=\frac{\operatorname{vol}\left(V\right)}{\pi}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationInterval_normalized_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let Vₐ = {θ ∈ [a, a + π) | M(θ) > 2}, with a in Bob's original rotation coordinate. The half-turn invariance of M makes the measurable strict-event indicator π-periodic. Its integral over a full period is independent of a. Translating the reference interval by κ identifies its length of violation with that of the centered set V. The normalized lengths agree for all real openings and visibility. Under the angle and visibility bounds above, the centered formula therefore gives the same projective rotation probability from every starting angle.

## References

- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_eq_envelope`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_peak`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_periodic`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationInterval_normalized_volume`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_arcs`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_empty`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_normalized_volume`
