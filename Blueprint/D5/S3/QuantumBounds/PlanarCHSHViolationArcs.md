# Planar CHSH violation arcs

## Abstract

The largest planar cosine CHSH score has an attained peak and an exact strict violation window.

Alice chooses angles 0 and α. Bob chooses angles θ and θ + β. The scalar correlator for settings a and b is η cos(a − b), with both openings in [0, π] and visibility v (denoted η in Lean) in [0, 1]. Each single-minus score sums the four correlations after negating one entry. The score M is the largest magnitude of these four sums. The fixed operator construction in CHSHWitness gives the orthogonal Tsirelson benchmark. Wallman, Liang and Bartlett treat orthogonal settings in equations (13) and (58) of arXiv:1012.1737v2. For two parties, their local dephasing gives visibility (1 − ν)².

**Theorem 1.1 (Exact pointwise envelope).**

$$\operatorname{M}\left(\theta\right)=2v(\operatorname{cos}\left(\kappa\right)\lvert\operatorname{cos}\left(x\right)\rvert+\operatorname{sin}\left(\sigma\right)\lvert\operatorname{sin}\left(x\right)\rvert)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_eq_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Center the rotation at κ = (α − β)/2, so x = θ − κ, and write σ = (α + β)/2. The two complementary pairs of scores involve cos κ and sin σ in the first pair and cos σ and sin κ in the second. Both differences of squared coefficients are sin α sin β. The first pair therefore gives the envelope 2v(cos κ |cos x| + sin σ |sin x|) for every θ.

**Theorem 1.2 (Half-turn invariance).**

$$\operatorname{M}\left(\theta+\pi\right)=\operatorname{M}\left(\theta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_periodic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding π to θ negates all four scalar correlations and thus preserves the magnitudes of the four CHSH scores. This gives a projective period of length π.

**Theorem 1.3 (Sharp peak and an attaining angle).**

$$\forall \theta, \operatorname{M}\left(\theta\right)\leq2vR \land \operatorname{M}\left(\kappa+\psi\right)=2vR$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_peak` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficient vector (cos κ, sin σ) has length R = √(1 + sin α sin β). Its first-quadrant direction is ψ = arccos(cos κ/R). For nonnegative visibility, the envelope is at most 2vR for every rotation and attains that bound at θ = κ + ψ.

**Theorem 1.4 (Empty strict violation set at or below threshold).**

$$vR\leq1 \Rightarrow V=\emptyset$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let V be the set of centered phases in [−π/2, π/2) with M > 2. When vR ≤ 1, including equality, there are no violating phases.

**Theorem 1.5 (Two disjoint open arcs above threshold).**

$$1<vR \Rightarrow V=(\psi-\delta,\psi+\delta) \cup (-\psi-\delta,-\psi+\delta) \land \operatorname{Disjoint}\left((\psi-\delta,\psi+\delta), (-\psi-\delta,-\psi+\delta)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_arcs` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When vR > 1, put δ = arccos(1/(vR)). For x in [−π/2, π/2), the envelope is 2vR cos(|x| − ψ), so strict violation is equivalent to the distance from |x| to ψ being less than δ. The constraints δ ≤ ψ and δ ≤ π/2 − ψ give the two disjoint open intervals (ψ − δ, ψ + δ) and (−ψ − δ, −ψ + δ) inside this period. Their endpoints remain excluded at full visibility.

**Theorem 1.6 (Normalized length of the strict violation set).**

$$\frac{\operatorname{vol}\left(V\right)}{\pi}=0 \quad \operatorname{if} vR\leq1, \quad \frac{\operatorname{vol}\left(V\right)}{\pi}=\frac{4\delta}{\pi} \quad \operatorname{if} 1<vR$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_normalized_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For uniform projective rotation, divide the Lebesgue length by π. The fraction is zero at or below threshold and 4δ/π above threshold, since each of the two disjoint intervals has length 2δ.

## References

- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_eq_envelope`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_peak`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.maxScore_periodic`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_arcs`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_eq_empty`
- Truth anchor: `D5/S3/QuantumBounds/PlanarCHSHViolationArcs.violationSet_normalized_volume`
