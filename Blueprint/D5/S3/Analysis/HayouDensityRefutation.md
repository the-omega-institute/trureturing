# Hayou’s multivariate density question

## Abstract

An exact centered-product separation for Hayou’s additive networks in real L².

**Definition 1.1 (The admissible networks on the open unit cube).**

Lean statement: `D5/S3/Analysis/HayouDensityRefutation.networkClass`

*Formalization.* `D5/S3/Analysis/HayouDensityRefutation.networkClass` (`✓ std3`).

*Citation.* Soufiane Hayou (2023). *On the Connection Between Riemann Hypothesis and a Special Class of Neural Networks*. DOI: [10.48550/arXiv.2309.09171](https://doi.org/10.48550/arXiv.2309.09171). URL: <https://arxiv.org/abs/2309.09171v1>.

*Commentary.*

Section 2.1, printed page 2, defines real Lebesgue Lᵖ, the open cube I_d = (0,1)^d and the fractional part ρ(t) = t − ⌊t⌋. The ambient space here is the whole real L²(I_d), with functions identified almost everywhere. Lean represents it on ℝ^d using the product of the restricted one-dimensional Lebesgue measures, equal to Lebesgue measure restricted to I_d.

Section 3, printed page 4, allows every common finite width m ≥ 1, arbitrary real coefficients cᵢⱼ, and 0 < βᵢⱼ < 1 for every i and j. The single global balance cᵀβ = 0 is the sum of cᵢⱼβᵢⱼ over both indices. The output sums cᵢⱼρ(βᵢⱼ/xⱼ), first over neurons i within each coordinate j, then over all coordinates. The measurable summands are bounded in absolute value by |cᵢⱼ|, so every finite network defines an L² class.

**Theorem 1.2 (Sharp separation in every dimension d ≥ 2).**

Lean statement: `D5/S3/Analysis/HayouDensityRefutation.networkClass_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/HayouDensityRefutation.networkClass_separation` (`✓ std3`). ∎

*Resolves.* `Problems/hayou-2023-multivariate-density` (refuted) by `D5/S3/Analysis/HayouDensityRefutation.networkClass_separation`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hayou-2023-multivariate-density","declaration_gid":"D5/S3/Analysis/HayouDensityRefutation.networkClass_separation","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Soufiane Hayou (2023). *On the Connection Between Riemann Hypothesis and a Special Class of Neural Networks*. DOI: [10.48550/arXiv.2309.09171](https://doi.org/10.48550/arXiv.2309.09171). URL: <https://arxiv.org/abs/2309.09171v1>.

*Commentary.*

For each d ≥ 2 choose h(x) = (x₁ − 1/2)(x₂ − 1/2). A summand depending on xⱼ leaves at least one of the two centered factors alone in its coordinate. That factor integrates to zero, so ⟨h,f⟩ = 0 for every admissible network f. Each centered factor has integral of its square equal to 1/12. All remaining coordinates have measure one, giving ‖h‖₂² = 1/144.

Thus ‖h − f‖₂² = 1/144 + ‖f‖₂². Width one, zero coefficients and all βᵢⱼ = 1/2 give an admissible zero network and attain the minimum distance 1/12. The open ball of that radius about h misses the class in every dimension d ≥ 2.

The Lean theorem gives non-density in the full real L² space, the least distance to the centered product, and attainment by the zero network. Its proof depends only on the coordinate-additive form and the admissibility of zero.

Section 3.1, printed page 4, asks whether classical RH implies full-space density for d ≥ 2. For the literal negation of that implication, the frozen theorem riemannHypothesis : RiemannHypothesis from D5.S3.Zeros.GRH supplies the antecedent. Applying a proposed implication to that theorem would give density, contradicting separation in the chosen dimension. Dimension two already contradicts the universally quantified implication.

Corollary 3 starts from density and concludes a zero-free half-plane. Approximation of the constant one in Sections 3–4 is a separate question about the distance from a different target.

## References

- Truth anchor: `D5/S3/Analysis/HayouDensityRefutation.networkClass`
- Truth anchor: `D5/S3/Analysis/HayouDensityRefutation.networkClass_separation`
