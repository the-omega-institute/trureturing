/- GID: D5/S3/Quantum/Walks/VirenP8/ExplicitDensity
   generality: I
   mirror-B: D5/B/S3/Quantum/Walks/VirenP8/ExplicitDensity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: An explicit positive-time probability density for uniform mixing on the eight-vertex path. -/

import D5.S3.Quantum.Walks.VirenP8.DensityMoments

/-! An explicit positive-time probability density for uniform mixing on the eight-vertex path. -/

set_option autoImplicit false

open MeasureTheory Set

namespace D5.S3.Quantum.Walks.VirenP8.ExplicitDensity

noncomputable section

/-- A single explicit probability density simultaneously mixes every entry of the physical walk. -/
theorem result :
    a = 2 * Real.cos (2 * Real.pi / 9) ∧
    b = 2 * Real.cos (4 * Real.pi / 9) ∧
    eta = 1 / 1024 ∧
    (∀ t : ℝ, density t =
      2 * ((1 / 1024 : ℝ) / Real.pi) * Real.sinc ((1 / 1024 : ℝ) * t) ^ 2 *
        ((1 - (Real.cos (2 * (a * t) + b * t) + Real.cos (a * t + 2 * (b * t)) +
                 Real.cos (a * t - b * t)) / 4) *
         (1 - (Real.cos (a * t + b * t - t) + Real.cos (a * t + t) +
                 Real.cos (b * t + t)) / 3))) ∧
    (∀ t : ℝ, 0 ≤ density t) ∧
    ContDiffOn ℝ ⊤ density (Ioi 0) ∧
    IntegrableOn density (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), density t) = 1 ∧
    (∀ r s : Fin 8, (∫ t in Ioi (0 : ℝ), density t *
      Real.cos ((2 * Real.cos (((r.val : ℝ) + 1) * Real.pi / 9) -
                 2 * Real.cos (((s.val : ℝ) + 1) * Real.pi / 9)) * t)) =
      if r = s then 1 else if r.val % 2 = s.val % 2 then -(1 / 8 : ℝ) else 0) ∧
    (∀ u v : Fin 8, (∫ t in Ioi (0 : ℝ), density t *
      Complex.normSq ((NormedSpace.exp (((t : ℂ) * Complex.I) • Physical.adjacency)) u v)) =
        1 / 8) := by
  obtain ⟨hnonneg, hsmooth, hint, hm⟩ := density_spec
  have hmass : (∫ t in Ioi (0 : ℝ), density t) = 1 := by
    simpa [target] using hm 0 0
  exact ⟨rfl, rfl, rfl, fun _ => rfl, hnonneg, hsmooth, hint, hmass, hm,
    fun u v => weighted_mixing_sufficient hint hm u v⟩

end

end D5.S3.Quantum.Walks.VirenP8.ExplicitDensity
