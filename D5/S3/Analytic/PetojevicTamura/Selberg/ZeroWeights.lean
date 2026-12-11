/- GID: D5/S3/Analytic/PetojevicTamura/Selberg/ZeroWeights
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Absolute summability of multiplicity-weighted zero terms. -/

-- Copyright 2026 Steve Hubbard. SPDX-License-Identifier: Apache-2.0
-- Modified port of GoldbachLean (Steve Hubbard).
-- Source at https://github.com/sthubbar/goldbach-lean/tree/05fe86a4649a4bb2728244a8805ec6bbc822d250/entries/languascozaccagnini2012/LeanLab/
--   PNTPort/Selberg/Sharp2.lean
--   PNTPort/Selberg/Sharp3.lean
-- Modified from the local SelbergZeros dyadic argument to use the unconditional head count.
-- License and notice: docs/reports/third-party/goldbach-lean/.
import D5.S3.Analytic.PetojevicTamura.Selberg.ActualZeroBounds
import Mathlib.NumberTheory.LSeries.ZetaZeros

namespace PetojevicTamura.SelbergPort

open Complex Finset Filter MeasureTheory Topology
open scoped Real

theorem summableActualZeroWeights : Summable (fun ρ : NZs => hw ρ.1) := by
  classical
  let S : Set NZs := {ρ | ‖(ρ : ℂ)‖ ≤ 6}
  let f : NZs → ℝ := fun ρ => hw ρ.1
  have hball : IsCompact (Metric.closedBall (0 : ℂ) 6) := isCompact_closedBall _ _
  have hfinite : S.Finite := by
    apply (hball.inter_riemannZetaZeros_finite.preimage Subtype.val_injective.injOn).subset
    intro ρ hρ
    refine ⟨?_, ρ.2.1⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hρ
  have hfin : Summable (S.indicator f) :=
    summable_of_hasFiniteSupport (hfinite.subset Set.support_indicator_subset)
  have htail : Summable (Sᶜ.indicator f) := by
    obtain ⟨C, hC, hb⟩ := tail_log_sum actualZeroHeadCount
    refine summable_of_sum_le (c := C * (Real.log (6 + 4) + 3)^2 / 6)
      (fun ρ => Set.indicator_nonneg (fun z _ => by
        change 0 ≤ (analyticOrderNatAt riemannZeta (z : ℂ) : ℝ) / ‖(z : ℂ) * (z + 1)‖
        positivity) _) ?_
    intro s
    let u := s.filter (fun ρ : NZs => 6 < ‖(ρ : ℂ)‖)
    let T := u.map (Function.Embedding.subtype (fun ρ : ℂ => riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1))
    have hT (ρ : ℂ) (hρ : ρ ∈ T) : NZ ρ ∧ 6 < ‖ρ‖ := by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hρ
      exact ⟨z.2, (Finset.mem_filter.mp hz).2⟩
    have hm := hb 6 le_rfl T hT
    have hsum : (∑ ρ ∈ s, Sᶜ.indicator f ρ) = ∑ ρ ∈ T, hw ρ := by
      unfold T
      rw [Finset.sum_map]
      change (∑ ρ ∈ s, Sᶜ.indicator f ρ) = ∑ ρ ∈ u, f ρ
      unfold u
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : 6 < ‖(ρ : ℂ)‖
      · have hmem : ρ ∈ Sᶜ := not_le.mpr h
        simp [h, Set.indicator_of_mem hmem]
      · have hmem : ρ ∉ Sᶜ := by
          intro hx
          exact h (lt_of_not_ge hx)
        simp [h, Set.indicator_of_notMem hmem]
    rw [hsum]
    refine (Finset.sum_le_sum fun ρ hρ => ?_).trans hm
    obtain ⟨hzero, hsize⟩ := hT ρ hρ
    have hp : 0 < ‖ρ‖ := by linarith
    have hnorm : ‖ρ‖ ≤ ‖ρ + 1‖ := norm_le_norm_add_one hzero.2.1.le
    calc
      hw ρ ≤ mz ρ / ‖ρ‖ ^ 2 := by
        unfold hw mz
        rw [norm_mul, pow_two]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hp hp)
          (mul_le_mul_of_nonneg_left hnorm hp.le)
      _ ≤ mz ρ * Real.log (‖ρ‖ + 4) / ‖ρ‖ ^ 2 :=
        div_le_div_of_nonneg_right
          (le_mul_of_one_le_right (mz_nonneg ρ) (one_le_log_add_four hp.le)) (by positivity)
  apply (hfin.add htail).congr
  intro ρ
  by_cases h : ρ ∈ S <;> simp [h, f]

end PetojevicTamura.SelbergPort
