/- GID: D5/S3/Combinatorics/SquareTilings/GeometricMoments
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop geometric moments for the enumeration of square tilings of the binary cube. -/

import Mathlib

/-! Develop geometric moments for the enumeration of square tilings of the binary cube. -/

namespace GKW

open Filter Topology
open scoped BigOperators

namespace GKWSquareStage

theorem geometricMass (q : ℝ) (t : ℕ) :
    (∑ i ∈ Finset.range t, (1 - q) * q^i) = 1 - q^t := by
  rw [← Finset.mul_sum, mul_comm]
  exact geom_sum_mul_neg q t

theorem geometricFirstMoment (q : ℝ) (t : ℕ) :
    (1 - q) * (∑ i ∈ Finset.range t, (1 - q) * q^i * (i : ℝ)) =
      q * (1 - q^t) - (1 - q) * (t : ℝ) * q^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ, Nat.cast_succ]
    ring

theorem geometricLogMoment {q : ℝ} (hq : q < 1) (t : ℕ) :
    (∑ i ∈ Finset.range t, (1 - q) * q^i * Real.log (q^i)) =
      q * (Real.log q / (1 - q)) * (1 - q^t) - q^t * Real.log (q^t) := by
  have hNe : 1 - q ≠ 0 := sub_ne_zero.mpr hq.ne'
  simp_rw [Real.log_pow, ← mul_assoc]
  rw [← Finset.sum_mul]
  apply (mul_right_cancel₀ hNe)
  have h := geometricFirstMoment q t
  calc
    _ = ((1 - q) * (∑ i ∈ Finset.range t, (1 - q) * q^i * (i : ℝ))) * Real.log q := by ring
    _ = (q * (1 - q^t) - (1 - q) * (t : ℝ) * q^t) * Real.log q := by rw [h]
    _ = _ := by field_simp [hNe]

theorem logRatio_squeeze {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) :
    -(1 : ℝ) ≤ q * (Real.log q / (1 - q)) ∧ q * (Real.log q / (1 - q)) ≤ -q := by
  have hDen : 0 < 1 - q := sub_pos.mpr hq₁
  have hHi := Real.log_le_sub_one_of_pos hq
  have hLo := Real.one_sub_inv_le_log_of_pos hq
  have hInv := mul_inv_cancel₀ hq.ne'
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hDen).mpr
    have h := mul_le_mul_of_nonneg_left hLo hq.le
    nlinarith only [h, hInv]
  · apply (div_le_iff₀ hDen).mpr
    have h := mul_le_mul_of_nonneg_left hHi hq.le
    nlinarith only [h]

theorem geometricLogMoment_tendsto {α : Type*} {f : Filter α}
    (q : α → ℝ) (t : α → ℕ) (hq : Tendsto q f (𝓝 1))
    (hInterval : ∀ᶠ d in f, 0 < q d ∧ q d < 1)
    (hTail : Tendsto (fun d => (q d)^(t d)) f (𝓝 0)) :
    Tendsto (fun d => ∑ i ∈ Finset.range (t d),
      (1 - q d) * (q d)^i * Real.log ((q d)^i)) f (𝓝 (-1)) := by
  have hRatio : Tendsto (fun d => q d * (Real.log (q d) / (1 - q d))) f (𝓝 (-1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq.neg ?_ ?_
    · filter_upwards [hInterval] with d hd
      exact (logRatio_squeeze hd.1 hd.2).1
    · filter_upwards [hInterval] with d hd
      exact (logRatio_squeeze hd.1 hd.2).2
  have hMass : Tendsto (fun d => 1 - (q d)^(t d)) f (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hTail (a := (1 : ℝ))
  have hLast : Tendsto (fun d => (q d)^(t d) * Real.log ((q d)^(t d))) f (𝓝 0) := by
    have hCont : Tendsto (fun x : ℝ => x * Real.log x) (𝓝 0) (𝓝 0) := by
      simpa only [zero_mul] using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto
    exact hCont.comp hTail
  have h := (hRatio.mul hMass).sub hLast
  simp only [mul_one, sub_zero] at h
  apply h.congr'
  filter_upwards [hInterval] with d hd
  exact (geometricLogMoment hd.2 (t d)).symm

end GKWSquareStage

end GKW
