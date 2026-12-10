/- GID: D5/S3/Analytic/Asymptotics/SpectralBandMinimax
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/SpectralBandMinimax
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite phase band imposes a sharp two-time cosine-defect minimax bound. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sharp two-time minimax error in a finite phase band

In a normalized nonnegative cosine sum with phases bounded in magnitude by
a number strictly between zero and π, the half-time and full-time losses
lie below the line determined by the band edge. For targets above this
line, an edge mixture attains the exact lower bound on the maximum error.
-/

open scoped BigOperators

namespace SpectralBandMinimax

private theorem cosine_defect_factor (u : ℝ) :
    1 - Real.cos u = 2 * (1 + Real.cos (u / 2)) * (1 - Real.cos (u / 2)) := by
  have h := Real.cos_two_mul (u / 2)
  rw [show 2 * (u / 2) = u by ring] at h
  rw [h]
  ring

private theorem error_lower (D d c S R x y : ℝ)
    (hc : 0 ≤ c) (hx : x ≤ D) (hy : y ≤ d) (hxy : y ≤ c * x) :
    max ((R - c * S) / (1 + c)) (max (S - D) (R - d)) ≤
      max |x - S| |y - R| := by
  let err := max |x - S| |y - R|
  have hxs : x - S ≤ err := (le_abs_self _).trans (le_max_left _ _)
  have hsx : S - x ≤ err := by
    have h := (neg_le_abs (x - S)).trans (le_max_left |x - S| |y - R|)
    linarith
  have hry : R - y ≤ err := by
    have h := (neg_le_abs (y - R)).trans (le_max_right |x - S| |y - R|)
    linarith
  change max ((R - c * S) / (1 + c)) (max (S - D) (R - d)) ≤ err
  apply max_le
  · apply (div_le_iff₀ (by linarith : 0 < 1 + c)).2
    have hmul := mul_le_mul_of_nonneg_left hxs hc
    linarith
  · exact max_le (by linarith) (by linarith)

private theorem edge_attains (D d c S R : ℝ)
    (hD : 0 < D) (hd : 0 < d) (hc : 0 ≤ c) (hcd : c * D = d)
    (hS : 0 ≤ S) (hR : 0 ≤ R) (hratio : c * S ≤ R) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      max |p * D - S| |p * d - R| =
        max ((R - c * S) / (1 + c)) (max (S - D) (R - d)) := by
  have hpos : 0 < D + d := add_pos hD hd
  have hden : 0 < 1 + c := by linarith
  have hE : 0 ≤ (R - c * S) / (1 + c) :=
    div_nonneg (sub_nonneg.mpr hratio) hden.le
  by_cases hsum : S + R ≤ D + d
  · let p := (S + R) / (D + d)
    have hp0 : 0 ≤ p := div_nonneg (add_nonneg hS hR) hpos.le
    have hp1 : p ≤ 1 := (div_le_one hpos).2 hsum
    have hpsum : p * (D + d) = S + R := div_mul_cancel₀ _ hpos.ne'
    have hpc : c * (p * D) = p * d := by
      rw [← hcd]
      ring
    have hEq : p * D - S = (R - c * S) / (1 + c) := by
      apply (eq_div_iff hden.ne').2
      linarith [show (p * D - S) * (1 + c) =
        p * D - S + c * (p * D) - c * S by ring]
    have hEq' : p * d - R = -((R - c * S) / (1 + c)) := by
      linarith
    refine ⟨p, hp0, hp1, le_antisymm ?_ ?_⟩
    · rw [hEq, hEq', abs_of_nonneg hE, abs_neg, abs_of_nonneg hE, max_self]
      exact le_max_left _ _
    · exact error_lower D d c S R (p * D) (p * d) hc
        (mul_le_of_le_one_left hD.le hp1) (mul_le_of_le_one_left hd.le hp1) hpc.symm.le
  · refine ⟨1, zero_le_one, le_rfl, ?_⟩
    simp only [one_mul]
    apply le_antisymm
    · apply le_trans (max_le ?_ ?_) (le_max_right _ _)
      · apply abs_le.mpr
        constructor
        · have h := le_max_left (S - D) (R - d)
          linarith
        · have h := le_max_right (S - D) (R - d)
          linarith [lt_of_not_ge hsum]
      · apply abs_le.mpr
        constructor
        · have h := le_max_right (S - D) (R - d)
          linarith
        · have h := le_max_left (S - D) (R - d)
          linarith [lt_of_not_ge hsum]
    · exact error_lower D d c S R D d hc le_rfl le_rfl hcd.symm.le

/-- For a finite distribution in a phase band of positive width less than π,
the half-time loss obeys the band-edge ratio bound. For nonnegative targets
on or above that line, the best possible two-time uniform error has an exact
formula attained by a mixture of zero phase and the band edge. -/
theorem spectral_band_minimax {ι : Type*} [Fintype ι] (b S R : ℝ)
    (hb0 : 0 < b) (hbpi : b < Real.pi) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hratio : ((1 - Real.cos (b / 2)) / (1 - Real.cos b)) * S ≤ R)
    (w u : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : ∀ i, |u i| ≤ b) :
    let D := 1 - Real.cos b
    let d := 1 - Real.cos (b / 2)
    let c := d / D
    let Lfull := ∑ i, w i * (1 - Real.cos (u i))
    let Lhalf := ∑ i, w i * (1 - Real.cos (u i / 2))
    let E := max ((R - c * S) / (1 + c)) (max (S - D) (R - d))
    Lhalf ≤ c * Lfull ∧
      E ≤ max |Lfull - S| |Lhalf - R| ∧
      ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ max |p * D - S| |p * d - R| = E := by
  dsimp only
  let D := 1 - Real.cos b
  let d := 1 - Real.cos (b / 2)
  let c := d / D
  let Lfull := ∑ i, w i * (1 - Real.cos (u i))
  let Lhalf := ∑ i, w i * (1 - Real.cos (u i / 2))
  let E := max ((R - c * S) / (1 + c)) (max (S - D) (R - d))
  change Lhalf ≤ c * Lfull ∧ E ≤ max |Lfull - S| |Lhalf - R| ∧
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ max |p * D - S| |p * d - R| = E
  have hD : 0 < D := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (0 : ℝ)) hbpi.le hb0
    rw [Real.cos_zero] at h
    exact sub_pos.mpr h
  have hd : 0 < d := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : 0 ≤ (0 : ℝ))
      (show b / 2 ≤ Real.pi by linarith) (show 0 < b / 2 by linarith)
    rw [Real.cos_zero] at h
    exact sub_pos.mpr h
  have hc : 0 ≤ c := div_nonneg hd.le hD.le
  have hcd : c * D = d := div_mul_cancel₀ _ hD.ne'
  have hcos_full (i : ι) : Real.cos b ≤ Real.cos (u i) := by
    rw [← Real.cos_abs (u i)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hbpi.le (hu i)
  have hcos_half (i : ι) : Real.cos (b / 2) ≤ Real.cos (u i / 2) := by
    rw [← Real.cos_abs (u i / 2), abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith) (by linarith [hu i])
  have hfull : Lfull ≤ D := by
    calc
      Lfull ≤ ∑ i, w i * D := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hcos_full i) 1) (hw i)
      _ = D := by rw [← Finset.sum_mul, hw1, one_mul]
  have hhalf : Lhalf ≤ d := by
    calc
      Lhalf ≤ ∑ i, w i * d := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hcos_half i) 1) (hw i)
      _ = d := by rw [← Finset.sum_mul, hw1, one_mul]
  have hpoint (i : ι) : 1 - Real.cos (u i / 2) ≤ c * (1 - Real.cos (u i)) := by
    have hfactor : D = 2 * (1 + Real.cos (b / 2)) * d := cosine_defect_factor b
    have hcross : (1 - Real.cos (u i / 2)) * D ≤ d * (1 - Real.cos (u i)) := by
      calc
        (1 - Real.cos (u i / 2)) * D =
            (2 * (1 + Real.cos (b / 2))) * (d * (1 - Real.cos (u i / 2))) := by
          rw [hfactor]
          ring
        _ ≤ 2 * (1 + Real.cos (u i / 2)) * (d * (1 - Real.cos (u i / 2))) :=
          mul_le_mul_of_nonneg_right (by linarith [hcos_half i])
            (mul_nonneg hd.le (sub_nonneg.mpr (Real.cos_le_one _)))
        _ = d * (1 - Real.cos (u i)) := by
          rw [cosine_defect_factor (u i)]
          ring
    change _ ≤ (d / D) * _
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hD).2 hcross
  have hline : Lhalf ≤ c * Lfull := by
    calc
      Lhalf ≤ ∑ i, c * (w i * (1 - Real.cos (u i))) := by
        apply Finset.sum_le_sum
        intro i _
        rw [mul_left_comm c (w i)]
        exact mul_le_mul_of_nonneg_left (hpoint i) (hw i)
      _ = c * Lfull := by rw [Finset.mul_sum]
  exact ⟨hline, error_lower D d c S R Lfull Lhalf hc hfull hhalf hline,
    edge_attains D d c S R hD hd hc hcd hS hR hratio⟩

end SpectralBandMinimax
