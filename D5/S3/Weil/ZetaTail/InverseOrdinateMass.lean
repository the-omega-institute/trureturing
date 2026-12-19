/- GID: D5/S3/Weil/ZetaTail/InverseOrdinateMass
   generality: I
   mirror-B: D5/B/S3/Weil/ZetaTail/InverseOrdinateMass
   mirror-E: none(waiver:analytic-inequality)
   anchors: []
   utility: none
   digest: The strict inverse-ordinate reference mass has a compact-uniform two-term estimate. -/

import D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Strict inverse-ordinate mass on compact intervals -/

namespace D5.S3.Weil.ZetaTail.InverseOrdinateMass

open Set MeasureTheory
open D5.S3.Weil.ZetaTail.PositiveOrdinateLaw (referenceLaw)
open D5.S3.Weil.ZetaTail.PositiveOrdinateStrictMass (referenceLaw_strictMass_twoTerms)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass firstLiMass_pos)

/-- The normalized strict reference mass has a two-term estimate uniform down to zero. -/
theorem referenceLaw_inverseOrdinateMass_twoTerms {A : ℝ} (hA : 0 < A) :
    ∃ G₀ C : ℝ, 1 < G₀ ∧ 0 ≤ C ∧ ∀ G, G₀ ≤ G →
      ∀ x ∈ Icc 0 A,
        |G / Real.log G * referenceLaw.real {u : ℝ | 0 < u ∧ G / u < x} -
          x / (Real.pi * firstLiMass) -
          (x * (1 - Real.log (2 * Real.pi)) - x * Real.log x) /
            (Real.pi * firstLiMass * Real.log G)| ≤ C * (Real.log G / G) := by
  obtain ⟨H, D, hH, hD, htail⟩ := referenceLaw_strictMass_twoTerms
  obtain ⟨B, hB⟩ : BddAbove ((fun x : ℝ => |x * Real.log x|) '' Icc 0 A) :=
    isCompact_Icc.bddAbove_image Real.continuous_mul_log.abs.continuousOn
  have hB0 : 0 ≤ B := by
    simpa using hB (mem_image_of_mem (fun x : ℝ => |x * Real.log x|)
      (show (0 : ℝ) ∈ Icc 0 A from ⟨le_rfl, hA.le⟩))
  have hExp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨max (Real.exp 1) (A * H), D * (A + B)^2,
    hExp.trans_le (le_max_left _ _), mul_nonneg hD (sq_nonneg _), ?_⟩
  intro G hG x hx
  have hG1 : 1 < G := hExp.trans_le ((le_max_left _ _).trans hG)
  have hG0 : 0 < G := zero_lt_one.trans hG1
  have hlog1 : 1 ≤ Real.log G := by
    have h := Real.log_le_log (Real.exp_pos 1) ((le_max_left _ _).trans hG)
    rwa [Real.log_exp] at h
  have hlog : 0 < Real.log G := zero_lt_one.trans_le hlog1
  rcases hx.1.eq_or_lt with hzero | hx0
  · subst x
    have he : {u : ℝ | 0 < u ∧ G / u < 0} = ∅ := by
      ext u
      exact iff_false_intro (fun hu => (div_pos hG0 hu.1).not_gt hu.2)
    rw [he]
    simpa using mul_nonneg (mul_nonneg hD (sq_nonneg (A + B))) (div_nonneg hlog.le hG0.le)
  have hcut : H ≤ G / x := (le_div_iff₀ hx0).mpr <| calc
    H * x ≤ H * A := mul_le_mul_of_nonneg_left hx.2 (zero_lt_one.trans hH).le
    _ ≤ G := by simpa [mul_comm] using (le_max_right (Real.exp 1) (A * H)).trans hG
  have he : {u : ℝ | 0 < u ∧ G / u < x} = Ioi (G / x) := by
    ext u
    constructor
    · intro hu
      exact (div_lt_iff₀ hx0).mpr (by
        simpa only [mul_comm x u] using (div_lt_iff₀ hu.1).mp hu.2)
    · intro hu
      have hu0 : 0 < u := (div_pos hG0 hx0).trans hu
      exact ⟨hu0, (div_lt_iff₀ hu0).mpr (by
        simpa only [mul_comm u x] using (div_lt_iff₀ hx0).mp hu)⟩
  rw [he]
  have hlogQuot : Real.log (G / x) = Real.log G - Real.log x :=
    Real.log_div hG0.ne' hx0.ne'
  have main :
      G / Real.log G *
        ((Real.log (G / x / (2 * Real.pi)) + 1) / (Real.pi * firstLiMass * (G / x))) =
      x / (Real.pi * firstLiMass) +
        (x * (1 - Real.log (2 * Real.pi)) - x * Real.log x) /
          (Real.pi * firstLiMass * Real.log G) := by
    rw [Real.log_div (div_pos hG0 hx0).ne' (by positivity), hlogQuot]
    field_simp [hlog.ne', hG0.ne', hx0.ne', Real.pi_ne_zero, firstLiMass_pos.ne']
    <;> ring
  have hscaled := mul_le_mul_of_nonneg_left (htail (G / x) hcut) (div_nonneg hG0.le hlog.le)
  have hbound :
      |x * Real.log G - x * Real.log x| ≤ (A + B) * Real.log G := calc
    _ ≤ |x * Real.log G| + |x * Real.log x| := abs_sub _ _
    _ ≤ A * Real.log G + B := add_le_add
      (by rw [abs_of_nonneg (mul_nonneg hx0.le hlog.le)]; exact mul_le_mul_of_nonneg_right hx.2 hlog.le)
      (hB (mem_image_of_mem _ hx))
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hB0 hlog1) _
  have hsquare :
      (x * Real.log G - x * Real.log x)^2 ≤ ((A + B) * Real.log G)^2 :=
    sq_le_sq.mpr (hbound.trans (le_abs_self _))
  calc
    _ = |(G / Real.log G) * (referenceLaw.real (Ioi (G / x)) -
          (Real.log (G / x / (2 * Real.pi)) + 1) / (Real.pi * firstLiMass * (G / x)))| := by
      apply congrArg abs
      conv_rhs => rw [mul_sub, main]
      ring
    _ ≤ (G / Real.log G) * (D * (Real.log (G / x)^2 / (G / x)^2)) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hG0.le hlog.le)]
      exact hscaled
    _ = D * ((x * Real.log G - x * Real.log x)^2 / (G * Real.log G)) := by
      rw [hlogQuot]
      field_simp [hlog.ne', hG0.ne', hx0.ne']
      <;> ring
    _ ≤ D * (((A + B) * Real.log G)^2 / (G * Real.log G)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsquare (mul_nonneg hG0.le hlog.le)) hD
    _ = D * (A + B)^2 * (Real.log G / G) := by
      field_simp [hlog.ne', hG0.ne']
      <;> ring

end D5.S3.Weil.ZetaTail.InverseOrdinateMass
