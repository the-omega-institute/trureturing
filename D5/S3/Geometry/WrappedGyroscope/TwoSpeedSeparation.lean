/- GID: D5/S3/Geometry/WrappedGyroscope/TwoSpeedSeparation
   generality: G
   mirror-B: D5/B/S3/Geometry/WrappedGyroscope/TwoSpeedSeparation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The sharp two-speed signed pointer guarantee is half the wrapped step. -/

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation

open Real

noncomputable section

/-- Signed angle of the relative pointer for lab offset δ, Lorentz excess g and turn gap η. -/
def readout (δ g η : ℝ) : Real.Angle := ↑(δ - g * η)

/-- Larger of the two angular distances from a coincident reading. -/
def separation (δ g h η : ℝ) : ℝ :=
  max (dist (readout δ g η) 0) (dist (readout δ (g + h) η) 0)

private theorem readout_sub (δ g h η : ℝ) :
    readout δ g η - readout δ (g + h) η = ↑(h * η) := by
  unfold readout
  rw [← Real.Angle.coe_sub]
  congr 1
  ring

private theorem principal_norm {r : ℝ} (hr : |r| ≤ π) :
    ‖(r : Real.Angle)‖ = |r| := by
  apply (AddCircle.norm_coe_eq_abs_iff (2 * π) two_pi_pos.ne').2
  rwa [abs_of_pos two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero]

/-- Across all common lab offsets the least possible larger separation equals half the
shortest circular distance traversed by the change of setting. The offset at a midpoint
of a shortest arc attains it, including at wrapping ties and at zero displacement. -/
theorem two_speed_minimax (g h η : ℝ) :
    IsLeast (Set.range fun δ : ℝ => separation δ g h η)
      (dist ((h * η : ℝ) : Real.Angle) 0 / 2) := by
  let a : Real.Angle := ↑(h * η)
  let r := a.toReal
  have hr : |r| ≤ π := Real.Angle.abs_toReal_le_pi a
  have hcoe : (r : Real.Angle) = a := Real.Angle.coe_toReal a
  have ha : ‖a‖ = |r| := hcoe ▸ principal_norm hr
  have hhalf : ‖((r / 2 : ℝ) : Real.Angle)‖ = |r| / 2 := by
    rw [principal_norm, abs_div, abs_two]
    rw [abs_div, abs_two]
    linarith [abs_nonneg r]
  change IsLeast _ (dist a 0 / 2)
  constructor
  · refine ⟨g * η + r / 2, ?_⟩
    have hx : readout (g * η + r / 2) g η = ↑(r / 2) := by
      unfold readout
      congr 1
      ring
    have hy : readout (g * η + r / 2) (g + h) η = -((r / 2 : ℝ) : Real.Angle) := by
      have d := readout_sub (g * η + r / 2) g h η
      rw [hx] at d
      change _ = a at d
      rw [← hcoe] at d
      have hh : ((r : ℝ) : Real.Angle) = ↑(r / 2 : ℝ) + ↑(r / 2 : ℝ) := by
        rw [← Real.Angle.coe_add, add_halves]
      rw [hh] at d
      exact neg_injective (by simpa [sub_eq_add_neg] using add_left_cancel d)
    simp [separation, hx, hy, dist_zero_right, hhalf, ha]
  · rintro _ ⟨δ, rfl⟩
    have ht := dist_triangle (readout δ g η) 0 (readout δ (g + h) η)
    rw [dist_eq_norm, readout_sub] at ht
    rw [dist_comm 0] at ht
    change _ ≤ separation δ g h η
    unfold separation
    rw [dist_zero_right]
    linarith [le_max_left (dist (readout δ g η) 0) (dist (readout δ (g + h) η) 0),
      le_max_right (dist (readout δ g η) 0) (dist (readout δ (g + h) η) 0)]

/-- Every odd-quarter-turn gap gives antipodal signed readouts when the Lorentz factors
differ by two. The sharp guarantee, uniformly over the unknown lab offset, is π/2. -/
theorem odd_quarter_turn_antipodes (g η : ℝ)
    (hturn : ∃ k : ℤ, 2 * η = (2 * (k : ℝ) + 1) * π) :
    (∀ δ, readout δ g η - readout δ (g + 2) η = (π : Real.Angle)) ∧
      IsLeast (Set.range fun δ : ℝ => separation δ g 2 η) (π / 2) := by
  obtain ⟨k, hk⟩ := hturn
  have shift : ((2 * η : ℝ) : Real.Angle) = (π : Real.Angle) := by
    rw [hk, show (2 * (k : ℝ) + 1) * π = (k : ℝ) * (2 * π) + π by ring,
      Real.Angle.coe_add, ← zsmul_eq_mul, Real.Angle.coe_zsmul, Real.Angle.coe_two_pi,
      zsmul_zero, zero_add]
  constructor
  · intro δ
    rw [readout_sub, shift]
  · have hm := two_speed_minimax g 2 η
    rw [shift, dist_zero_right, principal_norm (by simp [abs_of_pos pi_pos]),
      abs_of_pos pi_pos] at hm
    exact hm

end

end D5.S3.Geometry.WrappedGyroscope.TwoSpeedSeparation
