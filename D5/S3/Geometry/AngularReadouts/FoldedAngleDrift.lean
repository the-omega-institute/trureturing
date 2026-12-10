/- GID: D5/S3/Geometry/AngularReadouts/FoldedAngleDrift
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FoldedAngleDrift
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact minimum separation of paired angles with shared and side-specific drift. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact separation for two angular observations with bounded drift. -/

set_option autoImplicit false

namespace D5.S3.Geometry.AngularReadouts.FoldedAngleDrift

open Set

private theorem pair_abs (x y : ℝ) : max |x+y| |x-y| = |x|+|y| := by
  apply le_antisymm
  · apply max_le
    · exact abs_add_le _ _
    · exact abs_sub _ _
  · rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · have h : |x|+|y| = |x+y| := by
        rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (add_nonneg hx hy)]
      exact h.le.trans (le_max_left _ _)
    · have h : |x|+|y| = |x-y| := by
        rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (show 0 ≤ x-y by linarith)]
        ring
      exact h.le.trans (le_max_right _ _)
    · have h : |x|+|y| = |x-y| := by
        rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (show x-y ≤ 0 by linarith)]
        ring
      exact h.le.trans (le_max_right _ _)
    · have h : |x|+|y| = |x+y| := by
        rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (add_nonpos hx hy)]
        ring
      exact h.le.trans (le_max_left _ _)

private theorem cap_shift (x cap : ℝ) (hcap : 0 ≤ cap) :
    ∃ shift : ℝ, |shift| ≤ cap ∧ |x+shift| = max 0 (|x|-cap) := by
  by_cases hx : x ≤ -cap
  · refine ⟨cap, ?_, ?_⟩
    · rw [abs_of_nonneg hcap]
    rw [abs_of_nonpos (show x+cap ≤ 0 by linarith), abs_of_nonpos (show x ≤ 0 by linarith)]
    rw [max_eq_right (show 0 ≤ -x-cap by linarith)]
    ring
  · by_cases hy : cap ≤ x
    · refine ⟨-cap, ?_, ?_⟩
      · rw [abs_neg, abs_of_nonneg hcap]
      rw [abs_of_nonneg (show 0 ≤ x+-cap by linarith), abs_of_nonneg (hcap.trans hy)]
      rw [max_eq_right (show 0 ≤ x-cap by linarith)]
      ring
    · refine ⟨-x, ?_, ?_⟩
      · rw [abs_neg]
        exact abs_le.mpr ⟨le_of_not_ge hx, le_of_not_ge hy⟩
      have h : |x| ≤ cap := abs_le.mpr ⟨le_of_not_ge hx, le_of_not_ge hy⟩
      rw [max_eq_left (sub_nonpos.mpr h), add_neg_cancel, abs_zero]

private theorem max_decrease (x y cap : ℝ) :
    max (max 0 (x-cap)) (max 0 (y-cap)) = max 0 (max x y-cap) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (max_le_max_left 0 (sub_le_sub_right h cap))]
  · rw [max_eq_left h, max_eq_left (max_le_max_left 0 (sub_le_sub_right h cap))]

private theorem abs_before_shift (x shift : ℝ) : |x| ≤ |x+shift|+|shift| := by
  have h : x+shift-shift=x := by ring
  simpa only [h] using (abs_sub (x+shift) shift)

public theorem commonOffset_sideError_minimum (m g ν r : ℝ) (hν : 0 ≤ ν) (hr : 0 ≤ r) :
    IsLeast
      {z : ℝ | ∃ d e₁ e₂ : ℝ,
        |d| ≤ 2*ν ∧ |e₁| ≤ 2*r ∧ |e₂| ≤ 2*r ∧
          z = max |(m+d)+g/2+e₁| |(m+d)-g/2+e₂|}
      (max 0 (|g|/2+max 0 (|m|-2*ν)-2*r)) := by
  constructor
  · obtain ⟨d, hd, hd'⟩ := cap_shift m (2*ν) (by linarith)
    obtain ⟨e₁, he₁, he₁'⟩ := cap_shift ((m+d)+g/2) (2*r) (by linarith)
    obtain ⟨e₂, he₂, he₂'⟩ := cap_shift ((m+d)-g/2) (2*r) (by linarith)
    refine ⟨d,e₁,e₂,hd,he₁,he₂,?_⟩
    rw [he₁',he₂',max_decrease,pair_abs,hd',abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [add_comm (max 0 (|m|-2*ν))]
  · intro z hz
    rcases hz with ⟨d,e₁,e₂,hd,he₁,he₂,rfl⟩
    let candidate := max |(m+d)+g/2+e₁| |(m+d)-g/2+e₂|
    have hc : max 0 (|m|-2*ν) ≤ |m+d| := by
      apply max_le (abs_nonneg _)
      have h := abs_before_shift m d
      linarith
    have hfirst : |(m+d)+g/2| ≤ candidate+2*r :=
      (abs_before_shift ((m+d)+g/2) e₁).trans (add_le_add (le_max_left _ _) he₁)
    have hsecond : |(m+d)-g/2| ≤ candidate+2*r :=
      (abs_before_shift ((m+d)-g/2) e₂).trans (add_le_add (le_max_right _ _) he₂)
    have hp := max_le hfirst hsecond
    rw [pair_abs, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hp
    change max 0 (|g|/2+max 0 (|m|-2*ν)-2*r) ≤ candidate
    exact max_le ((abs_nonneg _).trans (le_max_left _ _)) (by linarith)

end D5.S3.Geometry.AngularReadouts.FoldedAngleDrift
