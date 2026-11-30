/- GID: D5/S3/Analytic/PlanarHurwitzPhasor
   generality: G
   mirror-B: D5/B/S3/Analytic/PlanarHurwitzPhasor
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: identify the blind lines and active families of the planar Hurwitz readout -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.PlanarHurwitzPhasor

/-- The least scaled reading among the four signed coordinate axes. -/
noncomputable def axisGap (r s : ℝ) :=
  min (min |3*r-s| |r+3*s|) (min |r-3*s| |3*r+s|)

/-- The two independent sign choices in the body-diagonal planes. -/
noncomputable def bodyGap (r s : ℝ) :=
  max (min |2*r+s| |r-2*s|) (min |2*r-s| |r+2*s|)

noncomputable def gap (r s : ℝ) := min (axisGap r s) (bodyGap r s)

theorem independent_choices (p q v w : ℝ) :
    min (min (max p v) (max p w)) (min (max q v) (max q w)) =
      max (min p q) (min v w) := by
  rw [← sup_inf_left,← sup_inf_left,← sup_inf_right]

theorem axis_folded (a b : ℝ) (h : b ≤ a) (hb : 0 ≤ b) :
    axisGap a b = |a-3*b| := by
  have bound {v : ℝ} (hn : 0 ≤ v) (h₁ : -(a-3*b) ≤ v) (h₂ : a-3*b ≤ v) :
      |a-3*b| ≤ |v| := by rw [abs_of_nonneg hn,abs_le]; constructor <;> linarith
  have hx : |a-3*b| ≤ |3*a-b| := bound (by linarith) (by linarith) (by linarith)
  have hy : |a-3*b| ≤ |a+3*b| := bound (by linarith) (by linarith) (by linarith)
  have hz : |a-3*b| ≤ |3*a+b| := bound (by linarith) (by linarith) (by linarith)
  unfold axisGap
  rw [min_eq_left hz,min_eq_right (le_min hx hy)]

theorem body_folded (a b : ℝ) (h : b ≤ a) (hb : 0 ≤ b) :
    bodyGap a b = min (a+2*b) (2*a-b) := by
  have h₁ : |a-2*b| ≤ 2*a+b := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₂ : |a-2*b| ≤ 2*a-b := abs_le.mpr ⟨by linarith,by linarith⟩
  have h₃ : |a-2*b| ≤ a+2*b := abs_le.mpr ⟨by linarith,by linarith⟩
  unfold bodyGap
  rw [abs_of_nonneg (by linarith : 0 ≤ 2*a+b),abs_of_nonneg (by linarith : 0 ≤ 2*a-b),
    abs_of_nonneg (by linarith : 0 ≤ a+2*b),min_eq_right h₁,max_eq_right (le_min h₂ h₃),
    min_comm]

theorem gap_folded (a b : ℝ) (h : b ≤ a) (hb : 0 ≤ b) :
    gap a b = min |a-3*b| (2*a-b) := by
  have hu : |a-3*b| ≤ a+2*b := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [gap,axis_folded a b h hb,body_folded a b h hb,← min_assoc,min_eq_left hu]

theorem blind_iff (a b : ℝ) (h : b ≤ a) (hb : 0 ≤ b) : gap a b = 0 ↔ a = 3*b := by
  rw [gap_folded a b h hb]
  by_cases hab : |a-3*b| ≤ 2*a-b
  · rw [min_eq_left hab,abs_eq_zero]; constructor <;> intro h' <;> linarith
  · rw [min_eq_right (le_of_not_ge hab)]
    constructor <;> intro h' <;> exfalso
    · have : a=0 := by linarith
      have : b=0 := by linarith
      simp_all
    · rw [h', sub_self,abs_zero] at hab
      linarith

theorem axis_active_iff (a b : ℝ) (h : b ≤ a) (hb : 0 ≤ b) :
    gap a b = axisGap a b ↔ 4*b ≤ 3*a := by
  rw [gap_folded a b h hb,axis_folded a b h hb,min_eq_left_iff,abs_le]
  constructor
  · rintro ⟨h₁,h₂⟩
    linarith
  · intro h₁
    constructor <;> linarith

theorem body_active_iff (a b : ℝ) (h : b ≤ a) (hb : 0 ≤ b) :
    gap a b = bodyGap a b ↔ b = 0 ∨ 3*a ≤ 4*b := by
  rw [gap, min_eq_right_iff, axis_folded a b h hb, body_folded a b h hb, min_le_iff]
  rcases le_total (3*b) a with hh | hh
  · rw [abs_of_nonneg (by linarith)]
    constructor <;> rintro (h₁|h₁) <;> left <;> linarith
  · rw [abs_of_nonpos (by linarith)]
    constructor <;> rintro (h₁|h₁) <;> first | left; linarith | right; linarith

private theorem neg_s (r s : ℝ) : gap r (-s) = gap r s := by
  simp only [gap,axisGap,bodyGap,mul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  ac_rfl

private theorem swap (r s : ℝ) : gap s r = gap r s := by
  unfold gap axisGap bodyGap
  rw [abs_sub_comm (3*s) r,abs_sub_comm s (3*r),abs_sub_comm (2*s) r,abs_sub_comm s (2*r)]
  rw [add_comm s (3*r),add_comm (3*s) r,add_comm s (2*r),add_comm (2*s) r]
  ac_rfl

theorem all_phases (r s : ℝ) :
    let a := max |r| |s|
    let b := min |r| |s|
    gap r s = min |a-3*b| (2*a-b) := by
  have abs_s (u v : ℝ) : gap u |v| = gap u v := by
    rcases le_total 0 v with hv | hv
    · rw [abs_of_nonneg hv]
    · rw [abs_of_nonpos hv,neg_s]
  have g : gap |r| |s| = gap r s := by rw [abs_s,swap,abs_s,swap]
  rw [← g]
  dsimp only
  rcases le_total |r| |s| with h | h
  · rw [max_eq_right h,min_eq_left h,swap]
    exact gap_folded _ _ h (abs_nonneg r)
  · rw [max_eq_left h,min_eq_right h]
    exact gap_folded _ _ h (abs_nonneg s)

/-- Clearing a common denominator scales the numerator margin by the same factor. -/
theorem nonnegative_scale (k r s : ℝ) (hk : 0 ≤ k) : gap (k*r) (k*s) = k*gap r s := by
  unfold gap axisGap bodyGap
  rw [show 3*(k*r)-(k*s) = k*(3*r-s) by ring,
      show (k*r)+3*(k*s) = k*(r+3*s) by ring,
      show (k*r)-3*(k*s) = k*(r-3*s) by ring,
      show 3*(k*r)+(k*s) = k*(3*r+s) by ring,
      show 2*(k*r)+(k*s) = k*(2*r+s) by ring,
      show (k*r)-2*(k*s) = k*(r-2*s) by ring,
      show 2*(k*r)-(k*s) = k*(2*r-s) by ring,
      show (k*r)+2*(k*s) = k*(r+2*s) by ring]
  simp only [abs_mul,abs_of_nonneg hk,← mul_min_of_nonneg _ _ hk,← mul_max_of_nonneg _ _ hk]

end D5.S3.Analytic.PlanarHurwitzPhasor
