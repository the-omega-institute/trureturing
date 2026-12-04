/- GID: D5/S3/Geometry/ProbabilityTransport/FirstPrimeChordMonotonicity
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FirstPrimeChordMonotonicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-active chord descends with offset inside the strict first-prime window. -/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare the rate secant with the offset tangents of the active response curves. -/

set_option autoImplicit false

namespace D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity

open Real Set

noncomputable section

private def X (s t : ℝ) : ℝ := sinh (s*t-log 2)

private def Y (s d t : ℝ) : ℝ := sinh (s*(t+d)-log 2)

private def xdot (s t : ℝ) : ℝ := s*cosh (s*t-log 2)

private def ydot (s d t : ℝ) : ℝ := s*cosh (s*(t+d)-log 2)

private theorem x_deriv (s t : ℝ) : HasDerivAt (X s) (xdot s t) t := by
  unfold X xdot
  simpa [mul_comm,Function.comp_def] using
    (Real.hasDerivAt_sinh (s*t-log 2)).comp t
      (((hasDerivAt_id t).const_mul s).sub_const (log 2))

private theorem y_deriv (s d t : ℝ) : HasDerivAt (Y s d) (ydot s d t) t := by
  unfold Y ydot
  simpa [mul_comm,Function.comp_def] using
    (Real.hasDerivAt_sinh (s*(t+d)-log 2)).comp t
      ((((hasDerivAt_id t).add_const d).const_mul s).sub_const (log 2))

private def gap (a b t : ℝ) : ℝ := X b t-X a t

private def slope (a b d t : ℝ) : ℝ := (Y b d t-Y a d t)/gap a b t

private def alpha (a b x t : ℝ) : ℝ := (X b t-x)/gap a b t

/-- Chord height at the bracketed abscissa for the two active response curves. -/
public def chordHeight (a b d x t : ℝ) : ℝ :=
  alpha a b x t*Y a d t + (1-alpha a b x t)*Y b d t

private theorem gap_pos {a b t : ℝ} (hab : a < b) (ht : 0 < t) : 0 < gap a b t := by
  unfold gap X
  exact sub_pos.mpr (Real.sinh_strictMono (sub_lt_sub_right
    (mul_lt_mul_of_pos_right hab ht) _))

private theorem chord_deriv {a b d x t : ℝ} (hg : gap a b t ≠ 0) :
    HasDerivAt (chordHeight a b d x) (alpha a b x t*(ydot a d t-slope a b d t*xdot a t) +
      (1-alpha a b x t)*(ydot b d t-slope a b d t*xdot b t)) t := by
  have hw := ((x_deriv b t).sub_const x).div ((x_deriv b t).sub (x_deriv a t)) hg
  have h := (hw.mul (y_deriv a d t)).add
    (((hasDerivAt_const t (1:ℝ)).sub hw).mul (y_deriv b d t))
  convert h using 1 <;> try rfl
  simp [alpha,slope,gap]
  field_simp [show X b t-X a t ≠ 0 from hg]
  ring

private theorem secant_slope_bound {a b d t : ℝ} (hab : a < b) (ht : 0 < t)
    (hd : 0 < d) (ha : 0 < a) (hlo : log 2 < a*t) : (t+d)/t ≤ slope a b d t := by
  have hx (s : ℝ) : HasDerivAt (fun u => X u t) (t*cosh (s*t-log 2)) s := by
    simpa [X,mul_comm,Function.comp_def] using (Real.hasDerivAt_sinh (s*t-log 2)).comp s
      (((hasDerivAt_id s).mul_const t).sub_const (log 2))
  have hy (s : ℝ) : HasDerivAt (fun u => Y u d t) ((t+d)*cosh (s*(t+d)-log 2)) s := by
    simpa [Y,mul_comm,Function.comp_def] using (Real.hasDerivAt_sinh (s*(t+d)-log 2)).comp s
      (((hasDerivAt_id s).mul_const (t+d)).sub_const (log 2))
  obtain ⟨s,hs,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun s => X s t)
    (fun s => t*cosh (s*t-log 2)) hab (fun s _ => (hx s).continuousAt.continuousWithinAt)
    (fun s _ => hx s) (fun s => Y s d t) (fun s => (t+d)*cosh (s*(t+d)-log 2))
    (fun s _ => (hy s).continuousAt.continuousWithinAt) (fun s _ => hy s)
  have hxpos : 0 < s*t-log 2 := sub_pos.mpr (hlo.trans (mul_lt_mul_of_pos_right hs.1 ht))
  have hypos : s*t-log 2 ≤ s*(t+d)-log 2 := by
    nlinarith only [mul_pos (ha.trans hs.1) hd]
  have hc : cosh (s*t-log 2) ≤ cosh (s*(t+d)-log 2) := Real.cosh_le_cosh.mpr (by
    rw [abs_of_pos hxpos,abs_of_nonneg (hxpos.le.trans hypos)]
    exact hypos)
  have hY := mul_le_mul_of_nonneg_left hc (add_nonneg ht.le hd.le)
  have hg := gap_pos hab ht
  have hcosh : 0 < cosh (s*t-log 2) := Real.cosh_pos _
  apply (le_div_iff₀ hg).mpr
  have h₀ : (t+d)*gap a b t ≤ (Y b d t-Y a d t)*t := by
    have h' := mul_le_mul_of_nonneg_left hY hg.le
    have he' : (Y b d t-Y a d t)*(t*cosh (s*t-log 2)) =
        gap a b t*((t+d)*cosh (s*(t+d)-log 2)) := he
    apply le_of_mul_le_mul_right ?_ hcosh
    calc
      (t+d)*gap a b t*cosh (s*t-log 2) =
          gap a b t*((t+d)*cosh (s*t-log 2)) := by ring
      _ ≤ gap a b t*((t+d)*cosh (s*(t+d)-log 2)) := h'
      _ = (Y b d t-Y a d t)*t*cosh (s*t-log 2) := by rw [← he']; ring
  apply le_of_mul_le_mul_right ?_ ht
  have he'' : ((t+d)/t)*gap a b t*t = (t+d)*gap a b t := by field_simp [ht.ne']
  rw [he'']
  exact h₀

private theorem sinh_band : sinh (log 3-log 2) = 5/12 := by
  rw [← Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
    Real.sinh_log (by norm_num : 0 < (3:ℝ)/2)]
  norm_num

private theorem cosh_growth {l u : ℝ} (hlu : l < u) (hub : u < log 3-log 2) :
    cosh u-cosh l ≤ (5/12)*(u-l) := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope cosh sinh hlu
    Real.continuous_cosh.continuousOn (fun x _ => Real.hasDerivAt_cosh x)
  have hc' := Real.sinh_strictMono (hc.2.trans hub)
  rw [sinh_band,he] at hc'
  exact ((div_lt_iff₀ (sub_pos.mpr hlu)).mp hc').le

private theorem tangent_lt_secant_scale {s d t : ℝ} (hs : 0 < s) (hd : 0 < d) (ht : 0 < t)
    (hhi : s*(t+d) < log 3) :
    cosh (s*(t+d)-log 2) < ((t+d)/t)*cosh (s*t-log 2) := by
  have hpos := mul_pos hs hd
  have harg : s*t-log 2 < s*(t+d)-log 2 := by nlinarith only [hpos]
  have hC := cosh_growth harg (sub_lt_sub_right hhi _)
  have hlog : log (3:ℝ) < 12/5 := by linarith only [Real.log_three_lt_d9]
  have hst : s*t < 12/5 := by nlinarith only [hhi,hlog,hpos]
  have hdt : (5/12)*s*d < d/t := by
    apply (lt_div_iff₀ ht).mpr
    nlinarith only [mul_lt_mul_of_pos_right hst hd]
  have hx1 := Real.one_le_cosh (s*t-log 2)
  have hextra := mul_le_mul_of_nonneg_left hx1 (div_nonneg hd.le ht.le)
  have he : ((t+d)/t)*cosh (s*t-log 2) =
      cosh (s*t-log 2)+(d/t)*cosh (s*t-log 2) := by
    rw [add_div, div_self ht.ne', add_mul, one_mul]
  rw [he]
  nlinarith only [hC,hdt,hextra]

/-- The diagonal chord has strictly negative offset derivative at a bracketed abscissa. -/
public theorem derivative_neg {a b d t x : ℝ} (ha : 0 < a) (hab : a < b)
    (hd : 0 < d) (ht : 0 < t) (hlo : log 2 < a*t) (hhi : b*(t+d) < log 3)
    (hxa : sinh (a*t-log 2) < x) (hxb : x < sinh (b*t-log 2)) :
    let read := fun v => chordHeight a b d x v
    deriv read t < 0 := by
  have hg := gap_pos hab ht
  have hs := secant_slope_bound hab ht hd ha hlo
  have hsl (s : ℝ) (hs0 : 0 < s) (hsb : s ≤ b) :
      ydot s d t-slope a b d t*xdot s t < 0 := by
    have hswin := (mul_le_mul_of_nonneg_right hsb (add_nonneg ht.le hd.le)).trans_lt hhi
    have htan := tangent_lt_secant_scale hs0 hd ht hswin
    have hcosh := Real.cosh_pos (s*t-log 2)
    have hcmp := htan.trans_le (mul_le_mul_of_nonneg_right hs hcosh.le)
    unfold xdot ydot
    have h := mul_lt_mul_of_pos_left hcmp hs0
    nlinarith only [h]
  change deriv (chordHeight a b d x) t < 0
  rw [(chord_deriv (x := x) hg.ne').deriv]
  have hal : 0 < alpha a b x t := div_pos (sub_pos.mpr hxb) hg
  have har : 0 < 1-alpha a b x t := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ hg).mpr (by
      unfold gap X at *
      linarith only [hxa])
  exact add_neg (mul_neg_of_pos_of_neg hal (hsl a ha hab.le))
    (mul_neg_of_pos_of_neg har (hsl b (ha.trans hab) le_rfl))

end

end D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
