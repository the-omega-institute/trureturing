/- GID: D5/S3/Geometry/ProbabilityTransport/FirstPrimeChordMonotonicity
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FirstPrimeChordMonotonicity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-active chord descends with offset inside the strict first-prime window. -/

module

import all D5.S3.Geometry.ProbabilityTransport.ClockReadoutBox
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Hull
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

private theorem sinh_div_cosh_mono {u v : ℝ} (huv : u ≤ v) :
    sinh u / cosh u ≤ sinh v / cosh v := by
  apply (div_le_div_iff₀ (cosh_pos u) (cosh_pos v)).2
  have h := sinh_nonneg_iff.mpr (sub_nonneg.mpr huv)
  rw [sinh_sub] at h
  linarith only [h]

private theorem positive_cosh_ratio_mono {u v a b : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    cosh (u+a)/cosh u ≤ cosh (v+b)/cosh v := by
  have formula (x y : ℝ) : cosh (x+y)/cosh x = cosh y + sinh x/cosh x*sinh y := by
    rw [cosh_add]
    field_simp [(cosh_pos x).ne']
  rw [formula, formula]
  have hc := cosh_le_cosh.mpr
    (show |a| ≤ |b| by simpa [abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)] using hab)
  exact add_le_add hc (mul_le_mul (sinh_div_cosh_mono huv) (sinh_strictMono.monotone hab)
    (sinh_nonneg_iff.mpr ha) (div_nonneg (sinh_nonneg_iff.mpr (hu.trans huv)) (cosh_pos v).le))

private theorem rate_tangent_mono {t d r s : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hr : 0 ≤ r) (hlo : log 2 ≤ r*t) (hrs : r ≤ s) :
    ((t+d)*cosh (r*(t+d)-log 2))/(t*cosh (r*t-log 2)) ≤
      ((t+d)*cosh (s*(t+d)-log 2))/(t*cosh (s*t-log 2)) := by
  have hr' : r*(t+d)-log 2 = (r*t-log 2)+r*d := by ring
  have hs' : s*(t+d)-log 2 = (s*t-log 2)+s*d := by ring
  have h := positive_cosh_ratio_mono (sub_nonneg.mpr hlo : 0 ≤ r*t-log 2)
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hrs ht.le) _)
    (mul_nonneg hr hd.le) (mul_le_mul_of_nonneg_right hrs hd.le)
  rw [hr', hs']
  simpa only [mul_div_mul_comm] using
    mul_le_mul_of_nonneg_left h (div_nonneg (add_nonneg ht.le hd.le) ht.le)

private theorem rate_secant_ratio {r s d t : ℝ} (hrs : r < s) (ht : 0 < t) :
    ∃ m ∈ Ioo r s,
    (Y s d t-Y r d t)/(X s t-X r t) =
      ((t+d)*cosh (m*(t+d)-log 2))/(t*cosh (m*t-log 2)) := by
  have hx (v : ℝ) : HasDerivAt (fun z => X z t) (t*cosh (v*t-log 2)) v := by
    simpa [X, mul_comm, Function.comp_def] using
      (Real.hasDerivAt_sinh (v*t-log 2)).comp v
        (((hasDerivAt_id v).mul_const t).sub_const (log 2))
  have hy (v : ℝ) : HasDerivAt (fun z => Y z d t)
      ((t+d)*cosh (v*(t+d)-log 2)) v := by
    simpa [Y, mul_comm, Function.comp_def] using
      (Real.hasDerivAt_sinh (v*(t+d)-log 2)).comp v
        (((hasDerivAt_id v).mul_const (t+d)).sub_const (log 2))
  obtain ⟨m, hm, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun z => X z t)
    (fun v => t*cosh (v*t-log 2)) hrs (fun z _ => (hx z).continuousAt.continuousWithinAt)
    (fun z _ => hx z) (fun z => Y z d t) (fun v => (t+d)*cosh (v*(t+d)-log 2))
    (fun z _ => (hy z).continuousAt.continuousWithinAt) (fun z _ => hy z)
  exact ⟨m, hm, (div_eq_div_iff (show X s t-X r t ≠ 0 from (gap_pos hrs ht).ne')
    (mul_pos ht (cosh_pos _)).ne').2 (by simpa only [mul_comm] using he)⟩

private theorem rate_below_chord {a b s d t : ℝ} (hab : a < b) (ha : 0 < a)
    (ht : 0 < t) (hd : 0 < d) (hlo : log 2 < a*t) (hs : s ∈ Icc a b) :
    Y s d t ≤ Y b d t+((Y b d t-Y a d t)/(X b t-X a t))*(X s t-X b t) := by
  obtain rfl | has := hs.1.eq_or_lt
  · have hg : X b t-X a t ≠ 0 := (gap_pos hab ht).ne'
    have he : (X a t-X b t)/(X b t-X a t) = -1 := by
      rw [show X a t-X b t = -(X b t-X a t) by ring, neg_div, div_self hg]
    rw [div_mul_eq_mul_div, mul_div_assoc, he]
    linarith only []
  obtain rfl | hsb := hs.2.eq_or_lt
  · simp
  obtain ⟨r, hr, hsr⟩ := rate_secant_ratio (d := d) has ht
  obtain ⟨q, hq, hsq⟩ := rate_secant_ratio (d := d) hsb ht
  have hmono := rate_tangent_mono ht hd (ha.trans hr.1).le
    (hlo.trans (mul_lt_mul_of_pos_right hr.1 ht)).le (hr.2.trans hq.1).le
  rw [← hsr, ← hsq] at hmono
  have hg : 0 < X b t-X a t := gap_pos hab ht
  have hs₁ : 0 < X s t-X a t := gap_pos has ht
  have hs₂ : 0 < X b t-X s t := gap_pos hsb ht
  have hcross := (div_le_div_iff₀ hs₁ hs₂).1 hmono
  have hline : (Y s d t-Y b d t)*(X b t-X a t) ≤
      (Y b d t-Y a d t)*(X s t-X b t) := by linarith only [hcross]
  have hq := (le_div_iff₀ hg).2 hline
  rw [div_mul_eq_mul_div]
  linarith only [hq]


private theorem rate_scale_le {r s d t : ℝ} (hrs : r < s)
    (ht : 0 < t) (hd : 0 < d) (hr : 0 < r) (hlo : log 2 ≤ r*t) :
    (t+d)/t ≤ (Y s d t-Y r d t)/(X s t-X r t) := by
  obtain ⟨m, hm, he⟩ := rate_secant_ratio (d := d) hrs ht
  rw [he]
  have h₀ : 0 ≤ m*t-log 2 := sub_nonneg.mpr (hlo.trans (mul_le_mul_of_nonneg_right hm.1.le ht.le))
  have h₁ : m*t-log 2 ≤ m*(t+d)-log 2 := by
    nlinarith only [mul_pos (hr.trans hm.1) hd]
  have hc : cosh (m*t-log 2) ≤ cosh (m*(t+d)-log 2) := cosh_le_cosh.mpr
    (by simpa [abs_of_nonneg h₀, abs_of_nonneg (h₀.trans h₁)] using h₁)
  apply (div_le_div_iff₀ ht (mul_pos ht (cosh_pos _))).2
  calc
    (t+d)*(t*cosh (m*t-log 2)) = ((t+d)*t)*cosh (m*t-log 2) := by ring
    _ ≤ ((t+d)*t)*cosh (m*(t+d)-log 2) := mul_le_mul_of_nonneg_left hc
      (mul_nonneg (add_nonneg ht.le hd.le) ht.le)
    _ = (t+d)*cosh (m*(t+d)-log 2)*t := by ring

private theorem ray_scale_le {b d t : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hlo : log 2 < b*t) :
    (t+d)/t ≤ Y b d t/X b t := by
  let r := log 2/t
  have hr : 0 < r := div_pos (log_pos (by norm_num)) ht
  have hrb : r < b := (div_lt_iff₀ ht).2 hlo
  have hre : r*t = log 2 := div_mul_cancel₀ _ ht.ne'
  have hXr : X r t = 0 := by simp [X, hre]
  have hYr : 0 ≤ Y r d t := by
    unfold Y
    exact sinh_nonneg_iff.mpr (by nlinarith only [hre, mul_pos hr hd])
  have h := rate_scale_le hrb ht hd hr hre.ge
  rw [hXr, sub_zero] at h
  have hbX : 0 < X b t := by
    unfold X
    exact sinh_pos_iff.mpr (sub_pos.mpr hlo)
  exact h.trans ((div_le_div_iff_of_pos_right hbX).2 (sub_le_self _ hYr))

private theorem time_below_left {s d t₀ t₁ m : ℝ} (hs : 0 < s) (hd : 0 < d)
    (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁) (hhi : s*(t₁+d)<log 3)
    (hm : (t₀+d)/t₀ ≤ m) :
    ∀ t ∈ Icc t₀ t₁, Y s d t-m*X s t ≤ Y s d t₀-m*X s t₀ := by
  have hderiv (v : ℝ) : HasDerivAt (fun u => Y s d u-m*X s u)
      (ydot s d v-m*xdot s v) v :=
    (y_deriv s d v).sub ((x_deriv s v).const_mul m)
  have anti : AntitoneOn (fun u => Y s d u-m*X s u) (Icc t₀ t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun v _ => (hderiv v).continuousAt.continuousWithinAt)
      (fun v _ => (hderiv v).differentiableAt.differentiableWithinAt)
    intro v hv
    have hv' := interior_subset hv
    have hvpos : 0 < v := ht₀.trans_le hv'.1
    have hvhi : s*(v+d) < log 3 := (mul_le_mul_of_nonneg_left
      (add_le_add_left hv'.2 d) hs.le).trans_lt hhi
    have hvquot : (v+d)/v ≤ (t₀+d)/t₀ := by
      apply (div_le_div_iff₀ hvpos ht₀).2
      nlinarith only [mul_le_mul_of_nonneg_left hv'.1 hd.le]
    have htan := tangent_lt_secant_scale hs hd hvpos hvhi
    have h := htan.trans_le (mul_le_mul_of_nonneg_right (hvquot.trans hm) (cosh_pos _).le)
    rw [(hderiv v).deriv]
    unfold ydot xdot
    have hmul := mul_lt_mul_of_pos_left h hs
    nlinarith only [hmul]
  intro t ht
  exact anti ⟨le_rfl,h01⟩ ht ht.1


/-- The two normalized readouts at rate s and common clock time t. -/
public def response (s d t : ℝ) : ℝ × ℝ := (X s t, Y s d t)

/-- All paired responses over the closed window, including the dormant vertex. -/
public def sweptVertices (rates : Set ℝ) (d t₀ t₁ : ℝ) : Set (ℝ × ℝ) :=
  insert 0 { p | ∃ s ∈ rates, ∃ t ∈ Icc t₀ t₁, p = response s d t }

/-- The dormant and extreme-rate vertices at the left endpoint. -/
public def startVertices (a b d t₀ : ℝ) : Set (ℝ × ℝ) :=
  {0, response a d t₀, response b d t₀}

/-- The upper support line through the fast vertex at the left endpoint. -/
@[expose] public def upperSupport (a b d t₀ x : ℝ) : ℝ :=
  let A := response a d t₀
  let B := response b d t₀
  B.2 + min ((B.2-A.2)/(B.1-A.1)) (B.2/B.1)*(x-B.1)

/-- The starting vertices attain the upper boundary of the swept convex hull
on the closed initial bracket, with one affine support on the whole sweep. -/
public theorem upper_boundary {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hab : a < b) (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a*t₀) (hhi : b*(t₁+d)<log 3)
    (haS : a ∈ rates) (hbS : b ∈ rates) (hS : rates ⊆ Icc a b) :
    let A := response a d t₀
    let B := response b d t₀
    let C := fun x : ℝ => B.2 + (B.2-A.2)/(B.1-A.1)*(x-B.1)
    let R := fun x : ℝ => B.2/B.1*x
    let L := upperSupport a b d t₀
    let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
    let T := convexHull ℝ (startVertices a b d t₀)
    T ⊆ K ∧ 0 ≤ L 0 ∧ (∀ p ∈ K, p.2 ≤ L p.1) ∧
      ∀ x ∈ Icc A.1 B.1, L x = max (C x) (R x) ∧ (x,L x) ∈ T := by
  have ha : 0 < a := pos_of_mul_pos_left ((Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans hlo) ht₀.le
  let A := response a d t₀
  let B := response b d t₀
  let c := (B.2-A.2)/(B.1-A.1)
  let r := B.2/B.1
  let m := min c r
  let L := fun x : ℝ => B.2 + m*(x-B.1)
  let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
  let T := convexHull ℝ (startVertices a b d t₀)
  have hAB : 0 < B.1-A.1 := gap_pos hab ht₀
  have hXpos : 0 < A.1 := sinh_pos_iff.mpr (sub_pos.mpr hlo)
  have hXb : 0 < B.1 := by linarith only [hAB,hXpos]
  have hbwin : log 2 < b*t₀ := hlo.trans (mul_lt_mul_of_pos_right hab ht₀)
  have hrB : r*B.1 = B.2 := div_mul_cancel₀ _ hXb.ne'
  have hm : (t₀+d)/t₀ ≤ m :=
    le_min (rate_scale_le hab ht₀ hd ha hlo.le) (ray_scale_le ht₀ hd hbwin)
  have hzero : 0 ≤ L 0 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right c r) hXb.le
    dsimp [L,m]
    change min c r * B.1 ≤ r * B.1 at h
    linarith only [h,hrB]
  have hstarts : T ⊆ K := by
    apply convexHull_mono
    intro p hp
    simp only [startVertices, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_insert 0 _
    · exact mem_insert_of_mem _ ⟨a, haS, t₀, ⟨le_rfl,h01⟩, rfl⟩
    · exact mem_insert_of_mem _ ⟨b, hbS, t₀, ⟨le_rfl,h01⟩, rfl⟩
  have hvertices : ∀ p ∈ sweptVertices rates d t₀ t₁, p.2 ≤ L p.1 := by
    intro p hp
    rcases hp with rfl | ⟨s, hs, t, ht, rfl⟩
    · exact hzero
    have hs' := hS hs
    have hspos : 0 < s := ha.trans_le hs'.1
    have hswin : s*(t₁+d) < log 3 :=
      (mul_le_mul_of_nonneg_right hs'.2 (add_nonneg (ht₀.le.trans h01) hd.le)).trans_lt hhi
    have hleft : X s t₀ ≤ B.1 := sinh_strictMono.monotone
      (sub_le_sub_right (mul_le_mul_of_nonneg_right hs'.2 ht₀.le) _)
    have hchord := rate_below_chord hab ha ht₀ hd hlo hs'
    have hcmp : c*(X s t₀-B.1) ≤ m*(X s t₀-B.1) :=
      mul_le_mul_of_nonpos_right (min_le_left c r) (sub_nonpos.mpr hleft)
    have hend := time_below_left hspos hd ht₀ h01 hswin hm t ht
    change Y s d t ≤ B.2+m*(X s t-B.1)
    change Y s d t₀ ≤ B.2+c*(X s t₀-B.1) at hchord
    linarith only [hchord,hcmp,hend]
  have hhalf : Convex ℝ {p : ℝ×ℝ | p.2 ≤ L p.1} := by
    have linear : IsLinearMap ℝ (fun p : ℝ×ℝ => p.2 - m*p.1) := by
      constructor
      · intro p q
        simp only [Prod.fst_add, Prod.snd_add]
        ring
      · intro u p
        change u*p.2-m*(u*p.1) = u*(p.2-m*p.1)
        ring
    convert convex_halfSpace_le linear (B.2-m*B.1) using 1
    ext p
    simp only [mem_ofPred_eq,L]
    constructor <;> intro h <;> linarith only [h]
  have hupper : ∀ p ∈ K, p.2 ≤ L p.1 :=
    fun p hp => convexHull_min hvertices hhalf hp
  refine ⟨hstarts, hzero, hupper, ?_⟩
  intro x hx
  change L x = max (B.2+c*(x-B.1)) (r*x) ∧ (x,L x) ∈ T
  have hABr : B.2+r*(x-B.1) = r*x := by linarith only [hrB]
  have haT : A ∈ startVertices a b d t₀ := by simp [startVertices,A]
  have hbT : B ∈ startVertices a b d t₀ := by simp [startVertices,B]
  by_cases hcr : c ≤ r
  · have hm' : m = c := min_eq_left hcr
    have heq : L x = B.2+c*(x-B.1) := by simp only [L,hm']
    have hcmp := mul_le_mul_of_nonpos_right hcr (sub_nonpos.mpr hx.2)
    have hmax : r*x ≤ B.2+c*(x-B.1) := by linarith only [hcmp,hABr]
    refine ⟨heq.trans (max_eq_left hmax).symm, ?_⟩
    let θ := (x-A.1)/(B.1-A.1)
    have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) hAB.le,
      (div_le_iff₀ hAB).2 (by linarith only [hx.2])⟩
    have hseg := segment_subset_convexHull (𝕜 := ℝ) haT hbT (lineMap_mem_segment ℝ A B hθ)
    have hxθ : θ*(B.1-A.1) = x-A.1 := div_mul_cancel₀ _ hAB.ne'
    have hyθ : c*(B.1-A.1) = B.2-A.2 := div_mul_cancel₀ _ hAB.ne'
    have hw : AffineMap.lineMap A B θ = (x,L x) := by
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1-θ)*A.1+θ*B.1 = x
        linarith only [hxθ]
      · change (1-θ)*A.2+θ*B.2 = L x
        rw [heq]
        have he : B.2 + c*(x-B.1) = (1-θ)*A.2+θ*B.2 := by
          rw [show x-B.1 = (θ-1)*(B.1-A.1) by linarith only [hxθ]]
          rw [show c*((θ-1)*(B.1-A.1)) = (θ-1)*(c*(B.1-A.1)) by ring, hyθ]
          ring
        linarith only [he]
    exact hw ▸ hseg
  · have hrc : r ≤ c := le_of_not_ge hcr
    have heq : L x = r*x := by simpa only [L, show m = r from min_eq_right hrc] using hABr
    have hcmp := mul_le_mul_of_nonpos_right hrc (sub_nonpos.mpr hx.2)
    have hmax : B.2+c*(x-B.1) ≤ r*x := by linarith only [hcmp,hABr]
    refine ⟨heq.trans (max_eq_right hmax).symm, ?_⟩
    let θ := x/B.1
    have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg (hXpos.le.trans hx.1) hXb.le,
      (div_le_iff₀ hXb).2 (by simpa using hx.2)⟩
    have h0T : (0 : ℝ×ℝ) ∈ startVertices a b d t₀ := mem_insert 0 _
    have hseg := segment_subset_convexHull (𝕜 := ℝ) h0T hbT
      (lineMap_mem_segment ℝ (0 : ℝ×ℝ) B hθ)
    have hxθ : θ*B.1 = x := div_mul_cancel₀ _ hXb.ne'
    have hw : AffineMap.lineMap (0 : ℝ×ℝ) B θ = (x,L x) := by
      rw [AffineMap.lineMap_apply_module]
      apply Prod.ext
      · change (1-θ)*0+θ*B.1 = x
        linarith only [hxθ]
      · change (1-θ)*0+θ*B.2 = L x
        rw [heq]
        dsimp [θ,r]
        ring
    exact hw ▸ hseg

private theorem cosh_band : cosh (log 3 - log 2) = 13 / 12 := by
  rw [← Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
    Real.cosh_log (by norm_num : 0 < (3 : ℝ) / 2)]
  norm_num

private theorem x_pos {s t : ℝ} (h : log 2 < s * t) : 0 < X s t :=
  sinh_pos_iff.mpr (sub_pos.mpr h)

private theorem rate_ray_antitone {a b d t : ℝ} (ht : 0 < t) (hd : 0 < d)
    (hlo : log 2 < a * t) (hhi : b * (t + d) ≤ log 3) :
    StrictAntiOn (fun s => Y s d t / X s t) (Icc a b) := by
  have hDeriv (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun r => Y r d t / X r t)
        (((t + d) * cosh (s * (t + d) - log 2) * X s t -
          Y s d t * (t * cosh (s * t - log 2))) / X s t ^ 2) s := by
    have hx : HasDerivAt (fun r => X r t) (t * cosh (s * t - log 2)) s := by
      simpa [X, mul_comm, Function.comp_def] using (hasDerivAt_sinh (s * t - log 2)).comp s
        (((hasDerivAt_id s).mul_const t).sub_const (log 2))
    have hy : HasDerivAt (fun r => Y r d t)
        ((t + d) * cosh (s * (t + d) - log 2)) s := by
      simpa [Y, mul_comm, Function.comp_def] using
        (hasDerivAt_sinh (s * (t + d) - log 2)).comp s
          (((hasDerivAt_id s).mul_const (t + d)).sub_const (log 2))
    exact hy.div hx (x_pos (hlo.trans_le (mul_le_mul_of_nonneg_right hs.1 ht.le))).ne'
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt)
  intro s hs
  have hs' := interior_subset hs
  have hlow := hlo.trans_le (mul_le_mul_of_nonneg_right hs'.1 ht.le)
  have hhigh := (mul_le_mul_of_nonneg_right hs'.2 (add_nonneg ht.le hd.le)).trans hhi
  have hspos : 0 < s := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlow) ht.le
  let u := s * t - log 2
  let v := s * (t + d) - log 2
  have huv : v - u = s * d := by dsimp [u, v]; ring
  have hu : 0 < u := sub_pos.mpr hlow
  have hdu : u ≤ v := by linarith only [huv, mul_pos hspos hd]
  have hv : v ≤ log 3 - log 2 := sub_le_sub_right hhigh _
  have hcosh : cosh v ≤ 13 / 12 := by
    rw [← cosh_band]
    exact cosh_le_cosh.mpr
      (by simpa [abs_of_nonneg (hu.le.trans hdu), abs_of_nonneg ((hu.le.trans hdu).trans hv)] using hv)
  have hsinh : sinh u ≤ 5 / 12 := by
    rw [← sinh_band]
    exact sinh_strictMono.monotone (hdu.trans hv)
  have hprod : cosh v * sinh u ≤ 65 / 144 := by
    calc
      cosh v * sinh u ≤ (13 / 12) * (5 / 12) :=
        mul_le_mul hcosh hsinh (sinh_nonneg_iff.mpr hu.le) (by norm_num)
      _ = _ := by norm_num
  have hlog : (65 : ℝ) / 144 < log 2 := by linarith only [log_two_gt_d9]
  have hct := mul_lt_mul_of_pos_left (hprod.trans_lt (hlog.trans hlow)) hd
  have hst := mul_le_mul_of_nonneg_left
    (self_le_sinh_iff.mpr (mul_nonneg hspos.le hd.le)) ht.le
  have hsub : sinh v * cosh u - cosh v * sinh u = sinh (s * d) := by
    rw [← sinh_sub, huv]
  rw [(hDeriv s hs').deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos (x_pos hlow))
  change (t + d) * cosh v * sinh u - sinh v * (t * cosh u) < 0
  calc
    _ = d * (cosh v * sinh u) - t * sinh (s * d) := by rw [← hsub]; ring
    _ < 0 := by nlinarith only [hct, hst]

/-- The ray through zero and the fastest final response. -/
@[expose] public def lowerRay (b d t x : ℝ) : ℝ :=
  let F := response b d t
  F.2 / F.1 * x

/-- The fastest final response attains the swept lower boundary across the horizontal projection. -/
public theorem lower_boundary {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a * t₀) (hhi : b * (t₁ + d) ≤ log 3)
    (hbS : b ∈ rates) (hS : rates ⊆ Icc a b) :
    let F := response b d t₁
    let L := lowerRay b d t₁
    let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
    0 < F.1 ∧
      (∀ p ∈ K, p.1 ∈ Icc 0 F.1 ∧ L p.1 ≤ p.2) ∧
      ∀ x ∈ Icc 0 F.1, (x, L x) ∈ segment ℝ 0 F ∧ (x, L x) ∈ K := by
  have ha : 0 < a := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlo) ht₀.le
  have ht₁ : 0 < t₁ := ht₀.trans_le h01
  have hab' : a ≤ b := (hS hbS).1
  have halo : log 2 < a * t₁ := hlo.trans_le (mul_le_mul_of_nonneg_left h01 ha.le)
  let F := response b d t₁
  let m := F.2 / F.1
  let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
  have hF : 0 < F.1 := x_pos (halo.trans_le (mul_le_mul_of_nonneg_right hab' ht₁.le))
  have hvertices : ∀ p ∈ sweptVertices rates d t₀ t₁,
      p.1 ∈ Icc 0 F.1 ∧ m * p.1 ≤ p.2 := by
    intro p hp
    rcases hp with rfl | ⟨s, hs, t, ht, rfl⟩
    · exact ⟨⟨le_rfl, hF.le⟩, by simp⟩
    have hs' := hS hs
    have hspos := ha.trans_le hs'.1
    have hloₛ := hlo.trans_le (mul_le_mul_of_nonneg_right hs'.1 ht₀.le)
    have hloₜ := hloₛ.trans_le (mul_le_mul_of_nonneg_left ht.1 hspos.le)
    have hx := x_pos hloₜ
    have hXle : X s t ≤ F.1 := sinh_strictMono.monotone (sub_le_sub_right
      ((mul_le_mul_of_nonneg_left ht.2 hspos.le).trans
        (mul_le_mul_of_nonneg_right hs'.2 ht₁.le)) _)
    have hlo₁ := hloₜ.trans_le (mul_le_mul_of_nonneg_left ht.2 hspos.le)
    have hshift (v : ℝ) : s * v - log 2 + s * d = s * (v + d) - log 2 := by ring
    have htanti : Y s d t₁ / X s t₁ ≤ Y s d t / X s t := by
      have h := ClockReadoutBox.slope_anti (s * d) (mul_pos hspos hd)
        (show s * t - log 2 ∈ Ioi 0 from sub_pos.mpr hloₜ)
        (show s * t₁ - log 2 ∈ Ioi 0 from sub_pos.mpr hlo₁)
        (sub_le_sub_right (mul_le_mul_of_nonneg_left ht.2 hspos.le) _)
      simpa only [ClockReadoutBox.responseRatio, hshift, X, Y] using h
    have hsanti := (rate_ray_antitone ht₁ hd halo hhi).antitoneOn hs' ⟨hab', le_rfl⟩ hs'.2
    exact ⟨⟨hx.le, hXle⟩, (le_div_iff₀ hx).mp (hsanti.trans htanti)⟩
  have hf : IsLinearMap ℝ (fun p : ℝ × ℝ => p.1) :=
    (LinearMap.fst ℝ ℝ ℝ).isLinear
  have hg : IsLinearMap ℝ (fun p : ℝ × ℝ => p.2 - m * p.1) := by
    constructor
    · intro p q
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro u p
      change u * p.2 - m * (u * p.1) = u * (p.2 - m * p.1)
      ring
  have hhalf : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Icc 0 F.1 ∧ m * p.1 ≤ p.2} := by
    convert ((convex_halfSpace_ge hf 0).inter (convex_halfSpace_le hf F.1)).inter
      (convex_halfSpace_ge hg 0) using 1
    ext p
    simp [sub_nonneg]
  refine ⟨hF, fun p hp => convexHull_min hvertices hhalf hp, ?_⟩
  have h0 : (0 : ℝ × ℝ) ∈ sweptVertices rates d t₀ t₁ := mem_insert 0 _
  have hFmem : F ∈ sweptVertices rates d t₀ t₁ :=
    mem_insert_of_mem _ ⟨b, hbS, t₁, ⟨h01, le_rfl⟩, rfl⟩
  have hsegK : segment ℝ (0 : ℝ × ℝ) F ⊆ K := segment_subset_convexHull h0 hFmem
  intro x hx
  let θ := x / F.1
  have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg hx.1 hF.le, (div_le_iff₀ hF).2 (by simpa using hx.2)⟩
  have hθx : θ * F.1 = x := div_mul_cancel₀ _ hF.ne'
  have hw : AffineMap.lineMap (0 : ℝ × ℝ) F θ = (x, m * x) := by
    rw [AffineMap.lineMap_apply_module]
    apply Prod.ext
    · change (1 - θ) * 0 + θ * F.1 = x
      simpa using hθx
    · change (1 - θ) * 0 + θ * F.2 = m * x
      simp only [mul_zero, zero_add, θ, m]
      ring
  have hxseg := hw ▸ lineMap_mem_segment ℝ (0 : ℝ × ℝ) F hθ
  exact ⟨hxseg, hsegK hxseg⟩

end

end D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
