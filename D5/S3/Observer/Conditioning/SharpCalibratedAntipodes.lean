/- GID: D5/S3/Observer/Conditioning/SharpCalibratedAntipodes
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SharpCalibratedAntipodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two calibrated throat-response gaps attain their joint minimum at exactly two points of the projective half-angle chart of the quadrupled physical direction. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.SharpCalibratedAntipodes

/-- The calibrated label difference in homogeneous coordinates for the half-angle of 4θ.  Coordinates are homogeneous throughout this definition. -/
def response (u v : ℝ) : ℝ := |120*u*v|/(225*u^2+289*v^2)

/-- The larger gap for two fixed settings on the chart t = tan(2θ), including infinity. -/
def paired (p : Option ℝ) : ℝ := match p with
  | some t => max (response 1 t) (response (7-24*t) (7*t+24))
  | none => max (response 0 1) (response (-24) 7)

private def threshold : ℝ := 140 / Real.sqrt 4581161

private theorem threshold_pos : 0<threshold := by unfold threshold; positivity

private theorem threshold_sq : threshold^2 = 19600/4581161 := by
  rw [threshold, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem test {a b : ℝ} (hb : 0<b) :
    threshold ≤ |a|/b ↔ 0≤4581161*a^2-19600*b^2 := by
  rw [le_div_iff₀ hb, ← sq_le_sq₀ (mul_nonneg threshold_pos.le hb.le) (abs_nonneg a),
    mul_pow,threshold_sq,sq_abs]
  constructor <;> intro h <;> linarith

private def q (t : ℝ) : ℝ := 2023*t^2+12336*t-1575
private def r (t : ℝ) : ℝ := 2023*t^2-12336*t-1575
private def w (t : ℝ) : ℝ := 2880521*t^2+5292144*t-3160521


private theorem strict_residual (t : ℝ) (hn : q t ≠ 0) :
    0 < -q t*r t ∨ 0 < q t*w t := by
  by_cases ha : t≤ -3
  · have hr : 0<r t := by dsimp [r]; nlinarith only [ha,sq_nonneg t]
    have hw : 0<w t := by dsimp [w]; nlinarith only [ha,mul_nonneg_of_nonpos_of_nonpos (by linarith : t+3≤0) (by linarith : t≤0)]
    rcases lt_or_gt_of_ne hn with h | h
    · exact Or.inl (mul_pos (neg_pos.mpr h) hr)
    · exact Or.inr (mul_pos h hw)
  by_cases hb : t≤ -1/4
  · have hq : q t<0 := by dsimp [q]; nlinarith only [hb,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤t+3) (by linarith : t≤0)]
    have hr : 0<r t := by dsimp [r]; nlinarith only [hb,sq_nonneg t]
    exact Or.inl (mul_pos (neg_pos.mpr hq) hr)
  by_cases hc : t≤1/4
  · have t2 : t^2≤1/16 := by nlinarith only [mul_nonneg (by linarith : 0≤t+1/4) (by linarith : 0≤1/4-t)]
    by_cases ht : t≤0
    · have hq : q t<0 := by dsimp [q]; nlinarith only [ht,t2]
      have hw : w t<0 := by dsimp [w]; nlinarith only [ht,t2]
      exact Or.inr (mul_pos_of_neg_of_neg hq hw)
    · have hr : r t<0 := by dsimp [r]; nlinarith only [le_of_not_ge ht,t2]
      have hw : w t<0 := by dsimp [w]; nlinarith only [hc,t2]
      rcases lt_or_gt_of_ne hn with h | h
      · exact Or.inr (mul_pos_of_neg_of_neg h hw)
      · exact Or.inl (mul_pos_of_neg_of_neg (neg_neg_of_pos h) hr)
  by_cases hd : t≤2
  · have hq : 0<q t := by dsimp [q]; nlinarith only [le_of_not_ge hc,sq_nonneg t]
    have hr : r t<0 := by dsimp [r]; nlinarith only [le_of_not_ge hc,mul_nonneg (by linarith : 0≤t) (by linarith : 0≤2-t)]
    exact Or.inl (mul_pos_of_neg_of_neg (neg_neg_of_pos hq) hr)
  · have hq : 0<q t := by dsimp [q]; nlinarith only [le_of_not_ge hd,sq_nonneg t]
    have hw : 0<w t := by dsimp [w]; nlinarith only [le_of_not_ge hd,sq_nonneg t]
    exact Or.inr (mul_pos hq hw)

private theorem signs (t : ℝ) : 0≤ -q t*r t ∨ 0≤q t*w t := by
  by_cases zero : q t=0
  · simp [zero]
  · exact (strict_residual t zero).imp le_of_lt le_of_lt

private theorem denominator (t : ℝ) : 0<225*(7-24*t)^2 + 289*(7*t+24)^2 := by
  by_contra! h
  have h₁ : 7-24*t=0 := by nlinarith only [h,sq_nonneg (7-24*t),sq_nonneg (7*t+24)]
  have h₂ : 7*t+24=0 := by nlinarith only [h,sq_nonneg (7-24*t),sq_nonneg (7*t+24)]
  linarith

private theorem residuals (t : ℝ) :
    4581161*(120*1*t)^2-19600*(225*1^2+289*t^2)^2 = -400*q t*r t ∧
    4581161*(120*(7-24*t)*(7*t+24))^2-19600*(225*(7-24*t)^2+289*(7*t+24)^2)^2 = 250000*q t*w t := by
  constructor <;> dsimp [q,r,w] <;> ring

private theorem floor_at (p : Option ℝ) : threshold ≤ paired p := by
  cases p with
  | none =>
    apply le_trans _ (le_max_right _ _)
    apply (test (by norm_num : (0:ℝ)<225*(-24)^2+289*7^2)).mpr
    norm_num
  | some t =>
    obtain ⟨e,f⟩ := residuals t
    rcases signs t with h | h
    · apply le_trans _ (le_max_left _ _)
      apply (test (by positivity : 0<225*(1:ℝ)^2+289*t^2)).mpr
      rw [e]; linarith
    · apply le_trans _ (le_max_right _ _)
      apply (test (denominator t)).mpr
      rw [f]; linarith

private theorem upper_residual {a b : ℝ} (hb : 0 < b) :
    |a|/b ≤ threshold ↔ 4581161*a^2-19600*b^2 ≤ 0 := by
  rw [div_le_iff₀ hb, ← sq_le_sq₀ (abs_nonneg a) (mul_nonneg threshold_pos.le hb.le),
    mul_pow, threshold_sq, sq_abs]
  constructor <;> intro h <;> linarith

private theorem equality_polynomial (t : ℝ) : paired (some t) = threshold ↔ q t = 0 := by
  obtain ⟨e,f⟩ := residuals t
  have hd : 0 < (225*(1:ℝ)^2+289*t^2) := by positivity
  change max (|120*1*t|/(225*1^2+289*t^2))
    (|120*(7-24*t)*(7*t+24)|/(225*(7-24*t)^2+289*(7*t+24)^2)) = threshold ↔ q t = 0
  rw [le_antisymm_iff, max_le_iff, upper_residual hd, upper_residual (denominator t), e,f]
  constructor
  · rintro ⟨⟨hl,hr⟩,-⟩
    by_contra hn
    rcases strict_residual t hn with h | h
    · nlinarith only [h,hl]
    · nlinarith only [h,hr]
  · intro h
    refine ⟨⟨?_,?_⟩, floor_at (some t)⟩
    · simp [h]
    · simp [h]

private theorem finite_minimizers (t : ℝ) :
    paired (some t) = 140/Real.sqrt 4581161 ↔
      t = (-6168-3*Real.sqrt 4581161)/2023 ∨ t = (-6168+3*Real.sqrt 4581161)/2023 := by
  change paired (some t) = threshold ↔ _
  rw [equality_polynomial]
  let x := Real.sqrt 4581161
  have square : x^2 = 4581161 := Real.sq_sqrt (by norm_num)
  have factor : q t = 2023*(t-(-6168-3*x)/2023)*(t-(-6168+3*x)/2023) := by
    unfold q
    nlinarith only [square]
  rw [factor, mul_eq_zero, mul_eq_zero]
  simp [sub_eq_zero, x]


/-- A given observed value obeys the sharp lower bound and the exact equality criterion at p. -/
def classifiesMinimum (p : Option ℝ) (v : ℝ) : Prop :=
  140/Real.sqrt 4581161 ≤ v ∧ (v=140/Real.sqrt 4581161 ↔
      p=some ((-6168-3*Real.sqrt 4581161)/2023) ∨ p=some ((-6168+3*Real.sqrt 4581161)/2023))

/-- The lower bound and both minimizing chart points for the two fixed readouts. In the
angular realization t is tan(2θ), where θ is the physical line angle before the transverse action. -/
theorem sharp_pair_gap (p : Option ℝ) :
    classifiesMinimum p (paired p) := by
  refine ⟨floor_at p,?_⟩
  cases p with
  | some t => simpa only [Option.some.injEq] using finite_minimizers t
  | none =>
    have strict : threshold < response (-24) 7 := by
      rw [← sq_lt_sq₀ threshold_pos.le (by unfold response; positivity),threshold_sq]
      norm_num [response]
    have above : threshold < paired none := strict.trans_le (le_max_right _ _)
    constructor
    · intro h
      exact False.elim ((ne_of_gt above) h)
    · rintro (h|h) <;> cases h

end D5.S3.Observer.Conditioning.SharpCalibratedAntipodes
