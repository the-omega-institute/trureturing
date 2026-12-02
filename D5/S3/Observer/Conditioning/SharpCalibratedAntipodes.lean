/- GID: D5/S3/Observer/Conditioning/SharpCalibratedAntipodes
   generality: G
   mirror-B: D5/B/S3/Observer/Conditioning/SharpCalibratedAntipodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two calibrated antipodal throat gaps attain a sharp positive joint minimum on the whole half-angle projective chart. -/
import Mathlib.Tactic

noncomputable section
namespace D5.S3.Observer.Conditioning.SharpCalibratedAntipodes

/-- A transverse prime-five antipodal label difference in homogeneous half-angle coordinates. -/
def response (u v : ℝ) : ℝ := |120*u*v|/(225*u^2+289*v^2)

/-- The larger of the two measured absolute label differences, including the infinite chart point. -/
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

private theorem signs (t : ℝ) : 0≤ -q t*r t ∨ 0≤q t*w t := by
  by_cases ha : t≤ -3
  · have hr : 0≤r t := by dsimp [r]; nlinarith only [ha,sq_nonneg t]
    have hw : 0≤w t := by dsimp [w]; nlinarith only [ha,mul_nonneg_of_nonpos_of_nonpos (by linarith : t+3≤0) (by linarith : t≤0)]
    rcases le_total (q t) 0 with h | h
    · exact Or.inl (mul_nonneg (neg_nonneg.mpr h) hr)
    · exact Or.inr (mul_nonneg h hw)
  by_cases hb : t≤ -1/4
  · have hq : q t≤0 := by dsimp [q]; nlinarith only [hb,mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤t+3) (by linarith : t≤0)]
    have hr : 0≤r t := by dsimp [r]; nlinarith only [hb,sq_nonneg t]
    exact Or.inl (mul_nonneg (neg_nonneg.mpr hq) hr)
  by_cases hc : t≤1/4
  · have t2 : t^2≤1/16 := by nlinarith only [mul_nonneg (by linarith : 0≤t+1/4) (by linarith : 0≤1/4-t)]
    by_cases ht : t≤0
    · have hq : q t≤0 := by dsimp [q]; nlinarith only [ht,t2]
      have hw : w t≤0 := by dsimp [w]; nlinarith only [ht,t2]
      exact Or.inr (mul_nonneg_of_nonpos_of_nonpos hq hw)
    · have hr : r t≤0 := by dsimp [r]; nlinarith only [le_of_not_ge ht,t2]
      have hw : w t≤0 := by dsimp [w]; nlinarith only [hc,t2]
      rcases le_total (q t) 0 with h | h
      · exact Or.inr (mul_nonneg_of_nonpos_of_nonpos h hw)
      · exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h) hr)
  by_cases hd : t≤2
  · have hq : 0≤q t := by dsimp [q]; nlinarith only [le_of_not_ge hc,sq_nonneg t]
    have hr : r t≤0 := by dsimp [r]; nlinarith only [le_of_not_ge hc,mul_nonneg (by linarith : 0≤t) (by linarith : 0≤2-t)]
    exact Or.inl (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hq) hr)
  · have hq : 0≤q t := by dsimp [q]; nlinarith only [le_of_not_ge hd,sq_nonneg t]
    have hw : 0≤w t := by dsimp [w]; nlinarith only [le_of_not_ge hd,sq_nonneg t]
    exact Or.inr (mul_nonneg hq hw)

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

private theorem attained : ∃ t : ℝ, paired (some t)=threshold := by
  let R := Real.sqrt 4581161
  let t := (-6168+3*R)/2023
  have sr : R^2=4581161 := Real.sq_sqrt (by norm_num)
  have hq : q t=0 := by dsimp [q,t]; nlinarith only [sr]
  obtain ⟨a,b⟩ := residuals t
  rw [hq] at a b
  have matchThreshold (n d : ℝ) (hd : 0<d) (h : 4581161*n^2-19600*d^2=0) : |n|/d=threshold := by
    apply (sq_eq_sq₀ (div_nonneg (abs_nonneg _) hd.le) threshold_pos.le).mp
    rw [div_pow,sq_abs,threshold_sq]
    apply (div_eq_div_iff (pow_ne_zero _ hd.ne') (by norm_num)).mpr
    linarith
  refine ⟨t,?_⟩
  change max (|120*1*t|/(225*1^2+289*t^2)) (|120*(7-24*t)*(7*t+24)|/(225*(7-24*t)^2+289*(7*t+24)^2))=threshold
  rw [matchThreshold _ _ (by positivity) (by simpa using a), matchThreshold _ _ (denominator t) (by simpa using b), max_self]

/-- The claimed gap is the attained minimum over every real half-angle chart point and infinity. -/
theorem sharp_pair_gap (p : Option ℝ) :
    140/Real.sqrt 4581161 ≤ paired p ∧ ∃ t : ℝ, paired (some t)=140/Real.sqrt 4581161 :=
  ⟨floor_at p,attained⟩

end D5.S3.Observer.Conditioning.SharpCalibratedAntipodes
