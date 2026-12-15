import NativeSlotDensity
namespace NativeSlotPhase
open Real MeasureTheory Set NativeSlotDensity
noncomputable section

def f (t : ℝ) := density t/t^2
def g (t : ℝ) := (1-2*(log t-log (2*π)))/(2*π*t^3)
def h (t : ℝ) := (6*(log t-log (2*π))-5)/(2*π*t^4)
def edge (x t : ℝ) := f t*sin (x*t)/x
def approx (x t : ℝ) := edge x t + g t*cos (x*t)/x^2

theorem first (t : ℝ) (p : 0 < t) : HasDerivAt f (g t) t := by
  unfold f density g
  convert (((hasDerivAt_log p.ne').sub_const (log (2*π))).div_const (2*π)).div
    ((hasDerivAt_id' t).pow 2) (by positivity : t^2 ≠ 0) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem second (t : ℝ) (p : 0 < t) : HasDerivAt g (h t) t := by
  unfold g h
  convert ((((hasDerivAt_log p.ne').sub_const (log (2*π))).const_mul 2).const_sub 1).div
    (((hasDerivAt_id' t).pow 3).const_mul (2*π)) (by positivity : 2*π*t^3 ≠ 0) using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem phase (x t : ℝ) (q : 0 < x) (p : 0 < t) :
    HasDerivAt (approx x) (f t*cos (x*t) + h t*cos (x*t)/x^2) t := by
  have a := (hasDerivAt_id' t).const_mul x
  unfold approx edge
  convert (((first t p).mul a.sin).div_const x).add
    (((second t p).mul a.cos).div_const (x^2)) using 1
  field_simp
  ring

theorem error (a b x : ℝ) (p : 0 < a) (r : 1 ≤ log a-log (2*π))
    (s : a ≤ b) (q : 0 < x) :
    |(∫ t in Icc a b, f t*cos (x*t)) - (edge x b-edge x a)| ≤ -2*g a/x^2 := by
  have pt : ∀ t ∈ uIcc a b, 0 < t := by
    rw [uIcc_of_le s]
    exact fun _ ht => p.trans_le ht.1
  have c : ContinuousOn h (uIcc a b) := by
    unfold h
    fun_prop (disch := intros t ht; have := pt t ht; positivity)
  have d : ContinuousOn (fun t => f t*cos (x*t)) (uIcc a b) := by
    unfold f density
    fun_prop (disch := intros t ht; have := pt t ht; positivity)
  have e : ContinuousOn (fun t => h t*cos (x*t)/x^2) (uIcc a b) := by fun_prop
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => phase x t q (pt t ht)) (d.intervalIntegrable.add e.intervalIntegrable)
  rw [intervalIntegral.integral_add d.intervalIntegrable e.intervalIntegrable] at u
  have v := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => second t (pt t ht)) c.intervalIntegrable
  have w : |∫ t in a..b, h t*cos (x*t)/x^2| ≤ (g b-g a)/x^2 := by
    rw [← v,← intervalIntegral.integral_div,intervalIntegral.integral_of_le s,
      intervalIntegral.integral_of_le s,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    · exact ((c.div_const (x^2)).intervalIntegrable).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have l := log_le_log p ht.1.le
    have y : 0 ≤ h t := by
      unfold h
      have := p.trans ht.1
      exact div_nonneg (by linarith) (by positivity)
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg y,abs_of_nonneg (sq_nonneg x)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right y (abs_cos_le_one _)) (sq_nonneg x)
  have z (t : ℝ) (ht : a ≤ t) : |g t*cos (x*t)/x^2| ≤ -g t/x^2 := by
    have l := log_le_log p ht
    have y : g t ≤ 0 := by
      unfold g
      have := p.trans_le ht
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [abs_div,abs_mul,abs_of_nonpos y,abs_of_nonneg (sq_nonneg x)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (neg_nonneg.mpr y)
      (abs_cos_le_one _)) (sq_nonneg x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le s,abs_le]
  unfold approx at u
  rw [sub_div] at w
  rw [show -2*g a/x^2 = 2*(-g a/x^2) by ring]
  have za := z a le_rfl
  have zb := z b s
  rw [neg_div] at za zb ⊢
  obtain ⟨wl,wu⟩ := abs_le.mp w
  obtain ⟨al,au⟩ := abs_le.mp za
  obtain ⟨bl,bu⟩ := abs_le.mp zb
  constructor <;> linarith only [u,wl,wu,al,au,bl,bu]

#print axioms error
#print axioms phase
#print axioms first
#print axioms second
end
end NativeSlotPhase
