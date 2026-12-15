import NativeSlotDensity
namespace NativeSlotKernel
open Real Filter MeasureTheory Set NativeSlotDensity
noncomputable section

def w (t : ℝ) := t^2+1/4
def d (t u v : ℝ) := v/w t - (u/w t)*(2*t/w t)

theorem pos (t : ℝ) : 0 < w t := by unfold w; positivity

theorem diff {f : ℝ → ℝ} {t v : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun y => f y/w y) (d t (f t) v) t := by
  have r : HasDerivAt w (2*t) t := by
    unfold w
    simpa using (((hasDerivAt_id' t).pow 2).add_const (1/4:ℝ))
  convert h.div r (pos t).ne' using 1
  unfold d
  have := pos t
  field_simp

theorem size (a t u H : ℝ) (p : 0 < a) (h : a ≤ t) (e : |u| ≤ H) :
    |u/w t| ≤ H/a^2 := by
  rw [abs_div,abs_of_pos (pos t)]
  exact div_le_div₀ ((abs_nonneg _).trans e) e (by positivity)
    ((pow_le_pow_left₀ p.le h 2).trans (by unfold w; linarith))

theorem slope (a t u v H L : ℝ) (p : 0 < a) (h : a ≤ t) (e : |u| ≤ H) (r : |v| ≤ L) :
    |d t u v| ≤ L/a^2 + H/a^2*(2/a) := by
  have q := p.trans_le h
  have z : |2*t/w t| ≤ 2/a := by
    rw [abs_of_pos (div_pos (by positivity) (pos t)), div_le_div_iff₀ (pos t) p]
    unfold w
    nlinarith
  unfold d
  refine (abs_sub _ _).trans (add_le_add (size _ _ _ _ p h r) ?_)
  rw [abs_mul]
  exact mul_le_mul (size _ _ _ _ p h e) z (abs_nonneg _) ((abs_nonneg _).trans (size _ _ _ _ p h e))

def kernel (x t : ℝ) := cos (x*t)/w t

theorem discrete : ∃ B K U : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < U ∧
    ∀ a b x : ℝ, U ≤ a → a ≤ b →
    |(∑ ρ ∈ (Zeta23.zerosIn_finite a b).toFinset, (Zeta23.zeroMult ρ : ℝ)*kernel x ρ.im) -
      (∫ t in Icc a b, density t*kernel x t)| ≤
      (B+K*(log b)^2)*(1/a^2+(|x|/a^2+1/a^2*(2/a))*(b-a)) := by
  obtain ⟨B,K,U,hB,hK,hU,h⟩ := discrepancy
  refine ⟨B,K,U,hB,hK,hU,?_⟩
  intro a b x ha hab
  have p := zero_lt_one.trans (hU.trans_le ha)
  let g := fun t => d t (cos (x*t)) (-sin (x*t)*x)
  have r (t : ℝ) (_ : t ∈ Icc a b) : HasDerivAt (kernel x) (g t) t := by
    apply diff (f := fun y => cos (x*y))
    simpa using ((hasDerivAt_id' t).const_mul x).cos
  have s : ContinuousOn g (Icc a b) := by
    unfold g d w
    fun_prop (disch := intros; positivity)
  have l (t : ℝ) (ht : t ∈ Icc a b) : |g t| ≤ |x|/a^2+1/a^2*(2/a) := by
    apply slope _ _ _ _ _ _ p ht.1 (abs_cos_le_one _)
    rw [abs_mul,abs_neg]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
  refine (h a b _ ha hab (kernel x) g r s l).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (size _ _ _ _ p hab (abs_cos_le_one _)) _) (by positivity)

theorem oscillation (a b x : ℝ) (ha : 2*π ≤ a) (hab : a ≤ b) (hx : 0 < x) :
    |∫ t in Icc a b, density t*kernel x t| ≤
    log b/a^2*(1/x) + log b/a^2*(1/x) +
    ((1/a)/a^2+log b/a^2*(2/a))*(1/x)*(b-a) := by
  have one : 1 ≤ 2*π := by linarith [pi_gt_three]
  have p := zero_lt_one.trans_le (one.trans ha)
  have q (t : ℝ) (h : t ∈ Icc a b) := p.trans_le h.1
  let u := fun t => density t/w t
  let v := fun t => sin (x*t)/x
  let g := fun t => d t (density t) (t⁻¹/(2*π))
  have hu (t : ℝ) (h : t ∈ Icc a b) : HasDerivAt u (g t) t :=
    diff (((Real.hasDerivAt_log (q t h).ne').sub_const (log (2*π))).div_const (2*π))
  have hv (t : ℝ) : HasDerivAt v (cos (x*t)) t := by
    convert (((hasDerivAt_id' t).const_mul x).sin.div_const x) using 1
    simp [hx.ne']
  have hg : ContinuousOn g (Icc a b) := by
    unfold g d density w
    fun_prop (disch := intros t h; first | exact (q t h).ne' | positivity)
  have e := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := u) (v := v) (u' := g) (v' := fun t => cos (x*t))
    (by rwa [uIcc_of_le hab]) (fun t _ => hv t)
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab]))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at e
  have j (t : ℝ) : density t*kernel x t = u t*cos (x*t) := by unfold kernel u; ring
  simp_rw [j,e]
  have m (t : ℝ) (h : t ∈ Icc a b) : |density t| ≤ log b := by
    have z := log_le_log (by positivity : 0 < 2*π) (ha.trans h.1)
    unfold density
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr z) (by positivity))]
    exact (div_le_self (sub_nonneg.mpr z) one).trans
      ((sub_le_self _ (log_nonneg one)).trans (log_le_log (q t h) h.2))
  have n (t : ℝ) : |v t| ≤ 1/x := by
    unfold v
    rw [abs_div,abs_of_pos hx]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) hx.le
  have endpt (t : ℝ) (h : t ∈ Icc a b) : |u t*v t| ≤ log b/a^2*(1/x) := by
    rw [abs_mul]
    exact mul_le_mul (size _ _ _ _ p h.1 (m t h)) (n t) (abs_nonneg _)
      ((abs_nonneg _).trans (size _ _ _ _ p h.1 (m t h)))
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add (endpt b ⟨hab,le_rfl⟩) (endpt a ⟨le_rfl,hab⟩))) ?_)
  rw [← Real.norm_eq_abs,← Real.volume_real_Icc_of_le hab]
  apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
  intro t h
  have y := q t h
  have r : |t⁻¹/(2*π)| ≤ 1/a := by
    rw [abs_of_pos (by positivity : 0 < t⁻¹/(2*π)),one_div]
    exact (div_le_self (by positivity) one).trans (inv_anti₀ p h.1)
  have l := slope _ _ _ _ _ _ p h.1 (m t h) r
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul l (n t) (abs_nonneg _) ((abs_nonneg _).trans l)

theorem finiteBound : ∃ B K U : ℝ, 0 ≤ B ∧ 0 ≤ K ∧ 1 < U ∧
    ∀ a b x : ℝ, U ≤ a → a ≤ b → 0 < x →
    |∑ ρ ∈ (Zeta23.zerosIn_finite a b).toFinset, (Zeta23.zeroMult ρ : ℝ)*kernel x ρ.im| ≤
      (B+K*(log b)^2)*(1/a^2+(|x|/a^2+1/a^2*(2/a))*(b-a)) +
      (log b/a^2*(1/x) + log b/a^2*(1/x) +
      ((1/a)/a^2+log b/a^2*(2/a))*(1/x)*(b-a)) := by
  obtain ⟨B,K,U,p,q,r,h⟩ := discrete
  refine ⟨B,K,max U (2*π),p,q,r.trans_le (le_max_left _ _),?_⟩
  intro a b x ha hab hx
  have d := h a b x ((le_max_left _ _).trans ha) hab
  have o := oscillation a b x ((le_max_right _ _).trans ha) hab hx
  have s (y z : ℝ) : |y| ≤ |y-z| + |z| := by
    simpa using abs_sub_le y z 0
  exact (s _ _).trans (add_le_add d o)

#print axioms finiteBound
#print axioms oscillation
#print axioms discrete
#print axioms diff
#print axioms slope
end
end NativeSlotKernel
