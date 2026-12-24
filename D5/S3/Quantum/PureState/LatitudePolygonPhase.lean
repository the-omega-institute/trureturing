/- GID: D5/S3/Quantum/PureState/LatitudePolygonPhase
   generality: G
   mirror-B: D5/B/S3/Quantum/PureState/LatitudePolygonPhase
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Monotonicity trichotomy and exact integral defect for the phase of a latitude polygon. -/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.LatitudePolygonPhase

open Set Complex

/-- The argument of the overlap `1 - t + t e^{ix}` of two states with azimuths differing by `x`
on the circle of latitude whose excited population is `t`. -/
noncomputable def stepPhase (t x : ℝ) : ℝ :=
  Complex.arg (1 - (t : ℂ) + (t : ℂ) * Complex.exp ((x : ℂ) * Complex.I))

/-- The sum of `N` equal step phases of the regular polygon with central angle `2 * π / N`,
for a real parameter `N`. -/
noncomputable def polygonPhase (t N : ℝ) : ℝ :=
  N * stepPhase t (2 * Real.pi / N)

/-- The kernel of the phase defect. -/
private noncomputable def kernel (t u : ℝ) : ℝ :=
  (1 - Real.cos u) / (1 - 2 * t * (1 - t) * (1 - Real.cos u))

private noncomputable def overlap (t x : ℝ) : ℂ :=
  1 - (t : ℂ) + (t : ℂ) * Complex.exp ((x : ℂ) * Complex.I)

private theorem overlap_re (t x : ℝ) : (overlap t x).re = 1 - t + t * Real.cos x := by
  simp [overlap, Complex.exp_ofReal_mul_I_re]

private theorem overlap_im (t x : ℝ) : (overlap t x).im = t * Real.sin x := by
  simp [overlap, Complex.exp_ofReal_mul_I_im]

/-- The squared modulus of the overlap is positive away from the equatorial antipode. -/
private theorem denominator_pos {t x u : ℝ} (hx : x ≤ Real.pi) (h : ¬ (t = 1 / 2 ∧ x = Real.pi))
    (hu : u ∈ Icc 0 x) :
    0 < 1 - 2 * t * (1 - t) * (1 - Real.cos u) := by
  have hc := Real.neg_one_le_cos u
  have hc' := Real.cos_le_one u
  by_cases ht : t = 1 / 2
  · have hux : u < Real.pi := lt_of_le_of_ne (hu.2.trans hx) fun he =>
      h ⟨ht, le_antisymm hx (he ▸ hu.2)⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hu.1 le_rfl hux
    rw [Real.cos_pi] at this
    subst ht
    linarith
  · have : 0 < (1 - 2 * t) ^ 2 := by
      apply sq_pos_of_ne_zero
      intro h'
      exact ht (by linarith)
    rcases le_total 0 (t * (1 - t)) with hp | hp <;> nlinarith

private theorem kernel_continuousOn {t x : ℝ} (hx : x ≤ Real.pi)
    (h : ¬ (t = 1 / 2 ∧ x = Real.pi)) :
    ContinuousOn (kernel t) (Icc 0 x) := by
  unfold kernel
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    fun u hu => (denominator_pos hx h hu).ne'

/-- The kernel strictly increases with the angle. -/
private theorem kernel_lt {t x u v : ℝ} (hx : x ≤ Real.pi) (h : ¬ (t = 1 / 2 ∧ x = Real.pi))
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ x) :
    kernel t u < kernel t v := by
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hu (hv.trans hx) huv
  unfold kernel
  rw [div_lt_div_iff₀ (denominator_pos hx h ⟨hu, huv.le.trans hv⟩)
    (denominator_pos hx h ⟨hu.trans huv.le, hv⟩)]
  nlinarith

/-- On the closed interval the argument is continuous, also where the overlap reaches the
negative real axis from above. -/
private theorem stepPhase_continuousOn {t x : ℝ} (hx : x ≤ Real.pi)
    (h : ¬ (t = 1 / 2 ∧ x = Real.pi)) :
    ContinuousOn (stepPhase t) (Icc 0 x) := by
  intro u hu
  have hcont : Continuous (overlap t) := by unfold overlap; fun_prop
  change ContinuousWithinAt (fun v => Complex.arg (overlap t v)) (Icc 0 x) u
  by_cases hs : overlap t u ∈ slitPlane
  · exact (continuousAt_arg hs).comp_continuousWithinAt hcont.continuousWithinAt
  · rw [mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hs
    obtain ⟨hre, him⟩ := hs
    rw [overlap_re] at hre
    have hup : u = Real.pi := by
      by_contra hne
      rw [overlap_im] at him
      rcases mul_eq_zero.mp him with rfl | hsin
      · norm_num at hre
      · rcases hu.1.eq_or_lt with rfl | hu0
        · norm_num at hre
        · exact (Real.sin_pos_of_pos_of_lt_pi hu0
            (lt_of_le_of_ne (hu.2.trans hx) hne)).ne' hsin
    have ht : t ≠ 1 / 2 := fun ht => h ⟨ht, le_antisymm hx (hup ▸ hu.2)⟩
    rw [hup, Real.cos_pi] at hre
    have h0 : 1 / 2 < t := lt_of_le_of_ne (by linarith) ht.symm
    have hmap : MapsTo (overlap t) (Icc 0 x) {z : ℂ | 0 ≤ z.im} := fun v hv => by
      change 0 ≤ (overlap t v).im
      rw [overlap_im]
      exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi hv.1 (hv.2.trans hx))
    refine (continuousWithinAt_arg_of_re_neg_of_im_zero ?_ him).comp
      hcont.continuousWithinAt hmap
    rw [overlap_re, hup, Real.cos_pi]
    linarith

/-- The rate of the step phase differs from the population `t` by a multiple of the kernel. -/
private theorem stepPhase_hasDerivAt {t u : ℝ}
    (hu0 : 0 < u) (hu : u < Real.pi) (hD : 0 < 1 - 2 * t * (1 - t) * (1 - Real.cos u)) :
    HasDerivAt (stepPhase t) (t - t * (1 - t) * (1 - 2 * t) * kernel t u) u := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi hu0 hu
  have hslit : overlap t u ∈ slitPlane := by
    rw [mem_slitPlane_iff, overlap_re, overlap_im]
    rcases eq_or_ne t 0 with rfl | ht
    · norm_num
    · exact Or.inr (mul_ne_zero ht hsin.ne')
  have hd : HasDerivAt (overlap t) ((t : ℂ) * (Complex.exp ((u : ℂ) * I) * I)) u := by
    have h := ((((hasDerivAt_id u).ofReal_comp.mul_const I).cexp).const_mul (t : ℂ)).const_add
      (1 - (t : ℂ))
    exact h.congr_deriv (by simp)
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hd.clog_real hslit)
  have hfun : (Complex.imCLM ∘ fun v => Complex.log (overlap t v)) = stepPhase t := by
    funext v
    simp [stepPhase, overlap, Complex.log_im]
  rw [hfun] at him
  convert him using 1
  have hn : Complex.normSq (overlap t u) = 1 - 2 * t * (1 - t) * (1 - Real.cos u) := by
    rw [Complex.normSq_apply, overlap_re, overlap_im]
    linear_combination t ^ 2 * Real.sin_sq_add_cos_sq u
  rw [Complex.imCLM_apply, Complex.div_im, hn, overlap_re, overlap_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.I_re, Complex.I_im]
  unfold kernel
  have hD' := hD.ne'
  rw [← sub_div, eq_div_iff hD', sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hD']
  linear_combination -t ^ 2 * Real.sin_sq_add_cos_sq u

/-- The defect of one step is the integral of the kernel. -/
private theorem step_defect {t x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ Real.pi) (h : ¬ (t = 1 / 2 ∧ x = Real.pi)) :
    t * x - stepPhase t x = t * (1 - t) * (1 - 2 * t) * ∫ u in (0 : ℝ)..x, kernel t u := by
  have hint : IntervalIntegrable (kernel t) MeasureTheory.volume 0 x :=
    (kernel_continuousOn hx h).intervalIntegrable_of_Icc hx0
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx0
    (stepPhase_continuousOn hx h)
    (fun u hu => stepPhase_hasDerivAt hu.1 (hu.2.trans_le hx)
      (denominator_pos hx h ⟨hu.1.le, hu.2.le⟩))
    (intervalIntegrable_const.sub (hint.const_mul _))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hint.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at key
  have hz : stepPhase t 0 = 0 := by simp [stepPhase]
  rw [hz] at key
  simp only [smul_eq_mul, sub_zero] at key
  linarith

private theorem angle_bounds {t N : ℝ} (hN : 2 ≤ N) (h : ¬ (t = 1 / 2 ∧ N = 2)) :
    0 < 2 * Real.pi / N ∧ 2 * Real.pi / N ≤ Real.pi ∧
      ¬ (t = 1 / 2 ∧ 2 * Real.pi / N = Real.pi) := by
  have hN0 : 0 < N := by linarith
  have hpi := Real.pi_pos
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hN0]
    nlinarith
  · rintro ⟨ht, he⟩
    rw [div_eq_iff hN0.ne'] at he
    exact h ⟨ht, mul_left_cancel₀ hpi.ne' (by linarith)⟩

/-- The exact defect between the phase `2 * π * t` of the full circle of latitude and the
phase of the regular polygon, for every real `N ≥ 2` at which the overlap does not vanish. -/
theorem polygonPhase_defect {t N : ℝ} (hN : 2 ≤ N)
    (h : ¬ (t = 1 / 2 ∧ N = 2)) :
    2 * Real.pi * t - polygonPhase t N =
      N * (t * (1 - t) * (1 - 2 * t)) *
        ∫ u in (0 : ℝ)..(2 * Real.pi / N),
          (1 - Real.cos u) / (1 - 2 * t * (1 - t) * (1 - Real.cos u)) := by
  obtain ⟨hx0, hx, hne⟩ := angle_bounds hN h
  have hN0 : N ≠ 0 := by linarith
  have key := step_defect hx0.le hx hne
  have hsplit : 2 * Real.pi * t - polygonPhase t N =
      N * (t * (2 * Real.pi / N) - stepPhase t (2 * Real.pi / N)) := by
    unfold polygonPhase
    field_simp
  rw [hsplit, key, ← mul_assoc]
  rfl

/-- `N` times the kernel integral strictly decreases, by rescaling to the unit interval. -/
private theorem scaled_integral_lt {t M N : ℝ} (ht : t ≠ 1 / 2)
    (hM : 2 ≤ M) (hMN : M < N) :
    N * (∫ u in (0 : ℝ)..(2 * Real.pi / N), kernel t u) <
      M * ∫ u in (0 : ℝ)..(2 * Real.pi / M), kernel t u := by
  have hpi := Real.pi_pos
  have scale : ∀ K : ℝ, 2 ≤ K → K * (∫ u in (0 : ℝ)..(2 * Real.pi / K), kernel t u) =
      2 * Real.pi * ∫ s in (0 : ℝ)..1, kernel t (2 * Real.pi / K * s) := by
    intro K hK
    have hK0 : K ≠ 0 := by linarith
    have hs := intervalIntegral.mul_integral_comp_mul_left (f := kernel t) (a := 0) (b := 1)
      (c := 2 * Real.pi / K)
    rw [mul_zero, mul_one] at hs
    rw [← hs]
    field_simp
  have hcont : ∀ K : ℝ, 2 ≤ K →
      ContinuousOn (fun s => kernel t (2 * Real.pi / K * s)) (Icc 0 1) := by
    intro K hK
    obtain ⟨hx0, hx, hne⟩ := angle_bounds (t := t) hK fun h => ht h.1
    refine (kernel_continuousOn hx hne).comp (by fun_prop) fun s hs => ?_
    exact ⟨mul_nonneg hx0.le hs.1, mul_le_of_le_one_right hx0.le hs.2⟩
  have hlt : ∀ s ∈ Ioc (0 : ℝ) 1,
      kernel t (2 * Real.pi / N * s) < kernel t (2 * Real.pi / M * s) := by
    intro s hs
    obtain ⟨hx0, hx, hne⟩ := angle_bounds (t := t) hM fun h => ht h.1
    have hN0 := (angle_bounds (t := t) (hM.trans hMN.le) fun h => ht h.1).1
    refine kernel_lt hx hne (mul_pos hN0 hs.1).le ?_
      (mul_le_of_le_one_right hx0.le hs.2)
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_left (by positivity) (by linarith) hMN) hs.1
  rw [scale N (hM.trans hMN.le), scale M hM]
  exact mul_lt_mul_of_pos_left
    (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (hcont N (hM.trans hMN.le)) (hcont M hM) (fun s hs => (hlt s hs).le)
      ⟨1, right_mem_Icc.mpr zero_le_one, hlt 1 (right_mem_Ioc.mpr zero_lt_one)⟩)
    (by positivity)

/-- The phase of the regular polygon on a circle of latitude, as a function of the real number
of vertices `N ≥ 2`, strictly increases below population one half, equals `π` at one half
(where `N = 2` is excluded because the overlap vanishes), and strictly decreases above. -/
theorem polygonPhase_trichotomy {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (t < 1 / 2 → StrictMonoOn (polygonPhase t) (Set.Ici 2)) ∧
    (t = 1 / 2 → ∀ N : ℝ, 2 < N → polygonPhase t N = Real.pi) ∧
    (1 / 2 < t → StrictAntiOn (polygonPhase t) (Set.Ici 2)) := by
  have hp : 0 < t * (1 - t) := mul_pos h0 (sub_pos.mpr h1)
  have hdef : ∀ {N : ℝ}, 2 ≤ N → ¬ (t = 1 / 2 ∧ N = 2) → 2 * Real.pi * t - polygonPhase t N =
      t * (1 - t) * (1 - 2 * t) * (N * ∫ u in (0 : ℝ)..(2 * Real.pi / N), kernel t u) := by
    intro N hN h
    rw [polygonPhase_defect hN h]
    unfold kernel
    ring
  refine ⟨fun ht M hM N _ hMN => ?_, fun ht N hN => ?_, fun ht M hM N _ hMN => ?_⟩
  · have hM' : (2 : ℝ) ≤ M := hM
    have e1 := hdef hM' fun h => ht.ne h.1
    have e2 := hdef (hM'.trans hMN.le) fun h => ht.ne h.1
    have := mul_lt_mul_of_pos_left (scaled_integral_lt ht.ne hM' hMN)
      (mul_pos hp (by linarith : 0 < 1 - 2 * t))
    linarith
  · have e := hdef hN.le fun h => hN.ne' h.2
    subst ht
    norm_num at e
    linarith
  · have hM' : (2 : ℝ) ≤ M := hM
    have e1 := hdef hM' fun h => ht.ne' h.1
    have e2 := hdef (hM'.trans hMN.le) fun h => ht.ne' h.1
    have := mul_lt_mul_of_neg_left (scaled_integral_lt ht.ne' hM' hMN)
      (mul_neg_of_pos_of_neg hp (by linarith : 1 - 2 * t < 0))
    linarith

end D5.S3.Quantum.PureState.LatitudePolygonPhase
