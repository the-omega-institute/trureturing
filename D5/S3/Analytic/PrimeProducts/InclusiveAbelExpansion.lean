/- GID: D5/S3/Analytic/PrimeProducts/InclusiveAbelExpansion
   generality: G
   mirror-B: D5/B/S3/Analytic/PrimeProducts/InclusiveAbelExpansion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Inclusive Abel summation gives the third prime-counting term and the fourth-scale integral remainder. -/

import D5.S3.Weil.PrimeNumberTheorem.MediumPNT
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev

/-! Logarithmic asymptotics for the inclusive prime count and its Abel integral. -/

open Asymptotics Filter MeasureTheory Set
open Real
open scoped Topology

namespace InclusiveAbel

/-- The comparison scale for the (j)-th logarithmic term. -/
noncomputable def scale (j : ℕ) (x : ℝ) : ℝ := x / log x ^ j

/-- The logarithmic integral with lower endpoint 2. -/
private noncomputable def J (j : ℕ) (x : ℝ) : ℝ := ∫ t in 2..x, 1 / log t ^ j

/-- The real-valued count of primes at most the real cutoff. -/
noncomputable def primeCount (x : ℝ) : ℝ := (Nat.primeCounting ⌊x⌋₊ : ℝ)

/-- The integral term in the inclusive prime-counting identity. -/
noncomputable def T (x : ℝ) : ℝ := ∫ t in 2..x, Chebyshev.theta t / (t * log t ^ 2)

private theorem primeCount_eq {x : ℝ} (hx : 2 ≤ x) :
    primeCount x = Chebyshev.theta x / log x + T x :=
  Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

private theorem continuousAt_inv_log_pow (j : ℕ) {x : ℝ} (hx : 1 < x) :
    ContinuousAt (fun t ↦ 1 / log t ^ j) x := by
  have hx0 : x ≠ 0 := by linarith
  exact continuousAt_const.div ((continuousAt_log hx0).pow j) (pow_ne_zero _ (log_pos hx).ne')

private theorem intervalIntegrable_inv_log_pow (j : ℕ) {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ 1 / log t ^ j) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  intro t ht
  exact (continuousAt_inv_log_pow j (ha.trans_le ht.1)).continuousWithinAt

private theorem hasDerivAt_scale (j : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (scale j) (1 / log x ^ j - (j : ℝ) * (1 / log x ^ (j + 1))) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl := (log_pos hx).ne'
  cases j with
  | zero =>
    have he : scale 0 = id := by ext t; simp [scale]
    simpa [he] using hasDerivAt_id x
  | succ j =>
    have hd := (hasDerivAt_id x).div ((hasDerivAt_log hx0).pow (j + 1)) (pow_ne_zero _ hl)
    convert hd using 1 <;> try rfl
    simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp

private theorem J_eq (j : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    J j x = scale j x - scale j 2 + (j : ℝ) * J (j + 1) x := by
  have hj := intervalIntegrable_inv_log_pow j (by norm_num : (1 : ℝ) < 2) hx
  have hk := intervalIntegrable_inv_log_pow (j + 1) (by norm_num : (1 : ℝ) < 2) hx
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := scale j)
    (fun t ht ↦ hasDerivAt_scale j (by rw [uIcc_of_le hx] at ht; linarith [ht.1]))
    (hj.sub (hk.const_mul (j : ℝ)))
  rw [intervalIntegral.integral_sub hj (hk.const_mul (j : ℝ)),
    intervalIntegral.integral_const_mul] at hFTC
  unfold J
  linarith

private theorem log_pow_isLittleO_sqrt (j : ℕ) :
    (fun x : ℝ ↦ log x ^ j) =o[atTop] Real.sqrt := by
  change (fun x : ℝ ↦ log x ^ j) =o[atTop] (fun x ↦ √x)
  simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow] using
    isLittleO_log_rpow_rpow_atTop (s := 1 / 2) (j : ℝ) (by norm_num)

private theorem sqrt_isLittleO_scale (j : ℕ) : Real.sqrt =o[atTop] scale j := by
  have hz : ∀ᶠ x : ℝ in atTop, log x ^ j ≠ 0 :=
    (eventually_gt_atTop 1).mono fun _ hx ↦ pow_ne_zero _ (log_pos hx).ne'
  apply (isLittleO_mul_iff_isLittleO_div hz).mp
  have h := (log_pow_isLittleO_sqrt j).mul_isBigO (isBigO_refl Real.sqrt atTop)
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact Real.mul_self_sqrt hx

private theorem const_isLittleO_scale (j : ℕ) (c : ℝ) :
    (fun _ : ℝ ↦ c) =o[atTop] scale j := by
  have h : (fun _ : ℝ ↦ c) =o[atTop] Real.sqrt := by
    apply isLittleO_const_left.mpr
    right
    simpa only [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      using Real.tendsto_sqrt_atTop
  exact h.trans (sqrt_isLittleO_scale j)

private theorem scale_succ_isLittleO (j : ℕ) : scale (j + 1) =o[atTop] scale j := by
  have he : ∀ᶠ x : ℝ in atTop, x > 1 := eventually_gt_atTop 1
  refine (isLittleO_iff_tendsto' (he.mono fun x hx ↦ ?_)).mpr ?_
  · exact fun h ↦ False.elim ((div_ne_zero (by linarith) (pow_ne_zero _ (log_pos hx).ne')) h)
  refine Real.tendsto_log_atTop.inv_tendsto_atTop.congr' ?_
  filter_upwards [he] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hxL := (log_pos hx).ne'
  simp only [scale, pow_succ]
  field_simp
  exact inv_mul_cancel₀ hxL

/-- Splitting at `√x` gives a bound valid for every natural exponent. -/
private theorem J_le (j : ℕ) {x : ℝ} (hx : 4 ≤ x) :
    J j x ≤ √x / log 2 ^ j + (2 : ℝ) ^ j * scale j x := by
  have hs : 2 ≤ √x := by
    calc 2 = √(4 : ℝ) := by rw [← Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ))]; norm_num
         _ ≤ √x := Real.sqrt_le_sqrt hx
  have hsx : √x ≤ x := by
    nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith), Real.sqrt_nonneg x]
  have integral_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
      (∫ t in a..b, 1 / log t ^ j) ≤ b / log a ^ j := by
    have hlog : 0 < log a := log_pos (by linarith)
    calc
      (∫ t in a..b, 1 / log t ^ j) ≤ ∫ _ in a..b, 1 / log a ^ j := by
        apply intervalIntegral.integral_mono_on hab
          (intervalIntegrable_inv_log_pow j (by linarith) hab) intervalIntegrable_const
        intro t ht
        have hlat := Real.log_le_log (by linarith : 0 < a) ht.1
        gcongr
      _ ≤ b / log a ^ j := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [mul_one_div]
        gcongr
        linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_inv_log_pow j (by norm_num : (1 : ℝ) < 2) hs)
    (intervalIntegrable_inv_log_pow j (show 1 < √x by linarith) hsx)
  calc
    J j x ≤ √x / log 2 ^ j + x / log (√x) ^ j := by
      unfold J
      rw [← hsplit]
      exact add_le_add (integral_le le_rfl hs) (integral_le hs hsx)
    _ = _ := by
      rw [Real.log_sqrt (by linarith), div_pow, scale, div_div_eq_mul_div]
      ring

private theorem J_isBigO (j : ℕ) : J j =O[atTop] scale j := by
  have hbound : J j =O[atTop] (fun x ↦ (log 2 ^ j)⁻¹ * √x + (2 : ℝ) ^ j * scale j x) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop 4] with x hx
    have hn : 0 ≤ J j x :=
      intervalIntegral.integral_nonneg (by linarith) (fun t ht ↦ div_nonneg zero_le_one (pow_nonneg (log_pos (by linarith [ht.1])).le _))
    calc
      ‖J j x‖ = J j x := Real.norm_of_nonneg hn
      _ ≤ (log 2 ^ j)⁻¹ * √x + (2 : ℝ) ^ j * scale j x := by
        simpa only [div_eq_mul_inv, mul_comm (√x)] using J_le j hx
      _ ≤ _ := le_abs_self _
  exact hbound.trans
    (((sqrt_isLittleO_scale j).isBigO.const_mul_left _).add (isBigO_const_mul_self _ _ _))

/-- Integration preserves little-o relative to a logarithmic kernel on `[2,∞)`. -/
private theorem integral_isLittleO_scale {f : ℝ → ℝ} (j : ℕ)
    (hf : ∀ x ≥ 2, IntervalIntegrable f volume 2 x)
    (ho : f =o[atTop] (fun t ↦ 1 / log t ^ j)) :
    (fun x ↦ ∫ t in 2..x, f t) =o[atTop] scale j := by
  obtain ⟨C, hC, hJ⟩ := (J_isBigO j).exists_pos
  rw [isLittleO_iff]
  intro ε hε
  let δ := ε / (2 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and (ho.bound hδ))
  have ha2 : 2 ≤ a := (ha a le_rfl).1
  have hprefix := (const_isLittleO_scale j (∫ t in 2..a, f t)).bound (show 0 < ε / 2 by positivity)
  filter_upwards [eventually_ge_atTop a, hJ.bound, hprefix] with x hx hJx hprefixx
  have hx2 := ha2.trans hx
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hfa : IntervalIntegrable f volume a x := (hf a ha2).symm.trans (hf x hx2)
  have hka := intervalIntegrable_inv_log_pow j (h2.trans_le ha2) hx
  have hkb := intervalIntegrable_inv_log_pow j h2 ha2
  have nonneg_kernel : ∀ t ∈ Icc (2 : ℝ) x, 0 ≤ 1 / log t ^ j :=
    fun t ht ↦ div_nonneg zero_le_one (pow_nonneg (log_pos (h2.trans_le ht.1)).le _)
  have hJa : 0 ≤ J j a := intervalIntegral.integral_nonneg ha2
    (fun t ht ↦ nonneg_kernel t ⟨ht.1, ht.2.trans hx⟩)
  have hJx0 : 0 ≤ J j x := intervalIntegral.integral_nonneg hx2 nonneg_kernel
  have htailx : ‖∫ t in a..x, f t‖ ≤ δ * ‖J j x‖ := by
    calc
      ‖∫ t in a..x, f t‖ ≤ ∫ t in a..x, ‖f t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ t in a..x, δ * (1 / log t ^ j) := by
        apply intervalIntegral.integral_mono_on hx hfa.norm (hka.const_mul δ)
        intro t ht
        have ht2 := ha2.trans ht.1
        simpa only [Real.norm_of_nonneg (nonneg_kernel t ⟨ht2, ht.2⟩)] using (ha t ht.1).2
      _ ≤ δ * ‖J j x‖ := by
        rw [intervalIntegral.integral_const_mul, Real.norm_of_nonneg hJx0]
        apply mul_le_mul_of_nonneg_left _ hδ.le
        have hs := intervalIntegral.integral_add_adjacent_intervals hkb hka
        change J j a + _ = J j x at hs
        linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf a ha2) hfa]
  calc
    ‖(∫ t in 2..a, f t) + ∫ t in a..x, f t‖
      ≤ ‖∫ t in 2..a, f t‖ + ‖∫ t in a..x, f t‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖scale j x‖ + δ * (C * ‖scale j x‖) :=
      add_le_add hprefixx (htailx.trans (mul_le_mul_of_nonneg_left hJx hδ.le))
    _ = ε * ‖scale j x‖ := by
      have heq : δ * C = ε / 2 := by dsimp [δ]; field_simp
      rw [← mul_assoc, heq, ← add_mul]
      ring

private theorem mediumError_isLittleO_scale (j : ℕ) {c : ℝ} (hc : 0 < c) :
    (fun x : ℝ ↦ x * exp (-c * log x ^ ((1 : ℝ) / 10))) =o[atTop] scale j := by
  have hlog : Tendsto (fun x : ℝ ↦ log x ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 10)).comp tendsto_log_atTop
  have hdecay := (isLittleO_exp_neg_mul_rpow_atTop hc (-(10 * (j : ℝ)))).comp_tendsto hlog
  refine (hdecay.mul_isBigO (isBigO_refl (id : ℝ → ℝ) atTop)).congr' ?_ ?_
  · exact Eventually.of_forall fun x ↦ mul_comm _ x
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    change (log x ^ ((1 : ℝ) / 10)) ^ (-(10 * (j : ℝ))) * x = scale j x
    rw [← Real.rpow_mul (log_pos hx).le]
    have hexponent : ((1 : ℝ) / 10) * -(10 * (j : ℝ)) = -(j : ℝ) := by ring
    rw [hexponent, Real.rpow_neg (log_pos hx).le, Real.rpow_natCast]
    simp only [scale, div_eq_mul_inv, mul_comm]

/-- The theta error is smaller than every fixed natural logarithmic scale. -/
private theorem theta_sub_self_of_mediumPNT (j : ℕ) :
    (fun x ↦ Chebyshev.theta x - x) =o[atTop] scale j := by
  obtain ⟨c, hc, hψ⟩ := MediumPNT
  have hpsi := hψ.trans_isLittleO (mediumError_isLittleO_scale j hc)
  have hgap := Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO (sqrt_isLittleO_scale j)
  refine (hpsi.sub hgap).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply, id_eq]; ring

private theorem T_integrand_error :
    (fun t ↦ Chebyshev.theta t / (t * log t ^ 2) - 1 / log t ^ 2)
      =o[atTop] (fun t ↦ 1 / log t ^ 4) := by
  have h := (theta_sub_self_of_mediumPNT 2).mul_isBigO
    (isBigO_refl (fun t : ℝ ↦ (t * log t ^ 2)⁻¹) atTop)
  refine h.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : t ≠ 0 := by linarith
    have hl := (log_pos ht).ne'
    field_simp
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : t ≠ 0 := by linarith
    have hl := (log_pos ht).ne'
    simp only [scale]
    field_simp

/-- The integrated theta error is little-o at the fourth logarithmic scale. -/
private theorem T_sub_J_fourth_scale :
    (fun x ↦ T x - J 2 x) =o[atTop] scale 4 := by
  have htheta (x : ℝ) (hx : 2 ≤ x) :
      IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hlog (x : ℝ) (hx : 2 ≤ x) :
      IntervalIntegrable (fun t ↦ 1 / log t ^ 2) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx]
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact (continuousAt_const.div ((continuousAt_log (by linarith : t ≠ 0)).pow 2)
      (pow_ne_zero _ (log_pos ht1).ne')).continuousWithinAt
  refine (integral_isLittleO_scale 4 (fun x hx ↦ (htheta x hx).sub (hlog x hx))
    T_integrand_error).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact intervalIntegral.integral_sub (htheta x hx) (hlog x hx)

private theorem J_two_terms_error_fourth_scale :
    (fun x ↦ J 2 x - (scale 2 x + 2 * scale 3 x)) =O[atTop] scale 4 := by
  have hprefix := (const_isLittleO_scale 4 (scale 2 2 + 2 * scale 3 2)).isBigO
  refine (((J_isBigO 4).const_mul_left (6 : ℝ)).sub hprefix).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [J_eq 2 hx, J_eq 3 hx]
  norm_num
  ring

/-- The first two terms of the Abel integral have a fourth-scale big-O remainder. -/
theorem T_two_terms_bigO :
    (fun x ↦ T x - (scale 2 x + 2 * scale 3 x)) =O[atTop] scale 4 := by
  refine (T_sub_J_fourth_scale.isBigO.add J_two_terms_error_fourth_scale).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x ↦ by ring

/-- The inclusive prime count has a fourth-scale big-O error after three terms. -/
private theorem primeCount_three_terms_bigO :
    (fun x ↦ primeCount x - (scale 1 x + scale 2 x + 2 * scale 3 x)) =O[atTop] scale 4 := by
  have htheta : (fun x ↦ Chebyshev.theta x / log x - scale 1 x) =o[atTop] scale 4 := by
    refine ((theta_sub_self_of_mediumPNT 3).mul_isBigO
      (isBigO_refl (fun x : ℝ ↦ (log x)⁻¹) atTop)).congr' ?_ ?_
    · exact Eventually.of_forall fun x ↦ by simp only [scale, pow_one, div_eq_mul_inv]; ring
    · exact Eventually.of_forall fun x ↦ by
        simp only [scale, div_eq_mul_inv, ← inv_pow]
        ring
  refine (htheta.isBigO.add T_two_terms_bigO).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [primeCount_eq hx]
  ring

/-- The inclusive prime count through its term of order x / (log x)^3. -/
theorem primeCount_three_terms :
    (fun x ↦ primeCount x - (scale 1 x + scale 2 x + 2 * scale 3 x)) =o[atTop] scale 3 :=
  primeCount_three_terms_bigO.trans_isLittleO (scale_succ_isLittleO 3)

end InclusiveAbel
