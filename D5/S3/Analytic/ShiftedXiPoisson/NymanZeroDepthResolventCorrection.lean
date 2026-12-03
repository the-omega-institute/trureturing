/- GID: D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.MeasureTheory.Integral.DominatedConvergence]
   utility: none
   digest: Identify the second moving-gap resolvent coefficient at zero depth. -/

import D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
import Mathlib.Data.Nat.Choose.Central

/-! The second remainder at zero depth leaves a bounded node factor multiplying
an integrable sum of inverse quadratic powers. -/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection

open NymanThreeEndpointThresholdScale (scaledIntegral scaledKernel shape_integral)

private def profile (u : ℝ) : ℝ := (1 + u ^ 2)⁻¹

private def remainder : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, u => profile u * ((n : ℝ) + 1 + remainder n u)

private theorem profile_pos (u : ℝ) : 0 < profile u := by
  unfold profile
  positivity

private theorem profile_le_one (u : ℝ) : profile u ≤ 1 := by
  unfold profile
  exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u])

private theorem remainder_identity (n : ℕ) (u : ℝ) :
    profile u ^ n = 1 - (n : ℝ) * u ^ 2 + u ^ 4 * remainder n u := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [Nat.cast_succ, remainder]
    unfold profile
    have h : 0 < 1 + u ^ 2 := by positivity
    field_simp [h.ne']
    ring

private theorem remainder_nonneg (n : ℕ) (u : ℝ) : 0 ≤ remainder n u := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    exact mul_nonneg (profile_pos u).le (by positivity)

private theorem remainder_le (n : ℕ) (u : ℝ) :
    remainder n u ≤ ((n : ℝ) * (n + 1) / 2) * profile u := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    have hb : (n : ℝ) * (n + 1) / 2 * profile u ≤ (n : ℝ) * (n + 1) / 2 :=
      mul_le_of_le_one_right (by positivity) (profile_le_one u)
    simp only [remainder, Nat.cast_succ]
    calc
      _ ≤ profile u * ((n : ℝ) + 1 + (n : ℝ) * (n + 1) / 2) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (ih.trans hb) _) (profile_pos u).le
      _ = _ := by ring

private theorem remainder_continuous (n : ℕ) : Continuous (remainder n) := by
  have hp : Continuous profile := by
    unfold profile
    exact (continuous_const.add (continuous_id.pow 2)).inv₀
      (fun u => (show 0 < (1 : ℝ) + u ^ 2 by positivity).ne')
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact hp.mul (continuous_const.add ih)

private theorem remainder_integrable (n : ℕ) : Integrable (remainder n) := by
  refine (integrable_inv_one_add_sq.const_mul ((n : ℝ) * (n + 1) / 2)).mono'
    (remainder_continuous n).aestronglyMeasurable ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (remainder_nonneg n u)]
    exact remainder_le n u

private def nodeFactor (p q u : ℝ) : ℝ :=
  (u^2 / (u^2+p^2)) * (u^2 / (u^2+q^2))

private theorem nodeFactor_mem (p q u : ℝ) : nodeFactor p q u ∈ Icc 0 1 := by
  have h (a : ℝ) : u^2 / (u^2+a^2) ∈ Icc 0 1 := by
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith [sq_nonneg a]) (by positivity)
  exact ⟨mul_nonneg (h p).1 (h q).1, (mul_le_of_le_one_left (h q).1 (h p).2).trans (h q).2⟩

private theorem nodeRemainder_measurable (n : ℕ) (p q : ℝ) :
    Measurable (fun u => nodeFactor p q u * remainder n u) := by
  unfold nodeFactor
  exact (by fun_prop : Measurable (fun u : ℝ =>
    u^2 / (u^2+p^2) * (u^2 / (u^2+q^2)))).mul (remainder_continuous n).measurable

private theorem nodeRemainder_limit (n : ℕ) (p q : ℝ → ℝ)
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (hq : Tendsto q (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun e => ∫ u in Ioi (0 : ℝ), nodeFactor (p e) (q e) u * remainder n u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), remainder n u)) := by
  refine tendsto_integral_filter_of_dominated_convergence (remainder n) ?_ ?_
    (remainder_integrable n).integrableOn ?_
  · exact Eventually.of_forall fun e =>
      (nodeRemainder_measurable n (p e) (q e)).aestronglyMeasurable
  · exact Eventually.of_forall fun e => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nodeFactor_mem (p e) (q e) u).1
        (remainder_nonneg n u))]
      exact mul_le_of_le_one_left (remainder_nonneg n u) (nodeFactor_mem (p e) (q e) u).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h (a : ℝ → ℝ) (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
        Tendsto (fun e => u^2 / (u^2 + (a e)^2)) (𝓝[>] 0) (𝓝 1) := by
      have hu2 : u^2 ≠ 0 := pow_ne_zero _ (show 0 < u from hu).ne'
      have ht : Tendsto (fun e => u^2 / (u^2 + (a e)^2)) (𝓝[>] 0)
          (𝓝 (u^2 / (u^2 + (0 : ℝ)^2))) :=
        (tendsto_const_nhds (x := u^2)).div
          ((tendsto_const_nhds (x := u^2)).add (ha.pow 2)) (by simpa using hu2)
      rwa [show u^2 / (u^2 + (0 : ℝ)^2) = 1 by rw [zero_pow (by decide),
        add_zero, div_self hu2]] at ht
    simpa [nodeFactor] using ((h p hp).mul (h q hq)).mul_const (remainder n u)

private def nodeWeight (p q u : ℝ) : ℝ := ((u^2+p^2)*(u^2+q^2))⁻¹

private theorem nodeWeight_second_moment {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    (∫ u : ℝ in Ioi 0, u^2 * nodeWeight p q u) = Real.pi / (2*(p+q)) := by
  have hq := hp.trans hpq
  let c := p*q
  have hc : 0 < c := mul_pos hp hq
  let f := fun v : ℝ => c / v
  have hf (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (-(c / v^2)) (Ioi 0) v := by
    have hv' : v ≠ 0 := (show 0 < v from hv).ne'
    convert ((hasDerivAt_const v c).div (hasDerivAt_id v) hv').hasDerivWithinAt using 1
    · rfl
    · change -(c / v^2) = (0 * v - c * 1) / v^2
      rw [zero_mul, mul_one, zero_sub, neg_div]
  have hinj : InjOn f (Ioi 0) := by
    intro v hv w hw eq
    have hv' : v ≠ 0 := (show 0 < v from hv).ne'
    have hw' : w ≠ 0 := (show 0 < w from hw).ne'
    exact (mul_left_cancel₀ hc.ne' ((div_eq_div_iff hv' hw').mp eq)).symm
  have hImage : f '' Ioi (0 : ℝ) = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact div_pos hc hv
    · intro hu
      refine ⟨c/u, div_pos hc hu, ?_⟩
      dsimp [f]
      field_simp [hc.ne', (show 0 < u from hu).ne']
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf hinj
    (nodeWeight p q)
  rw [hImage] at h
  have hchange : (∫ v : ℝ in Ioi 0, |-(c / v^2)| • nodeWeight p q (f v)) =
      ∫ v : ℝ in Ioi 0, c⁻¹ * (v^2 * nodeWeight p q v) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv' : 0 < v := hv
    simp only [abs_neg, abs_of_nonneg (by positivity : 0 ≤ c / v^2), smul_eq_mul]
    dsimp [f, c, nodeWeight]
    have hpv : 0 < v^2+p^2 := by positivity
    have hqv : 0 < v^2+q^2 := by positivity
    have ha : 0 < (p*q/v)^2+p^2 := by positivity
    have hb : 0 < (p*q/v)^2+q^2 := by positivity
    field_simp [hv'.ne', hpv.ne', hqv.ne', ha.ne', hb.ne', hp.ne', hq.ne']
    ring
  rw [hchange, integral_const_mul] at h
  have hmass := shape_integral p q hp hpq
  change (∫ v : ℝ in Ioi 0, nodeWeight p q v) =
    Real.pi / (2*p*q*(p+q)) at hmass
  rw [hmass] at h
  have hfinal : c⁻¹ * (Real.pi / (2*(p+q))) = Real.pi / (2*p*q*(p+q)) := by
    dsimp [c]
    field_simp [hp.ne', hq.ne', (add_pos hp hq).ne']
  exact mul_left_cancel₀ (inv_ne_zero hc.ne') (h.symm.trans hfinal.symm)

private theorem zero_depth_correction_identity (k : ℕ) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) :
    (p*q*(p+q) * scaledIntegral p q k (1,0) - 2 + 2*(k+3 : ℕ)*p*q) /
      (p*q*(p+q)) =
    (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), nodeFactor p q u * remainder (k+3) u := by
  let A := nodeWeight p q
  let B := fun u : ℝ => u^2 * A u
  let C := fun u : ℝ => nodeFactor p q u * remainder (k+3) u
  have hq := hp.trans hpq
  have hmassA : (∫ u in Ioi (0 : ℝ), A u) = Real.pi / (2*p*q*(p+q)) :=
    shape_integral p q hp hpq
  have hmassB : (∫ u in Ioi (0 : ℝ), B u) = Real.pi / (2*(p+q)) :=
    nodeWeight_second_moment hp hpq
  have hA : IntegrableOn A (Ioi 0) := Integrable.of_integral_ne_zero
    (hmassA ▸ div_ne_zero Real.pi_ne_zero (by positivity))
  have hB : IntegrableOn B (Ioi 0) := Integrable.of_integral_ne_zero
    (hmassB ▸ div_ne_zero Real.pi_ne_zero (by positivity))
  have hC : IntegrableOn C (Ioi 0) := by
    refine (remainder_integrable (k+3)).integrableOn.mono'
      (nodeRemainder_measurable _ p q).aestronglyMeasurable ?_
    exact Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nodeFactor_mem p q u).1
        (remainder_nonneg _ u))]
      exact mul_le_of_le_one_left (remainder_nonneg _ u) (nodeFactor_mem p q u).2
  have h (u : ℝ) : scaledKernel p q k (1,0) u = A u - (k+3 : ℕ) * B u + C u := by
    have hA' : (u^2+p^2)⁻¹ * (u^2+q^2)⁻¹ = A u := by simp [A, nodeWeight, mul_comm]
    have hC' : nodeFactor p q u = u^4 * A u := by
      simp only [nodeFactor, A, nodeWeight, div_eq_mul_inv, mul_inv]
      ring
    calc
      _ = A u * profile u ^ (k+3) := by
        simp only [scaledKernel, one_mul, sub_zero, hA', profile]
        rw [show k+3 = 2+(k+1) by omega, pow_add]
        ring
      _ = _ := by
        rw [remainder_identity, show C u = nodeFactor p q u * remainder (k+3) u from rfl, hC']
        dsimp only [B]
        ring
  unfold scaledIntegral
  simp_rw [h]
  have hAminusB :
      (∫ u in Ioi (0 : ℝ), A u - (k+3 : ℕ) * B u) =
        (∫ u in Ioi (0 : ℝ), A u) - ∫ u in Ioi (0 : ℝ), (k+3 : ℕ) * B u :=
    integral_sub hA (hB.const_mul (k+3 : ℕ))
  have hSplit := integral_add (hA.sub (hB.const_mul (k+3 : ℕ))) hC
  simp only [Pi.sub_apply] at hSplit
  rw [hSplit, hAminusB, integral_const_mul, hmassA, hmassB]
  change _ = (4 / Real.pi) * ∫ u in Ioi (0 : ℝ), C u
  field_simp [hp.ne', hq.ne', (add_pos hp hq).ne', Real.pi_ne_zero]
  ring

private theorem profile_pow_le (n : ℕ) (u : ℝ) :
    profile u ^ (n+1) ≤ profile u := by
  rw [pow_succ]
  exact mul_le_of_le_one_left (profile_pos u).le
    (pow_le_one₀ (profile_pos u).le (profile_le_one u))

private theorem profile_pow_integrable (n : ℕ) :
    Integrable (fun u : ℝ => profile u ^ (n+1)) := by
  refine integrable_inv_one_add_sq.mono' (by unfold profile; fun_prop) ?_
  exact Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (profile_pos u).le _)]
    exact profile_pow_le n u

private theorem profile_moment_recurrence (n : ℕ) :
    (2*(n : ℝ)+2) * (∫ u : ℝ in Ioi 0, profile u ^ (n+2)) =
    (2*(n : ℝ)+1) * (∫ u : ℝ in Ioi 0, profile u ^ (n+1)) := by
  let f := fun u : ℝ => u * profile u ^ (n+1)
  let g := fun u : ℝ => (2*(n : ℝ)+2) * profile u ^ (n+2) -
    (2*(n : ℝ)+1) * profile u ^ (n+1)
  have hderiv (u : ℝ) (_ : u ∈ Ici (0 : ℝ)) : HasDerivAt f (g u) u := by
    have hd : HasDerivAt (fun v : ℝ => 1 + v^2) (2*u) u := by
      convert ((hasDerivAt_id u).pow 2).const_add 1 using 1
      · rfl
      · change 2 * u = (2 : ℝ) * u ^ (2 - 1 : ℕ) * 1
        norm_num
    have hv : 0 < 1 + u^2 := by positivity
    convert (hasDerivAt_id u).mul ((hd.inv hv.ne').pow (n+1)) using 1
    · rfl
    · simp [g, profile, pow_succ, Nat.cast_succ]
      field_simp [hv.ne']
      ring
  have hg : IntegrableOn g (Ioi 0) :=
    (((profile_pow_integrable (n+1)).const_mul _).sub
      ((profile_pow_integrable n).const_mul _)).integrableOn
  have hf : Tendsto f atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact mul_nonneg hu.le (pow_nonneg (profile_pos u).le _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      calc
        f u ≤ u * profile u := mul_le_mul_of_nonneg_left (profile_pow_le n u) hu.le
        _ ≤ u⁻¹ := by
          have hv : 0 < 1 + u^2 := by positivity
          rw [profile, ← div_eq_mul_inv, ← one_div]
          exact (div_le_div_iff₀ hv hu).2 (by linarith)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg hf
  have hzero : f 0 = 0 := zero_mul _
  rw [hzero, sub_zero] at h
  dsimp only [g] at h
  rw [integral_sub ((profile_pow_integrable (n+1)).const_mul _).integrableOn
    ((profile_pow_integrable n).const_mul _).integrableOn,
    integral_const_mul, integral_const_mul] at h
  exact sub_eq_zero.mp h

private theorem profile_moment (n : ℕ) :
    (∫ u : ℝ in Ioi 0, profile u ^ (n+1)) =
    (Real.pi / 2) * ((Nat.centralBinom n : ℝ) / 4^n) := by
  induction n with
  | zero =>
    simp [profile, integral_Ioi_inv_one_add_sq, Real.arctan_zero]
  | succ n ih =>
    have h := profile_moment_recurrence n
    rw [ih] at h
    have hc : ((n : ℝ)+1) * (Nat.centralBinom (n+1) : ℝ) =
        2*(2*(n : ℝ)+1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    apply mul_left_cancel₀ (a := 2*(n : ℝ)+2) (by positivity)
    rw [h, pow_succ]
    have hn : (4 : ℝ)^n ≠ 0 := by positivity
    field_simp [hn]
    linear_combination -2 * hc

private theorem remainder_sum (n : ℕ) (u : ℝ) :
    remainder n u =
      ∑ j ∈ Finset.range n, ((n : ℝ)-j) * profile u ^ (j+1) := by
  induction n with
  | zero => simp [remainder]
  | succ n ih =>
    rw [remainder, ih, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    simp only [Nat.cast_succ, Nat.cast_zero, sub_zero, pow_one, Nat.zero_add]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      simp only [pow_succ _ (j+1), add_sub_add_right_eq_sub]
      ring
    · ring

private theorem remainder_moment (n : ℕ) :
    (4 / Real.pi) * (∫ u : ℝ in Ioi 0, remainder n u) =
      2 * ∑ j ∈ Finset.range n, ((n : ℝ)-j) * ((Nat.centralBinom j : ℝ) / 4^j) := by
  simp_rw [remainder_sum]
  rw [integral_finsetSum (Finset.range n) (fun j _ =>
    ((profile_pow_integrable j).const_mul _).integrableOn)]
  simp_rw [integral_const_mul, profile_moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [Real.pi_ne_zero]
  ring

/-- The zero-depth coefficient after subtracting the leading and first correction terms. -/
theorem zero_depth_resolvent_second_correction (k : ℕ) :
    let I := fun p q : ℝ => scaledIntegral p q k (1,0)
    ∀ (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    Tendsto (fun e =>
      (p e*q e*(p e+q e) * I (p e) (q e) - 2 + 2*(k+3 : ℕ)*p e*q e) /
      (p e*q e*(p e+q e))) (𝓝[>] 0)
      (𝓝 (2 * ∑ j ∈ Finset.range (k+3),
        ((k+3 : ℕ)-j : ℝ) * ((Nat.centralBinom j : ℝ) / 4^j))) := by
  dsimp only
  intro p q hq hpq
  rw [← remainder_moment (k+3)]
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero' (hpq.mono fun _ h => h.1.le) (hpq.mono fun _ h => h.2.le) hq
  refine ((nodeRemainder_limit (k+3) p q hp hq).const_mul (4 / Real.pi)).congr' ?_
  filter_upwards [hpq] with e he
  exact (zero_depth_correction_identity k he.1 he.2).symm

end D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
