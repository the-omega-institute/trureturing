/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveQuintic
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactProfileActiveQuintic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Fifth-order correction to the tilted endpoint of the weighted contact profile. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveCubic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchUniformProfile
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveCubic

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveQuintic

noncomputable section

private theorem active_polynomial_quintic {a B m : ℝ} (ha : 0 < a) (hB : 0 < B) :
    Tendsto (fun l : ℝ =>
      let Q := activeSupportEdge a l
      l^5 * (Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3
        -1/(4*a*B*l) - (m^2-a/B)/(24*a^3*l^3)))
      atTop (𝓝 (1/(64*B*a^3)-m^2/(32*a^4))) := by
  let u := 1/(2*a)
  let c := m^2/3+a/(6*B)
  let x := fun l => l*activeSupportEdge a l
  have hx : Tendsto x atTop (𝓝 u) := tendsto_mul_activeSupportEdge ha
  have hlim := ((((hx.pow 2).mul (hx.add_const u)).const_mul (1/(8*B))).sub
    (((hx.pow 2).mul (((hx.pow 2).add (hx.mul_const u)).add_const (u^2))).const_mul (c/2)))
  have hcoeff :
      1/(8*B)*(u^2*(u+u)) - c/2*(u^2*(u^2+u*u+u^2)) =
        1/(64*B*a^3)-m^2/(32*a^4) := by
    dsimp [u,c]
    field_simp [ha.ne',hB.ne']
    ring
  rw [hcoeff] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  let Q := activeSupportEdge a l
  have hroot : a*Q^2+2*a*l*Q = 1 := activeSupportEdge_equation ha hl
  have hxalg : l^2*(x l-u) = -(x l)^2/2 := by
    dsimp [x,u]
    change l^2*(l*Q-1/(2*a)) = -(l*Q)^2/2
    field_simp [ha.ne']
    linear_combination hroot
  have harea : Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3 = Q/(2*B)+c*Q^3 := by
    dsimp [c]
    field_simp [hB.ne']
    linear_combination -18 * Q * hroot
  have hcubic : c*u^3-u^2/(4*B) = (m^2-a/B)/(24*a^3) := by
    dsimp [c,u]
    field_simp [ha.ne',hB.ne']
    ring
  have hscaled :
      l^5*(Q/(2*B)+c*Q^3-1/(4*a*B*l) - (m^2-a/B)/(24*a^3*l^3)) =
      l^2*(c*((x l)^3-u^3)-((x l)^2-u^2)/(4*B)) := by
    have hfirst : Q/(2*B)-1/(4*a*B*l) = -Q^2/(4*B*l) := by
      field_simp [ha.ne',hB.ne',hl.ne']
      nlinarith only [hroot]
    rw [add_sub_right_comm, hfirst]
    rw [show (m^2-a/B)/(24*a^3*l^3) = ((m^2-a/B)/(24*a^3))/l^3 by ring, ← hcubic]
    dsimp [x]
    field_simp [hB.ne',hl.ne']
    ring
  change 1/(8*B)*((x l)^2*(x l+u)) - c/2*((x l)^2*((x l)^2+x l*u+u^2)) =
    l^5*(Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l)-(m^2-a/B)/(24*a^3*l^3))
  rw [harea,hscaled]
  calc
    _ = -(c*((x l)^2+x l*u+u^2)-(x l+u)/(4*B))*((x l)^2/2) := by ring
    _ = (c*((x l)^2+x l*u+u^2)-(x l+u)/(4*B))*(l^2*(x l-u)) := by rw [hxalg]; ring
    _ = _ := by ring

private theorem tendsto_scaled_clip_kernel {a B m z : ℝ} (ha : 0 < a) :
    Tendsto (fun l : ℝ =>
      let s := l⁻¹
      let y := l * activeSupportEdge a l
      (max 0 (m*(y-z*s^2)-√(z*(2*a+a*(2*y*s^2-z*s^4))/B)))^2)
      atTop (𝓝 ((max 0 (m/(2*a)-√(z*(2*a)/B)))^2)) := by
  let u := 1/(2*a)
  have hqs : Tendsto (fun l : ℝ => (l*activeSupportEdge a l,l⁻¹)) atTop (𝓝 (u,0)) :=
    (tendsto_mul_activeSupportEdge ha).prodMk_nhds tendsto_inv_atTop_zero
  let f (p : ℝ × ℝ) :=
    (max 0 (m*(p.1-z*p.2^2)-√(z*(2*a+a*(2*p.1*p.2^2-z*p.2^4))/B)))^2
  have hf : Continuous f := by unfold f; fun_prop
  have h := hf.continuousAt.tendsto.comp hqs
  change Tendsto (fun l : ℝ => f (l*activeSupportEdge a l,l⁻¹)) atTop (𝓝 (f (u,0))) at h
  have htarget : f (u,0) = (max 0 (m/(2*a)-√(z*(2*a)/B)))^2 := by
    simp [f,u,div_eq_mul_inv]
  rw [htarget] at h
  exact h

private theorem integral_square_sqrt_gap {u : ℝ} (hu : 0 < u) :
    (∫ x in (0:ℝ)..u^2, (u-√x)^2) = u^4/6 := by
  let f (x : ℝ) := u^2-2*u*√x
  have hfc : Continuous f := by unfold f; fun_prop
  have hc : Continuous (fun x : ℝ => 2*u*√x) := by fun_prop
  have hconst : Continuous (fun _ : ℝ => u^2) := continuous_const
  have hid : Continuous (fun x : ℝ => x) := continuous_id
  have h0 : (∫ x in (0:ℝ)..u^2, (u-√x)^2) =
      ∫ x in (0:ℝ)..u^2, f x+x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 := (uIcc_of_le (sq_nonneg u) ▸ hx).1
    dsimp [f]
    linear_combination Real.sq_sqrt hx0
  have hSqrt : (∫ x in (0:ℝ)..u^2, √x) = 2*u^3/3 := by
    simp_rw [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
    have hr : (u^2)^((1:ℝ)/2+1) = u^3 := by
      rw [Real.rpow_add_one (pow_ne_zero _ hu.ne'), ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]
      ring
    rw [hr, Real.zero_rpow (by norm_num : (1:ℝ)/2+1 ≠ 0)]
    ring
  rw [h0, intervalIntegral.integral_add (hfc.intervalIntegrable 0 (u^2))
    (hid.intervalIntegrable 0 (u^2)), integral_id]
  change (∫ x in (0:ℝ)..u^2, u^2-2*u*√x)+( ((u^2)^2-0^2)/2 ) = _
  rw [intervalIntegral.integral_sub (hconst.intervalIntegrable 0 (u^2))
    (hc.intervalIntegrable 0 (u^2)), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hSqrt, smul_eq_mul]
  ring

private theorem active_quintic_limit_moment {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    (∫ x in (0:ℝ)..u^2/c, (max 0 (u-√(c*x)))^2) = u^4/(6*c) := by
  have h0 : 0 ≤ u^2/c := div_nonneg (sq_nonneg u) hc.le
  have hf : (∫ x in (0:ℝ)..u^2/c, (max 0 (u-√(c*x)))^2) =
      ∫ x in (0:ℝ)..u^2/c, (u-√(c*x))^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le h0] at hx
    have hcx : c*x ≤ u^2 := by
      simpa only [mul_comm] using (le_div_iff₀ hc).1 hx.2
    have hs : √(c*x) ≤ u := (Real.sqrt_le_left hu.le).2 hcx
    simp only [max_eq_right (sub_nonneg.mpr hs)]
  rw [hf]
  have h := intervalIntegral.integral_comp_mul_left (f := fun x : ℝ => (u-√x)^2)
    (a := 0) (b := u^2/c) hc.ne'
  rw [mul_zero, show c*(u^2/c) = u^2 by field_simp [hc.ne'],
    integral_square_sqrt_gap hu, smul_eq_mul] at h
  rw [h]
  ring

private theorem tendsto_scaled_clip_integral {a B m : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hm : 0 < m) :
    let u := 1/(2*a)
    let U := m*u
    let C := 2*a/B
    let T := U^2/C
    Tendsto (fun l : ℝ =>
      let s := l⁻¹
      let y := l*activeSupportEdge a l
      ∫ z in 0..T, (max 0 (m*(y-z*s^2)-√(z*(2*a+a*(2*y*s^2-z*s^4))/B)))^2)
      atTop (𝓝 (U^4/(6*C))) := by
  intro u U C T
  have hu : 0 < u := by dsimp [u]; positivity
  have hU : 0 < U := mul_pos hm hu
  have hC : 0 < C := by dsimp [C]; positivity
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) hC.le
  let F (l z : ℝ) :=
    let s := l⁻¹
    let y := l*activeSupportEdge a l
    (max 0 (m*(y-z*s^2)-√(z*(2*a+a*(2*y*s^2-z*s^4))/B)))^2
  let G (z : ℝ) := (max 0 (U-√(C*z)))^2
  have hpoint (z : ℝ) : Tendsto (fun l => F l z) atTop (𝓝 (G z)) := by
    simpa only [F,G,U,u,C, mul_one_div, div_mul_eq_mul_div, mul_comm (2*a) z]
      using (tendsto_scaled_clip_kernel (B := B) (m := m) (z := z) ha)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  have hF : ∀ l, Continuous (F l) := by
    intro l
    unfold F
    dsimp only
    fun_prop
  have hI : Integrable (fun _ : ℝ => U^2) μ := integrableOn_const measure_Ioc_lt_top.ne
  have hDom : ∀ᶠ l : ℝ in atTop, ∀ᵐ z ∂μ, ‖F l z‖ ≤ U^2 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
    have hyu : l*activeSupportEdge a l ≤ u := by
      let Q := activeSupportEdge a l
      have hroot : a*Q^2+2*a*l*Q = 1 := activeSupportEdge_equation ha hl
      apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
      have hnonneg := mul_nonneg ha.le (sq_nonneg Q)
      change l*Q*(2*a) ≤ 1
      nlinarith only [hroot,hnonneg]
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))] with z hz
    have hz0 : 0 ≤ z := hz.1.le
    have hinner : m*(l*activeSupportEdge a l-z*l⁻¹^2) -
        √(z*(2*a+a*(2*(l*activeSupportEdge a l)*l⁻¹^2-z*l⁻¹^4))/B) ≤ U := by
      apply (sub_le_self _ (Real.sqrt_nonneg _)).trans
      apply mul_le_mul_of_nonneg_left _ hm.le
      exact (sub_le_self _ (mul_nonneg hz0 (sq_nonneg _))).trans hyu
    dsimp only [F]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le hU.le hinner) 2
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (fun _ : ℝ => U^2)
    (Eventually.of_forall fun l => (hF l).aestronglyMeasurable) hDom hI
    (Eventually.of_forall hpoint)
  change Tendsto (fun l => ∫ z in Ioc 0 T, F l z) atTop (𝓝 (∫ z in Ioc 0 T, G z)) at hlim
  have hG : (∫ z in Ioc 0 T, G z) = U^4/(6*C) := by
    rw [← intervalIntegral.integral_of_le hT]
    exact active_quintic_limit_moment hU hC
  rw [hG] at hlim
  change Tendsto (fun l => ∫ z in 0..T, F l z) _ _
  simpa only [intervalIntegral.integral_of_le hT] using hlim

private theorem tendsto_active_thin_tail_quintic {a B m : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hm : 0 < m) :
    Tendsto (fun l : ℝ =>
      l^5*(∫ q in 0..activeSupportEdge a l,
        (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2))
      atTop (𝓝 (B*m^4/(192*a^5))) := by
  let u := 1/(2*a)
  let U := m*u
  let C := 2*a/B
  let T := U^2/C
  have hu : 0 < u := by dsimp [u]; positivity
  have hU : 0 < U := mul_pos hm hu
  have hC : 0 < C := by dsimp [C]; positivity
  have hT : 0 ≤ T := div_nonneg (sq_nonneg _) hC.le
  have hlim := tendsto_scaled_clip_integral ha hB hm
  have hconst : U^4/(6*C) = B*m^4/(192*a^5) := by
    dsimp [U,u,C]
    field_simp [ha.ne',hB.ne']
    ring
  change Tendsto _ atTop (𝓝 (U^4/(6*C))) at hlim
  rw [hconst] at hlim
  apply hlim.congr'
  have hy := tendsto_mul_activeSupportEdge ha
  have hsmall : Tendsto (fun l : ℝ => T*l⁻¹^2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_mul T
  have hhalf : 0 < u/2 := by positivity
  have hhalf' : u/2 < u := by linarith only [hu]
  filter_upwards [eventually_gt_atTop (0:ℝ), hy.eventually_const_lt hhalf',
    hsmall.eventually_lt_const hhalf] with l hl hylo hzhi
  let Q := activeSupportEdge a l
  let A := Q-T/l^3
  let loss (q : ℝ) := (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2
  have hQ : 0 < Q := activeSupportEdge_pos ha hl
  have hroot : a*Q^2+2*a*l*Q = 1 := activeSupportEdge_equation ha hl
  have hyhi : l*Q ≤ u := by
    apply (le_div_iff₀ (show 0 < 2*a by positivity)).2
    have hnonneg := mul_nonneg ha.le (sq_nonneg Q)
    nlinarith only [hroot,hnonneg]
  have hA : 0 ≤ A := by
    change 0 ≤ Q-T/l^3
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (pow_pos hl 3)).2
    have ht : T*l⁻¹^2 ≤ l*Q := (hzhi.trans hylo).le
    rw [inv_pow, ← div_eq_mul_inv] at ht
    have h := (div_le_iff₀ (pow_pos hl 2)).1 ht
    convert h using 1
    ring
  have hAQ : A ≤ Q := sub_le_self _ (div_nonneg hT (pow_nonneg hl.le 3))
  have henergy (q : ℝ) :
      1-a*q^2-2*a*l*q = (Q-q)*(a*(Q+q)+2*a*l) := by
    linear_combination -hroot
  have hwidth : (m*Q)^2 ≤ (T/l^3)*(2*a*l)/B := by
    have hmul : m*(l*Q) ≤ U := mul_le_mul_of_nonneg_left hyhi hm.le
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ m*(l*Q)) hmul 2
    have hcalc : (T/l^3)*(2*a*l)/B * l^2 = U^2 := by
      dsimp [T,C]
      field_simp [hl.ne',ha.ne',hB.ne']
    apply (le_of_mul_le_mul_right _ (pow_pos hl 2))
    rw [hcalc]
    convert hs using 1
    ring
  have hzero : (∫ q in 0..A, loss q) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := 0) (b := A) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro q hq
    rw [uIcc_of_le hA] at hq
    have hqQ : q ≤ Q := hq.2.trans hAQ
    have hdiff : T/l^3 ≤ Q-q := by
      have h := hq.2
      change q ≤ Q-T/l^3 at h
      linarith only [h]
    have hsq : (m*Q)^2 ≤ (1-a*q^2-2*a*l*q)/B := by
      rw [henergy]
      apply hwidth.trans
      gcongr
      exact le_add_of_nonneg_left (mul_nonneg ha.le (add_nonneg hQ.le hq.1))
    have hradius : m*Q ≤ √((1-a*q^2-2*a*l*q)/B) :=
      (Real.le_sqrt (by positivity) ((sq_nonneg _).trans hsq)).2 hsq
    have hqrad : m*q ≤ √((1-a*q^2-2*a*l*q)/B) :=
      (mul_le_mul_of_nonneg_left hqQ hm.le).trans hradius
    simp [loss, max_eq_left (sub_nonpos.mpr hqrad)]
  have hcont : Continuous loss := by unfold loss; fun_prop
  have htrunc : (∫ q in 0..Q, loss q) = ∫ q in A..Q, loss q := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 A) (hcont.intervalIntegrable A Q), hzero, zero_add]
  have hsubst : (∫ z in 0..T, loss (Q-z/l^3)) = l^3 * ∫ q in A..Q, loss q := by
    let f (x : ℝ) := loss (Q-x)
    change (∫ z in (0:ℝ)..T, f (z/l^3)) = _
    rw [intervalIntegral.integral_comp_div f (pow_ne_zero _ hl.ne'), zero_div, smul_eq_mul]
    dsimp [f]
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
  let F (z : ℝ) :=
    (max 0 (m*(l*Q-z*l⁻¹^2)-√(z*(2*a+a*(2*(l*Q)*l⁻¹^2-z*l⁻¹^4))/B)))^2
  have hscaled (z : ℝ) : F z = l^2*loss (Q-z/l^3) := by
    let q := Q-z/l^3
    let R := (1-a*q^2-2*a*l*q)/B
    let R' := z*(2*a+a*(2*(l*Q)*l⁻¹^2-z*l⁻¹^4))/B
    have hq : l*q = l*Q-z*l⁻¹^2 := by
      dsimp [q]
      field_simp [hl.ne']
    have hr : l^2*R = R' := by
      dsimp [R,R']
      rw [henergy]
      dsimp [q]
      field_simp [hl.ne',hB.ne']
      ring
    have hrootScale : √R' = l*√R := by
      rw [← hr, Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl.le]
    change (max 0 (m*(l*Q-z*l⁻¹^2)-√R'))^2 = l^2*(max 0 (m*q-√R))^2
    rw [← hq,hrootScale,show m*(l*q)-l*√R = l*(m*q-√R) by ring]
    have hmax := mul_max_of_nonneg (0:ℝ) (m*q-√R) hl.le
    rw [mul_zero] at hmax
    rw [← hmax,mul_pow]
  change (∫ z in 0..T, F z) = l^5*(∫ q in 0..Q, loss q)
  simp_rw [hscaled]
  rw [intervalIntegral.integral_const_mul,hsubst,htrunc]
  ring

/-- The fifth-order correction to the tilted contact profile. -/
theorem contact_profile_active_quintic {H D k G : ℝ}
    (hH : 0 < H) (hD : 0 < D) :
    let c3 := k*(H+D)*(H-D)/(3*G*H^2*D^2)
    Tendsto (fun l : ℝ => l^5*(contactProfileMass H D k G (-l)-2*k/(G*H*l)-c3/l^3))
      atTop (𝓝 (k*(H+D)^2*(3*D^2-6*H*D-H^2)/(24*G*H^3*D^4))) := by
  intro c3
  by_cases hG : G = 0
  · subst G
    simpa [c3, contactProfileMass] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
  let B := H+D
  let a := H*D/B
  let m := H/B
  let β := 8*D*k/G
  have hB : 0 < B := add_pos hH hD
  have ha : 0 < a := by change 0 < H*D/B; positivity
  have hm : 0 < m := div_pos hH hB
  have hmain := active_polynomial_quintic (m := m) ha hB
  have htail := tendsto_active_thin_tail_quintic ha hB hm
  have hlim := (hmain.sub htail).const_mul β
  have hc5 :
      β*(1/(64*B*a^3)-m^2/(32*a^4)-B*m^4/(192*a^5)) =
        k*(H+D)^2*(3*D^2-6*H*D-H^2)/(24*G*H^3*D^4) := by
    dsimp [β,m,a,B]
    field_simp [hH.ne',hD.ne',hG,(add_pos hH hD).ne']
    ring
  rw [hc5] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  let Q := activeSupportEdge a l
  let f (q : ℝ) := (1-a*q^2-2*a*l*q)/B+(m*q)^2
  let loss (q : ℝ) := (max 0 (m*q-√((1-a*q^2-2*a*l*q)/B)))^2
  have hlead : β*(1/(4*a*B*l)) = 2*k/(G*H*l) := by
    dsimp [β,a,B]
    field_simp [hH.ne',hD.ne',hG,hl.ne',(add_pos hH hD).ne']
    ring
  have hc3 : β*((m^2-a/B)/(24*a^3)) = c3 := by
    dsimp [β,m,a,B,c3]
    field_simp [hH.ne',hD.ne',hG,(add_pos hH hD).ne']
    ring
  have hF : Continuous f := by unfold f; fun_prop
  have hLoss : Continuous loss := by unfold loss; fun_prop
  have hI : (∫ q in 0..Q, f q) = Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3 :=
    active_core_integral a B l m Q hB.ne'
  have hMass : contactProfileMass H D k G (-l) =
      β*((∫ q in 0..Q, f q)-(∫ q in 0..Q, loss q)) := by
    rw [active_profile_sections hH hD hl]
    change β * (∫ q in 0..Q, f q-loss q) = _
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable 0 Q)
      (hLoss.intervalIntegrable 0 Q)]
  change β*(l^5*(Q/B-a*l*Q^2/B+(m^2-a/B)*Q^3/3-1/(4*a*B*l)-
      (m^2-a/B)/(24*a^3*l^3))-l^5*(∫ q in 0..Q, loss q)) =
    l^5*(contactProfileMass H D k G (-l)-2*k/(G*H*l)-c3/l^3)
  rw [hMass, hI, ← hlead, ← hc3]
  ring

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactProfileActiveQuintic
