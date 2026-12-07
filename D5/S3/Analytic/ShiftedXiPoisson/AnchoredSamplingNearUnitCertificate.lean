/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitCertificate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.Mul]
   utility: none
   digest: Rational enclosures certify the derivative signs and curvature near unit scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate

open Set Filter
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)

private def R (r : ℝ) : ℝ := 1 / (r^2*(1-r))
private def H (r : ℝ) : ℝ := 1/(1-r)-2/r
private def Rr (r : ℝ) : ℝ := R r * H r
private def Rrr (r : ℝ) : ℝ := R r * (H r^2+1/(1-r)^2+2/r^2)
private def E (t r s : ℝ) : ℝ := (1+s)*R r - t/(4*r)
private def Er (t r s : ℝ) : ℝ := (1+s)*Rr r-t*R r/(2*s)+t/(4*r^2)
private def Et (r s : ℝ) : ℝ := -r*R r/(2*s)-1/(4*r)
private def Err (t r s : ℝ) : ℝ :=
  (1+s)*Rrr r-t*Rr r/s-t^2*R r/(4*s^3)-t/(2*r^3)
private def Ert (t r s : ℝ) : ℝ :=
  -(R r+r*Rr r)/(2*s)-t*r*R r/(4*s^3)+1/(4*r^2)

private theorem root_r {t r : ℝ} (hs : 0 < 1-t*r) :
    HasDerivAt (fun x : ℝ => Real.sqrt (1-t*x)) (-t/(2*Real.sqrt (1-t*r))) r := by
  have hlin := (hasDerivAt_const r (1:ℝ)).fun_sub ((hasDerivAt_id r).const_mul t)
  simpa [Function.comp_def,id_eq,div_eq_mul_inv,mul_comm,neg_div] using
    (Real.hasDerivAt_sqrt hs.ne').comp r hlin

private theorem root_t {t r : ℝ} (hs : 0 < 1-t*r) :
    HasDerivAt (fun x : ℝ => Real.sqrt (1-x*r)) (-r/(2*Real.sqrt (1-t*r))) t := by
  have hlin := (hasDerivAt_const t (1:ℝ)).fun_sub ((hasDerivAt_id t).mul_const r)
  simpa [Function.comp_def,id_eq,div_eq_mul_inv,mul_comm,neg_div] using
    (Real.hasDerivAt_sqrt hs.ne').comp t hlin

private theorem R_deriv {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt R (Rr r) r := by
  have hx := hasDerivAt_id r
  have hu := (hasDerivAt_const r (1:ℝ)).fun_sub hx
  have hd := (hx.pow 2).fun_mul hu
  have hn : id r ^ 2 * (1 - id r) ≠ 0 := by
    dsimp
    positivity [hr.1, sub_pos.mpr hr.2]
  have hh := (hasDerivAt_const r (1:ℝ)).fun_div hd hn
  convert hh using 1
  · rfl
  · unfold Rr R H
    simp only [Pi.pow_apply, id_eq]
    field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne']
    ring

private theorem F_radial {t r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < 1-t*r) :
    HasDerivAt (normalizedCost t) (Er t r (Real.sqrt (1-t*r))) r := by
  have h₁ := ((root_r hs).const_add 1).fun_mul (R_deriv hr)
  have h₂ := (hasDerivAt_const r t).fun_div ((hasDerivAt_id r).const_mul (4:ℝ))
    (by simpa using mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hr.1.ne')
  have hh := h₁.fun_sub h₂
  convert hh using 1
  · ext x
    simp [normalizedCost,R,div_eq_mul_inv]
  · unfold Er
    simp only [Pi.pow_apply, id_eq]
    field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne', (Real.sqrt_pos.2 hs).ne']
    ring

private theorem F_scale {t r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < 1-t*r) :
    HasDerivAt (fun u => normalizedCost u r) (Et r (Real.sqrt (1-t*r))) t := by
  have h₁ := ((root_t hs).const_add 1).mul_const (R r)
  have h₂ := (hasDerivAt_id t).div_const (4*r)
  convert h₁.fun_sub h₂ using 1
  · ext u
    simp [normalizedCost,R,div_eq_mul_inv]
  · unfold Et
    field_simp [hr.1.ne', (Real.sqrt_pos.2 hs).ne']


private theorem Rr_deriv {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Rr (Rrr r) r := by
  have hu := (hasDerivAt_const r (1:ℝ)).fun_sub (hasDerivAt_id r)
  have hi := (hasDerivAt_const r (1:ℝ)).fun_div hu (sub_pos.mpr hr.2).ne'
  have hj := (hasDerivAt_const r (2:ℝ)).fun_div (hasDerivAt_id r) hr.1.ne'
  have h := (R_deriv hr).fun_mul (hi.fun_sub hj)
  convert h using 1
  · rfl
  · unfold Rrr Rr H
    simp only [Pi.pow_apply, id_eq]
    field_simp [hr.1.ne', (sub_pos.mpr hr.2).ne']
    ring

private theorem F_radial_radial {t r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < 1-t*r) :
    HasDerivAt (deriv (normalizedCost t)) (Err t r (Real.sqrt (1-t*r))) r := by
  have hsqr := root_r hs
  have h₁ := (hsqr.const_add 1).fun_mul (Rr_deriv hr)
  have h₂ := ((R_deriv hr).const_mul t).fun_div (hsqr.const_mul 2)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Real.sqrt_pos.2 hs).ne')
  have h₃ := (hasDerivAt_const r t).fun_div (((hasDerivAt_id r).pow 2).const_mul (4:ℝ))
    (by simpa using mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) (pow_ne_zero 2 hr.1.ne'))
  have h := (h₁.fun_sub h₂).fun_add h₃
  have heq : (fun x => Er t x (Real.sqrt (1-t*x))) =ᶠ[𝓝 r] deriv (normalizedCost t) := by
    have hp : ∀ᶠ x in 𝓝 r, 0 < 1-t*x :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).eventually (lt_mem_nhds hs)
    filter_upwards [isOpen_Ioo.mem_nhds hr,hp] with x hx hpos
    exact (F_radial hx hpos).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ heq.symm
  convert h using 1
  · rfl
  · unfold Err
    simp only [Pi.pow_apply, id_eq]
    field_simp [hr.1.ne', (Real.sqrt_pos.2 hs).ne']
    ring

private theorem F_radial_scale {t r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (hs : 0 < 1-t*r) :
    HasDerivAt (fun u => deriv (normalizedCost u) r) (Ert t r (Real.sqrt (1-t*r))) t := by
  have hsqr := root_t hs
  have h₁ := (hsqr.const_add 1).mul_const (Rr r)
  have h₂ := ((hasDerivAt_id t).mul_const (R r)).fun_div (hsqr.const_mul 2)
    (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (Real.sqrt_pos.2 hs).ne')
  have h₃ := (hasDerivAt_id t).div_const (4*r^2)
  have h := (h₁.fun_sub h₂).fun_add h₃
  have heq : (fun u => Er u r (Real.sqrt (1-u*r))) =ᶠ[𝓝 t]
      (fun u => deriv (normalizedCost u) r) := by
    have hp : ∀ᶠ u in 𝓝 t, 0 < 1-u*r :=
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).eventually (lt_mem_nhds hs)
    filter_upwards [hp] with u hpos
    exact (F_radial hr hpos).deriv.symm
  apply HasDerivAt.congr_of_eventuallyEq _ heq.symm
  convert h using 1
  · rfl
  · unfold Ert
    simp only [Pi.pow_apply, id_eq]
    field_simp [hr.1.ne', (Real.sqrt_pos.2 hs).ne']
    ring

private theorem positive_rad {t r : ℝ} (ht : t ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < 1 - t*r := by
  have h := mul_le_mul_of_nonneg_right ht hr.1.le
  linarith [hr.2]

private theorem sqrt_in_box {x l h : ℝ} (hx : 0 ≤ x) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hs : x ∈ Icc (l^2) (h^2)) : Real.sqrt x ∈ Icc l h := by
  exact ⟨(Real.le_sqrt hl hx).2 hs.1, (Real.sqrt_le_left hh).2 hs.2⟩


/- Exact interval arithmetic over the reals. Closed rational endpoint comparisons
   are discharged by norm_num. Each reciprocal is formed on a positive interval. -/
private theorem box_widen {x l u l' u' : ℝ} (hl : l' ≤ l) (hu : u ≤ u')
    (hx : x ∈ Icc l u) : x ∈ Icc l' u' :=
  ⟨hl.trans hx.1, hx.2.trans hu⟩

private theorem box_point (x : ℝ) : x ∈ Icc x x := ⟨le_rfl, le_rfl⟩

private theorem box_add {x y l u p q : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc p q) :
    x + y ∈ Icc (l + p) (u + q) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem box_sub {x y l u p q : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc p q) :
    x - y ∈ Icc (l - q) (u - p) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem box_neg {x l u : ℝ} (hx : x ∈ Icc l u) : -x ∈ Icc (-u) (-l) :=
  ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem box_fixed_mul {x l u c : ℝ} (hx : x ∈ Icc l u) :
    c * x ∈ Icc (min (c * l) (c * u)) (max (c * l) (c * u)) := by
  obtain hc | hc := le_total 0 c
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left hx.1 hc),
      (mul_le_mul_of_nonneg_left hx.2 hc).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hx.2 hc),
      (mul_le_mul_of_nonpos_left hx.1 hc).trans (le_max_left ..)⟩

private theorem box_mul {x y l u p q : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc p q) :
    x * y ∈ Icc (min (min (l * p) (l * q)) (min (u * p) (u * q)))
      (max (max (l * p) (l * q)) (max (u * p) (u * q))) := by
  have hleft := box_fixed_mul (c := l) hy
  have hright := box_fixed_mul (c := u) hy
  obtain h | h := le_total 0 y
  · exact ⟨(min_le_left ..).trans (hleft.1.trans (mul_le_mul_of_nonneg_right hx.1 h)),
      (mul_le_mul_of_nonneg_right hx.2 h).trans (hright.2.trans (le_max_right ..))⟩
  · exact ⟨(min_le_right ..).trans (hright.1.trans (mul_le_mul_of_nonpos_right hx.2 h)),
      (mul_le_mul_of_nonpos_right hx.1 h).trans (hleft.2.trans (le_max_left ..))⟩

private theorem box_reciprocal {x l u : ℝ} (hl : 0 < l) (hx : x ∈ Icc l u) :
    1 / x ∈ Icc (1 / u) (1 / l) :=
  ⟨one_div_le_one_div_of_le (hl.trans_le hx.1) hx.2, one_div_le_one_div_of_le hl hx.1⟩

private theorem box_div {x y l u p q : ℝ} (hx : x ∈ Icc l u) (hy : y ∈ Icc p q)
    (hp : 0 < p) :
    x / y ∈ Icc (min (min (l * (1 / q)) (l * (1 / p))) (min (u * (1 / q)) (u * (1 / p))))
      (max (max (l * (1 / q)) (l * (1 / p))) (max (u * (1 / q)) (u * (1 / p)))) := by
  simpa only [div_eq_mul_inv, one_mul] using box_mul hx (box_reciprocal hp hy)

private theorem box_pow {x l u : ℝ} (hx : x ∈ Icc l u) (hl : 0 ≤ l) (n : ℕ) :
    x ^ n ∈ Icc (l ^ n) (u ^ n) :=
  ⟨pow_le_pow_left₀ hl hx.1 n, pow_le_pow_left₀ (hl.trans hx.1) hx.2 n⟩

private theorem box_sq_nonpos {x l u : ℝ} (hx : x ∈ Icc l u) (hu : u ≤ 0) :
    x ^ 2 ∈ Icc (u ^ 2) (l ^ 2) := by
  simpa only [neg_sq] using box_pow (box_neg hx) (neg_nonneg.mpr hu) 2

local macro "enclose " proof:term : tactic =>
  `(tactic| (refine box_widen ?_ ?_ $proof <;> norm_num [min_def, max_def]))

/- The decimal bounds below are exact rationals. -/

private theorem cost_radial_lower_bound {t : ℝ} (ht : t ∈ Icc 0.9999 1) :
    Er t 0.70469 (Real.sqrt (1 - t * 0.70469)) ≤ -0.000045 := by
  have hATR : ((t * 0.70469) : ℝ) ∈ Icc (0.704619531) (0.70469) := by
    enclose box_mul ht (box_point (0.70469 : ℝ))
  have hARadicand : ((1 - (t * 0.70469)) : ℝ) ∈ Icc (0.29531) (0.295380469) := by
    enclose box_sub (box_point (1 : ℝ)) hATR
  let sA := Real.sqrt (1 - t * 0.70469)
  have hAS : (sA : ℝ) ∈ Icc (0.543424327) (0.543489162) := by
    apply sqrt_in_box (by linarith [hARadicand.1]) (by norm_num) (by norm_num)
    enclose hARadicand
  have hAOneSub : ((1 - 0.70469) : ℝ) ∈ Icc (0.29531) (0.29531) := by
    enclose box_sub (box_point (1 : ℝ)) (box_point (0.70469 : ℝ))
  have hASquare : ((0.70469 ^ 2) : ℝ) ∈ Icc (0.496587996) (0.496587997) := by
    enclose box_pow (box_point (0.70469 : ℝ)) (by norm_num) 2
  have hARDenom : (((0.70469 ^ 2) * (1 - 0.70469)) : ℝ) ∈ Icc (0.146647401) (0.146647402) := by
    enclose box_mul hASquare hAOneSub
  have hAReciprocal : ((1 / ((0.70469 ^ 2) * (1 - 0.70469))) : ℝ) ∈ Icc (6.819077504) (6.819077551) := by
    enclose box_reciprocal (by norm_num) hARDenom
  have hAR : (R 0.70469 : ℝ) ∈ Icc (6.819077504) (6.819077551) := hAReciprocal
  have hAOneAddS : ((1 + sA) : ℝ) ∈ Icc (1.543424327) (1.543489162) := by
    enclose box_add (box_point (1 : ℝ)) hAS
  have hAInvOneSub : ((1 / (1 - 0.70469)) : ℝ) ∈ Icc (3.386272053) (3.386272054) := by
    enclose box_div (box_point (1 : ℝ)) hAOneSub (by norm_num)
  have hATwoDiv : ((2 / 0.70469) : ℝ) ∈ Icc (2.838127403) (2.838127404) := by
    enclose box_div (box_point (2 : ℝ)) (box_point (0.70469 : ℝ)) (by norm_num)
  have hAHBounds : (((1 / (1 - 0.70469)) - (2 / 0.70469)) : ℝ) ∈ Icc (0.548144649) (0.548144651) := by
    enclose box_sub hAInvOneSub hATwoDiv
  have hAH : (H 0.70469 : ℝ) ∈ Icc (0.548144649) (0.548144651) := hAHBounds
  have hARrBounds : ((R 0.70469 * H 0.70469) : ℝ) ∈ Icc (3.737840844) (3.737840885) := by
    enclose box_mul hAR hAH
  have hARr : (Rr 0.70469 : ℝ) ∈ Icc (3.737840844) (3.737840885) := hARrBounds
  have hAFourSquare : ((4 * (0.70469 ^ 2)) : ℝ) ∈ Icc (1.986351984) (1.986351988) := by
    enclose box_mul (box_point (4 : ℝ)) hASquare
  have hAErMul : (((1 + sA) * Rr 0.70469) : ℝ) ∈ Icc (5.769074489) (5.769316896) := by
    enclose box_mul hAOneAddS hARr
  have hAErTR : ((t * R 0.70469) : ℝ) ∈ Icc (6.818395596) (6.819077551) := by
    enclose box_mul ht hAR
  have hAErTwoS : ((2 * sA) : ℝ) ∈ Icc (1.086848654) (1.086978324) := by
    enclose box_mul (box_point (2 : ℝ)) hAS
  have hAErRatio : (((t * R 0.70469) / (2 * sA)) : ℝ) ∈ Icc (6.272798128) (6.274173986) := by
    enclose box_div hAErTR hAErTwoS (by norm_num)
  have hAErDiff : ((((1 + sA) * Rr 0.70469) - ((t * R 0.70469) / (2 * sA))) : ℝ) ∈ Icc (-0.505099497) (-0.503481232) := by
    enclose box_sub hAErMul hAErRatio
  have hAErLast : ((t / (4 * (0.70469 ^ 2))) : ℝ) ∈ Icc (0.503385102) (0.503435448) := by
    enclose box_div ht hAFourSquare (by norm_num)
  have hAErBounds : (((((1 + sA) * Rr 0.70469) - ((t * R 0.70469) / (2 * sA))) + (t / (4 * (0.70469 ^ 2)))) : ℝ) ∈ Icc (-0.001714395) (-0.000045784) := by
    enclose box_add hAErDiff hAErLast
  have hAEr : (Er t 0.70469 sA : ℝ) ∈ Icc (-0.001714395) (-0.000045784) := hAErBounds
  exact le_trans hAEr.2 (by norm_num)

private theorem cost_radial_upper_bound {t : ℝ} (ht : t ∈ Icc 0.9999 1) :
    0.00123 ≤ Er t 0.70471 (Real.sqrt (1 - t * 0.70471)) := by
  have hATR : ((t * 0.70471) : ℝ) ∈ Icc (0.704639529) (0.70471) := by
    enclose box_mul ht (box_point (0.70471 : ℝ))
  have hARadicand : ((1 - (t * 0.70471)) : ℝ) ∈ Icc (0.29529) (0.295360471) := by
    enclose box_sub (box_point (1 : ℝ)) hATR
  let sA := Real.sqrt (1 - t * 0.70471)
  have hAS : (sA : ℝ) ∈ Icc (0.543405925) (0.543470764) := by
    apply sqrt_in_box (by linarith [hARadicand.1]) (by norm_num) (by norm_num)
    enclose hARadicand
  have hAOneSub : ((1 - 0.70471) : ℝ) ∈ Icc (0.29529) (0.29529) := by
    enclose box_sub (box_point (1 : ℝ)) (box_point (0.70471 : ℝ))
  have hASquare : ((0.70471 ^ 2) : ℝ) ∈ Icc (0.496616184) (0.496616185) := by
    enclose box_pow (box_point (0.70471 : ℝ)) (by norm_num) 2
  have hARDenom : (((0.70471 ^ 2) * (1 - 0.70471)) : ℝ) ∈ Icc (0.146645792) (0.146645794) := by
    enclose box_mul hASquare hAOneSub
  have hAReciprocal : ((1 / ((0.70471 ^ 2) * (1 - 0.70471))) : ℝ) ∈ Icc (6.819152276) (6.81915237) := by
    enclose box_reciprocal (by norm_num) hARDenom
  have hAR : (R 0.70471 : ℝ) ∈ Icc (6.819152276) (6.81915237) := hAReciprocal
  have hAOneAddS : ((1 + sA) : ℝ) ∈ Icc (1.543405925) (1.543470764) := by
    enclose box_add (box_point (1 : ℝ)) hAS
  have hAInvOneSub : ((1 / (1 - 0.70471)) : ℝ) ∈ Icc (3.386501405) (3.386501406) := by
    enclose box_div (box_point (1 : ℝ)) hAOneSub (by norm_num)
  have hATwoDiv : ((2 / 0.70471) : ℝ) ∈ Icc (2.838046856) (2.838046857) := by
    enclose box_div (box_point (2 : ℝ)) (box_point (0.70471 : ℝ)) (by norm_num)
  have hAHBounds : (((1 / (1 - 0.70471)) - (2 / 0.70471)) : ℝ) ∈ Icc (0.548454548) (0.54845455) := by
    enclose box_sub hAInvOneSub hATwoDiv
  have hAH : (H 0.70471 : ℝ) ∈ Icc (0.548454548) (0.54845455) := hAHBounds
  have hARrBounds : ((R 0.70471 * H 0.70471) : ℝ) ∈ Icc (3.739995079) (3.739995145) := by
    enclose box_mul hAR hAH
  have hARr : (Rr 0.70471 : ℝ) ∈ Icc (3.739995079) (3.739995145) := hARrBounds
  have hAFourSquare : ((4 * (0.70471 ^ 2)) : ℝ) ∈ Icc (1.986464736) (1.98646474) := by
    enclose box_mul (box_point (4 : ℝ)) hASquare
  have hAErMul : (((1 + sA) * Rr 0.70471) : ℝ) ∈ Icc (5.772330564) (5.772573164) := by
    enclose box_mul hAOneAddS hARr
  have hAErTR : ((t * R 0.70471) : ℝ) ∈ Icc (6.81847036) (6.81915237) := by
    enclose box_mul ht hAR
  have hAErTwoS : ((2 * sA) : ℝ) ∈ Icc (1.08681185) (1.086941528) := by
    enclose box_mul (box_point (2 : ℝ)) hAS
  have hAErRatio : (((t * R 0.70471) / (2 * sA)) : ℝ) ∈ Icc (6.273079263) (6.274455298) := by
    enclose box_div hAErTR hAErTwoS (by norm_num)
  have hAErDiff : ((((1 + sA) * Rr 0.70471) - ((t * R 0.70471) / (2 * sA))) : ℝ) ∈ Icc (-0.502124734) (-0.500506099) := by
    enclose box_sub hAErMul hAErRatio
  have hAErLast : ((t / (4 * (0.70471 ^ 2))) : ℝ) ∈ Icc (0.50335653) (0.503406873) := by
    enclose box_div ht hAFourSquare (by norm_num)
  have hAErBounds : (((((1 + sA) * Rr 0.70471) - ((t * R 0.70471) / (2 * sA))) + (t / (4 * (0.70471 ^ 2)))) : ℝ) ∈ Icc (0.001231796) (0.002900774) := by
    enclose box_add hAErDiff hAErLast
  have hAEr : (Er t 0.70471 sA : ℝ) ∈ Icc (0.001231796) (0.002900774) := hAErBounds
  exact le_trans (by norm_num) hAEr.1

private def quotientStationaryNumerator (t a b : ℝ) : ℝ :=
  Er t b (Real.sqrt (1 - t * b)) * (b - a) -
    2 * (E t b (Real.sqrt (1 - t * b)) - E t a (Real.sqrt (1 - t * a)))

private def quotientScaleDerivativeFormula (t a b : ℝ) : ℝ :=
  (Et b (Real.sqrt (1 - t * b)) - Et a (Real.sqrt (1 - t * a))) / (a - b)^2 +
    2 * (E t b (Real.sqrt (1 - t * b)) - E t a (Real.sqrt (1 - t * a))) *
      Ert t a (Real.sqrt (1 - t * a)) / ((a - b)^3 * Err t a (Real.sqrt (1 - t * a)))

private theorem quotient_stationary_signs_first_half {t a : ℝ} (ht : t ∈ Icc 0.9999 0.99995)
    (ha : a ∈ Icc 0.70469 0.70471) :
    0.00054 ≤ quotientStationaryNumerator t a 0.5875 ∧
      quotientStationaryNumerator t a 0.592 ≤ -0.00016 := by
  have hATR : ((t * a) : ℝ) ∈ Icc (0.704619531) (0.704674765) := by
    enclose box_mul ht ha
  have hARadicand : ((1 - (t * a)) : ℝ) ∈ Icc (0.295325235) (0.295380469) := by
    enclose box_sub (box_point (1 : ℝ)) hATR
  let sA := Real.sqrt (1 - t * a)
  have hAS : (sA : ℝ) ∈ Icc (0.543438345) (0.543489162) := by
    apply sqrt_in_box (by linarith [hARadicand.1]) (by norm_num) (by norm_num)
    enclose hARadicand
  have hAOneSub : ((1 - a) : ℝ) ∈ Icc (0.29529) (0.29531) := by
    enclose box_sub (box_point (1 : ℝ)) ha
  have hASquare : ((a ^ 2) : ℝ) ∈ Icc (0.496587996) (0.496616185) := by
    enclose box_pow ha (by norm_num) 2
  have hARDenom : (((a ^ 2) * (1 - a)) : ℝ) ∈ Icc (0.146637469) (0.146655726) := by
    enclose box_mul hASquare hAOneSub
  have hAReciprocal : ((1 / ((a ^ 2) * (1 - a))) : ℝ) ∈ Icc (6.818690461) (6.819539418) := by
    enclose box_reciprocal (by norm_num) hARDenom
  have hAR : (R a : ℝ) ∈ Icc (6.818690461) (6.819539418) := hAReciprocal
  have hAOneAddS : ((1 + sA) : ℝ) ∈ Icc (1.543438345) (1.543489162) := by
    enclose box_add (box_point (1 : ℝ)) hAS
  have hAEMul : (((1 + sA) * R a) : ℝ) ∈ Icc (10.52422832) (10.525885182) := by
    enclose box_mul hAOneAddS hAR
  have hAEFourRadius : ((4 * a) : ℝ) ∈ Icc (2.81876) (2.81884) := by
    enclose box_mul (box_point (4 : ℝ)) ha
  have hAERatio : ((t / (4 * a)) : ℝ) ∈ Icc (0.354720381) (0.354748188) := by
    enclose box_div ht hAEFourRadius (by norm_num)
  have hAEBounds : ((((1 + sA) * R a) - (t / (4 * a))) : ℝ) ∈ Icc (10.169480132) (10.171164801) := by
    enclose box_sub hAEMul hAERatio
  have hAE : (E t a sA : ℝ) ∈ Icc (10.169480132) (10.171164801) := hAEBounds
  have hLowerTR : ((t * 0.5875) : ℝ) ∈ Icc (0.58744125) (0.587470625) := by
    enclose box_mul ht (box_point (0.5875 : ℝ))
  have hLowerRadicand : ((1 - (t * 0.5875)) : ℝ) ∈ Icc (0.412529375) (0.41255875) := by
    enclose box_sub (box_point (1 : ℝ)) hLowerTR
  let sLower := Real.sqrt (1 - t * 0.5875)
  have hLowerS : (sLower : ℝ) ∈ Icc (0.642284496) (0.642307365) := by
    apply sqrt_in_box (by linarith [hLowerRadicand.1]) (by norm_num) (by norm_num)
    enclose hLowerRadicand
  have hLowerOneSub : ((1 - 0.5875) : ℝ) ∈ Icc (0.4125) (0.4125) := by
    enclose box_sub (box_point (1 : ℝ)) (box_point (0.5875 : ℝ))
  have hLowerSquare : ((0.5875 ^ 2) : ℝ) ∈ Icc (0.34515625) (0.34515625) := by
    enclose box_pow (box_point (0.5875 : ℝ)) (by norm_num) 2
  have hLowerRDenom : (((0.5875 ^ 2) * (1 - 0.5875)) : ℝ) ∈ Icc (0.142376953) (0.142376954) := by
    enclose box_mul hLowerSquare hLowerOneSub
  have hLowerReciprocal : ((1 / ((0.5875 ^ 2) * (1 - 0.5875))) : ℝ) ∈ Icc (7.02360861) (7.02360866) := by
    enclose box_reciprocal (by norm_num) hLowerRDenom
  have hLowerR : (R 0.5875 : ℝ) ∈ Icc (7.02360861) (7.02360866) := hLowerReciprocal
  have hLowerOneAddS : ((1 + sLower) : ℝ) ∈ Icc (1.642284496) (1.642307365) := by
    enclose box_add (box_point (1 : ℝ)) hLowerS
  have hLowerInvOneSub : ((1 / (1 - 0.5875)) : ℝ) ∈ Icc (2.424242424) (2.424242425) := by
    enclose box_div (box_point (1 : ℝ)) hLowerOneSub (by norm_num)
  have hLowerTwoDiv : ((2 / 0.5875) : ℝ) ∈ Icc (3.404255319) (3.40425532) := by
    enclose box_div (box_point (2 : ℝ)) (box_point (0.5875 : ℝ)) (by norm_num)
  have hLowerHBounds : (((1 / (1 - 0.5875)) - (2 / 0.5875)) : ℝ) ∈ Icc (-0.980012896) (-0.980012894) := by
    enclose box_sub hLowerInvOneSub hLowerTwoDiv
  have hLowerH : (H 0.5875 : ℝ) ∈ Icc (-0.980012896) (-0.980012894) := hLowerHBounds
  have hLowerRrBounds : ((R 0.5875 * H 0.5875) : ℝ) ∈ Icc (-6.883227064) (-6.883227) := by
    enclose box_mul hLowerR hLowerH
  have hLowerRr : (Rr 0.5875 : ℝ) ∈ Icc (-6.883227064) (-6.883227) := hLowerRrBounds
  have hLowerFourSquare : ((4 * (0.5875 ^ 2)) : ℝ) ∈ Icc (1.380625) (1.380625) := by
    enclose box_mul (box_point (4 : ℝ)) hLowerSquare
  have hLowerEMul : (((1 + sLower) * R 0.5875) : ℝ) ∈ Icc (11.534763526) (11.534924232) := by
    enclose box_mul hLowerOneAddS hLowerR
  have hLowerEFourRadius : ((4 * 0.5875) : ℝ) ∈ Icc (2.35) (2.35) := by
    enclose box_mul (box_point (4 : ℝ)) (box_point (0.5875 : ℝ))
  have hLowerERatio : ((t / (4 * 0.5875)) : ℝ) ∈ Icc (0.425489361) (0.425510639) := by
    enclose box_div ht hLowerEFourRadius (by norm_num)
  have hLowerEBounds : ((((1 + sLower) * R 0.5875) - (t / (4 * 0.5875))) : ℝ) ∈ Icc (11.109252887) (11.109434871) := by
    enclose box_sub hLowerEMul hLowerERatio
  have hLowerE : (E t 0.5875 sLower : ℝ) ∈ Icc (11.109252887) (11.109434871) := hLowerEBounds
  have hLowerErMul : (((1 + sLower) * Rr 0.5875) : ℝ) ∈ Icc (-11.304374503) (-11.304216984) := by
    enclose box_mul hLowerOneAddS hLowerRr
  have hLowerErTR : ((t * R 0.5875) : ℝ) ∈ Icc (7.022906249) (7.02325748) := by
    enclose box_mul ht hLowerR
  have hLowerErTwoS : ((2 * sLower) : ℝ) ∈ Icc (1.284568992) (1.28461473) := by
    enclose box_mul (box_point (2 : ℝ)) hLowerS
  have hLowerErRatio : (((t * R 0.5875) / (2 * sLower)) : ℝ) ∈ Icc (5.466935794) (5.467403872) := by
    enclose box_div hLowerErTR hLowerErTwoS (by norm_num)
  have hLowerErDiff : ((((1 + sLower) * Rr 0.5875) - ((t * R 0.5875) / (2 * sLower))) : ℝ) ∈ Icc (-16.771778375) (-16.771152778) := by
    enclose box_sub hLowerErMul hLowerErRatio
  have hLowerErLast : ((t / (4 * (0.5875 ^ 2))) : ℝ) ∈ Icc (0.724237211) (0.724273427) := by
    enclose box_div ht hLowerFourSquare (by norm_num)
  have hLowerErBounds : (((((1 + sLower) * Rr 0.5875) - ((t * R 0.5875) / (2 * sLower))) + (t / (4 * (0.5875 ^ 2)))) : ℝ) ∈ Icc (-16.047541164) (-16.046879351) := by
    enclose box_add hLowerErDiff hLowerErLast
  have hLowerEr : (Er t 0.5875 sLower : ℝ) ∈ Icc (-16.047541164) (-16.046879351) := hLowerErBounds
  have hLowerDelta : ((0.5875 - a) : ℝ) ∈ Icc (-0.11721) (-0.11719) := by
    enclose box_sub (box_point (0.5875 : ℝ)) ha
  have hLowerCostDiff : ((E t 0.5875 sLower - E t a sA) : ℝ) ∈ Icc (0.938088086) (0.939954739) := by
    enclose box_sub hLowerE hAE
  have hLowerRadialMul : ((Er t 0.5875 sLower * (0.5875 - a)) : ℝ) ∈ Icc (1.880533791) (1.8809323) := by
    enclose box_mul hLowerEr hLowerDelta
  have hLowerDoubleDiff : ((2 * (E t 0.5875 sLower - E t a sA)) : ℝ) ∈ Icc (1.876176172) (1.879909478) := by
    enclose box_mul (box_point (2 : ℝ)) hLowerCostDiff
  have hLowerNumerator : (((Er t 0.5875 sLower * (0.5875 - a)) - (2 * (E t 0.5875 sLower - E t a sA))) : ℝ) ∈ Icc (0.000624313) (0.004756128) := by
    enclose box_sub hLowerRadialMul hLowerDoubleDiff
  have hUpperTR : ((t * 0.592) : ℝ) ∈ Icc (0.5919408) (0.5919704) := by
    enclose box_mul ht (box_point (0.592 : ℝ))
  have hUpperRadicand : ((1 - (t * 0.592)) : ℝ) ∈ Icc (0.4080296) (0.4080592) := by
    enclose box_sub (box_point (1 : ℝ)) hUpperTR
  let sUpper := Real.sqrt (1 - t * 0.592)
  have hUpperS : (sUpper : ℝ) ∈ Icc (0.638771946) (0.638795116) := by
    apply sqrt_in_box (by linarith [hUpperRadicand.1]) (by norm_num) (by norm_num)
    enclose hUpperRadicand
  have hUpperOneSub : ((1 - 0.592) : ℝ) ∈ Icc (0.408) (0.408) := by
    enclose box_sub (box_point (1 : ℝ)) (box_point (0.592 : ℝ))
  have hUpperSquare : ((0.592 ^ 2) : ℝ) ∈ Icc (0.350464) (0.350464) := by
    enclose box_pow (box_point (0.592 : ℝ)) (by norm_num) 2
  have hUpperRDenom : (((0.592 ^ 2) * (1 - 0.592)) : ℝ) ∈ Icc (0.142989312) (0.142989312) := by
    enclose box_mul hUpperSquare hUpperOneSub
  have hUpperReciprocal : ((1 / ((0.592 ^ 2) * (1 - 0.592))) : ℝ) ∈ Icc (6.993529698) (6.993529699) := by
    enclose box_reciprocal (by norm_num) hUpperRDenom
  have hUpperR : (R 0.592 : ℝ) ∈ Icc (6.993529698) (6.993529699) := hUpperReciprocal
  have hUpperOneAddS : ((1 + sUpper) : ℝ) ∈ Icc (1.638771946) (1.638795116) := by
    enclose box_add (box_point (1 : ℝ)) hUpperS
  have hUpperInvOneSub : ((1 / (1 - 0.592)) : ℝ) ∈ Icc (2.450980392) (2.450980393) := by
    enclose box_div (box_point (1 : ℝ)) hUpperOneSub (by norm_num)
  have hUpperTwoDiv : ((2 / 0.592) : ℝ) ∈ Icc (3.378378378) (3.378378379) := by
    enclose box_div (box_point (2 : ℝ)) (box_point (0.592 : ℝ)) (by norm_num)
  have hUpperHBounds : (((1 / (1 - 0.592)) - (2 / 0.592)) : ℝ) ∈ Icc (-0.927397987) (-0.927397985) := by
    enclose box_sub hUpperInvOneSub hUpperTwoDiv
  have hUpperH : (H 0.592 : ℝ) ∈ Icc (-0.927397987) (-0.927397985) := hUpperHBounds
  have hUpperRrBounds : ((R 0.592 * H 0.592) : ℝ) ∈ Icc (-6.485785365) (-6.485785349) := by
    enclose box_mul hUpperR hUpperH
  have hUpperRr : (Rr 0.592 : ℝ) ∈ Icc (-6.485785365) (-6.485785349) := hUpperRrBounds
  have hUpperFourSquare : ((4 * (0.592 ^ 2)) : ℝ) ∈ Icc (1.401856) (1.401856) := by
    enclose box_mul (box_point (4 : ℝ)) hUpperSquare
  have hUpperEMul : (((1 + sUpper) * R 0.592) : ℝ) ∈ Icc (11.460800272) (11.460962315) := by
    enclose box_mul hUpperOneAddS hUpperR
  have hUpperEFourRadius : ((4 * 0.592) : ℝ) ∈ Icc (2.368) (2.368) := by
    enclose box_mul (box_point (4 : ℝ)) (box_point (0.592 : ℝ))
  have hUpperERatio : ((t / (4 * 0.592)) : ℝ) ∈ Icc (0.422255067) (0.422276183) := by
    enclose box_div ht hUpperEFourRadius (by norm_num)
  have hUpperEBounds : ((((1 + sUpper) * R 0.592) - (t / (4 * 0.592))) : ℝ) ∈ Icc (11.038524089) (11.038707248) := by
    enclose box_sub hUpperEMul hUpperERatio
  have hUpperE : (E t 0.592 sUpper : ℝ) ∈ Icc (11.038524089) (11.038707248) := hUpperEBounds
  have hUpperErMul : (((1 + sUpper) * Rr 0.592) : ℝ) ∈ Icc (-10.62887338) (-10.628723077) := by
    enclose box_mul hUpperOneAddS hUpperRr
  have hUpperErTR : ((t * R 0.592) : ℝ) ∈ Icc (6.992830345) (6.993180023) := by
    enclose box_mul ht hUpperR
  have hUpperErTwoS : ((2 * sUpper) : ℝ) ∈ Icc (1.277543892) (1.277590232) := by
    enclose box_mul (box_point (2 : ℝ)) hUpperS
  have hUpperErRatio : (((t * R 0.592) / (2 * sUpper)) : ℝ) ∈ Icc (5.473453201) (5.47392545) := by
    enclose box_div hUpperErTR hUpperErTwoS (by norm_num)
  have hUpperErDiff : ((((1 + sUpper) * Rr 0.592) - ((t * R 0.592) / (2 * sUpper))) : ℝ) ∈ Icc (-16.10279883) (-16.102176278) := by
    enclose box_sub hUpperErMul hUpperErRatio
  have hUpperErLast : ((t / (4 * (0.592 ^ 2))) : ℝ) ∈ Icc (0.713268695) (0.713304363) := by
    enclose box_div ht hUpperFourSquare (by norm_num)
  have hUpperErBounds : (((((1 + sUpper) * Rr 0.592) - ((t * R 0.592) / (2 * sUpper))) + (t / (4 * (0.592 ^ 2)))) : ℝ) ∈ Icc (-15.389530135) (-15.388871915) := by
    enclose box_add hUpperErDiff hUpperErLast
  have hUpperEr : (Er t 0.592 sUpper : ℝ) ∈ Icc (-15.389530135) (-15.388871915) := hUpperErBounds
  have hUpperDelta : ((0.592 - a) : ℝ) ∈ Icc (-0.11271) (-0.11269) := by
    enclose box_sub (box_point (0.592 : ℝ)) ha
  have hUpperCostDiff : ((E t 0.592 sUpper - E t a sA) : ℝ) ∈ Icc (0.867359288) (0.869227116) := by
    enclose box_sub hUpperE hAE
  have hUpperRadialMul : ((Er t 0.592 sUpper * (0.592 - a)) : ℝ) ∈ Icc (1.734171976) (1.734553942) := by
    enclose box_mul hUpperEr hUpperDelta
  have hUpperDoubleDiff : ((2 * (E t 0.592 sUpper - E t a sA)) : ℝ) ∈ Icc (1.734718576) (1.738454232) := by
    enclose box_mul (box_point (2 : ℝ)) hUpperCostDiff
  have hUpperNumerator : (((Er t 0.592 sUpper * (0.592 - a)) - (2 * (E t 0.592 sUpper - E t a sA))) : ℝ) ∈ Icc (-0.004282256) (-0.000164634) := by
    enclose box_sub hUpperRadialMul hUpperDoubleDiff
  exact ⟨le_trans (by norm_num) hLowerNumerator.1,
    le_trans hUpperNumerator.2 (by norm_num)⟩

private theorem quotient_stationary_signs_second_half {t a : ℝ} (ht : t ∈ Icc 0.99995 1)
    (ha : a ∈ Icc 0.70469 0.70471) :
    0.00054 ≤ quotientStationaryNumerator t a 0.5875 ∧
      quotientStationaryNumerator t a 0.592 ≤ -0.00016 := by
  have hATR : ((t * a) : ℝ) ∈ Icc (0.704654765) (0.70471) := by
    enclose box_mul ht ha
  have hARadicand : ((1 - (t * a)) : ℝ) ∈ Icc (0.29529) (0.295345235) := by
    enclose box_sub (box_point (1 : ℝ)) hATR
  let sA := Real.sqrt (1 - t * a)
  have hAS : (sA : ℝ) ∈ Icc (0.543405925) (0.543456747) := by
    apply sqrt_in_box (by linarith [hARadicand.1]) (by norm_num) (by norm_num)
    enclose hARadicand
  have hAOneSub : ((1 - a) : ℝ) ∈ Icc (0.29529) (0.29531) := by
    enclose box_sub (box_point (1 : ℝ)) ha
  have hASquare : ((a ^ 2) : ℝ) ∈ Icc (0.496587996) (0.496616185) := by
    enclose box_pow ha (by norm_num) 2
  have hARDenom : (((a ^ 2) * (1 - a)) : ℝ) ∈ Icc (0.146637469) (0.146655726) := by
    enclose box_mul hASquare hAOneSub
  have hAReciprocal : ((1 / ((a ^ 2) * (1 - a))) : ℝ) ∈ Icc (6.818690461) (6.819539418) := by
    enclose box_reciprocal (by norm_num) hARDenom
  have hAR : (R a : ℝ) ∈ Icc (6.818690461) (6.819539418) := hAReciprocal
  have hAOneAddS : ((1 + sA) : ℝ) ∈ Icc (1.543405925) (1.543456747) := by
    enclose box_add (box_point (1 : ℝ)) hAS
  have hAEMul : (((1 + sA) * R a) : ℝ) ∈ Icc (10.524007258) (10.525664127) := by
    enclose box_mul hAOneAddS hAR
  have hAEFourRadius : ((4 * a) : ℝ) ∈ Icc (2.81876) (2.81884) := by
    enclose box_mul (box_point (4 : ℝ)) ha
  have hAERatio : ((t / (4 * a)) : ℝ) ∈ Icc (0.354738119) (0.354765926) := by
    enclose box_div ht hAEFourRadius (by norm_num)
  have hAEBounds : ((((1 + sA) * R a) - (t / (4 * a))) : ℝ) ∈ Icc (10.169241332) (10.170926008) := by
    enclose box_sub hAEMul hAERatio
  have hAE : (E t a sA : ℝ) ∈ Icc (10.169241332) (10.170926008) := hAEBounds
  have hLowerTR : ((t * 0.5875) : ℝ) ∈ Icc (0.587470625) (0.5875) := by
    enclose box_mul ht (box_point (0.5875 : ℝ))
  have hLowerRadicand : ((1 - (t * 0.5875)) : ℝ) ∈ Icc (0.4125) (0.412529375) := by
    enclose box_sub (box_point (1 : ℝ)) hLowerTR
  let sLower := Real.sqrt (1 - t * 0.5875)
  have hLowerS : (sLower : ℝ) ∈ Icc (0.642261628) (0.642284497) := by
    apply sqrt_in_box (by linarith [hLowerRadicand.1]) (by norm_num) (by norm_num)
    enclose hLowerRadicand
  have hLowerOneSub : ((1 - 0.5875) : ℝ) ∈ Icc (0.4125) (0.4125) := by
    enclose box_sub (box_point (1 : ℝ)) (box_point (0.5875 : ℝ))
  have hLowerSquare : ((0.5875 ^ 2) : ℝ) ∈ Icc (0.34515625) (0.34515625) := by
    enclose box_pow (box_point (0.5875 : ℝ)) (by norm_num) 2
  have hLowerRDenom : (((0.5875 ^ 2) * (1 - 0.5875)) : ℝ) ∈ Icc (0.142376953) (0.142376954) := by
    enclose box_mul hLowerSquare hLowerOneSub
  have hLowerReciprocal : ((1 / ((0.5875 ^ 2) * (1 - 0.5875))) : ℝ) ∈ Icc (7.02360861) (7.02360866) := by
    enclose box_reciprocal (by norm_num) hLowerRDenom
  have hLowerR : (R 0.5875 : ℝ) ∈ Icc (7.02360861) (7.02360866) := hLowerReciprocal
  have hLowerOneAddS : ((1 + sLower) : ℝ) ∈ Icc (1.642261628) (1.642284497) := by
    enclose box_add (box_point (1 : ℝ)) hLowerS
  have hLowerInvOneSub : ((1 / (1 - 0.5875)) : ℝ) ∈ Icc (2.424242424) (2.424242425) := by
    enclose box_div (box_point (1 : ℝ)) hLowerOneSub (by norm_num)
  have hLowerTwoDiv : ((2 / 0.5875) : ℝ) ∈ Icc (3.404255319) (3.40425532) := by
    enclose box_div (box_point (2 : ℝ)) (box_point (0.5875 : ℝ)) (by norm_num)
  have hLowerHBounds : (((1 / (1 - 0.5875)) - (2 / 0.5875)) : ℝ) ∈ Icc (-0.980012896) (-0.980012894) := by
    enclose box_sub hLowerInvOneSub hLowerTwoDiv
  have hLowerH : (H 0.5875 : ℝ) ∈ Icc (-0.980012896) (-0.980012894) := hLowerHBounds
  have hLowerRrBounds : ((R 0.5875 * H 0.5875) : ℝ) ∈ Icc (-6.883227064) (-6.883227) := by
    enclose box_mul hLowerR hLowerH
  have hLowerRr : (Rr 0.5875 : ℝ) ∈ Icc (-6.883227064) (-6.883227) := hLowerRrBounds
  have hLowerFourSquare : ((4 * (0.5875 ^ 2)) : ℝ) ∈ Icc (1.380625) (1.380625) := by
    enclose box_mul (box_point (4 : ℝ)) hLowerSquare
  have hLowerEMul : (((1 + sLower) * R 0.5875) : ℝ) ∈ Icc (11.53460291) (11.534763616) := by
    enclose box_mul hLowerOneAddS hLowerR
  have hLowerEFourRadius : ((4 * 0.5875) : ℝ) ∈ Icc (2.35) (2.35) := by
    enclose box_mul (box_point (4 : ℝ)) (box_point (0.5875 : ℝ))
  have hLowerERatio : ((t / (4 * 0.5875)) : ℝ) ∈ Icc (0.425510638) (0.425531915) := by
    enclose box_div ht hLowerEFourRadius (by norm_num)
  have hLowerEBounds : ((((1 + sLower) * R 0.5875) - (t / (4 * 0.5875))) : ℝ) ∈ Icc (11.109070995) (11.109252978) := by
    enclose box_sub hLowerEMul hLowerERatio
  have hLowerE : (E t 0.5875 sLower : ℝ) ∈ Icc (11.109070995) (11.109252978) := hLowerEBounds
  have hLowerErMul : (((1 + sLower) * Rr 0.5875) : ℝ) ∈ Icc (-11.304217097) (-11.304059578) := by
    enclose box_mul hLowerOneAddS hLowerRr
  have hLowerErTR : ((t * R 0.5875) : ℝ) ∈ Icc (7.023257429) (7.02360866) := by
    enclose box_mul ht hLowerR
  have hLowerErTwoS : ((2 * sLower) : ℝ) ∈ Icc (1.284523256) (1.284568994) := by
    enclose box_mul (box_point (2 : ℝ)) hLowerS
  have hLowerErRatio : (((t * R 0.5875) / (2 * sLower)) : ℝ) ∈ Icc (5.467403823) (5.467871934) := by
    enclose box_div hLowerErTR hLowerErTwoS (by norm_num)
  have hLowerErDiff : ((((1 + sLower) * Rr 0.5875) - ((t * R 0.5875) / (2 * sLower))) : ℝ) ∈ Icc (-16.772089031) (-16.771463401) := by
    enclose box_sub hLowerErMul hLowerErRatio
  have hLowerErLast : ((t / (4 * (0.5875 ^ 2))) : ℝ) ∈ Icc (0.724273426) (0.724309643) := by
    enclose box_div ht hLowerFourSquare (by norm_num)
  have hLowerErBounds : (((((1 + sLower) * Rr 0.5875) - ((t * R 0.5875) / (2 * sLower))) + (t / (4 * (0.5875 ^ 2)))) : ℝ) ∈ Icc (-16.047815605) (-16.047153758) := by
    enclose box_add hLowerErDiff hLowerErLast
  have hLowerEr : (Er t 0.5875 sLower : ℝ) ∈ Icc (-16.047815605) (-16.047153758) := hLowerErBounds
  have hLowerDelta : ((0.5875 - a) : ℝ) ∈ Icc (-0.11721) (-0.11719) := by
    enclose box_sub (box_point (0.5875 : ℝ)) ha
  have hLowerCostDiff : ((E t 0.5875 sLower - E t a sA) : ℝ) ∈ Icc (0.938144987) (0.940011646) := by
    enclose box_sub hLowerE hAE
  have hLowerRadialMul : ((Er t 0.5875 sLower * (0.5875 - a)) : ℝ) ∈ Icc (1.880565948) (1.880964468) := by
    enclose box_mul hLowerEr hLowerDelta
  have hLowerDoubleDiff : ((2 * (E t 0.5875 sLower - E t a sA)) : ℝ) ∈ Icc (1.876289974) (1.880023292) := by
    enclose box_mul (box_point (2 : ℝ)) hLowerCostDiff
  have hLowerNumerator : (((Er t 0.5875 sLower * (0.5875 - a)) - (2 * (E t 0.5875 sLower - E t a sA))) : ℝ) ∈ Icc (0.000542656) (0.004674494) := by
    enclose box_sub hLowerRadialMul hLowerDoubleDiff
  have hUpperTR : ((t * 0.592) : ℝ) ∈ Icc (0.5919704) (0.592) := by
    enclose box_mul ht (box_point (0.592 : ℝ))
  have hUpperRadicand : ((1 - (t * 0.592)) : ℝ) ∈ Icc (0.408) (0.4080296) := by
    enclose box_sub (box_point (1 : ℝ)) hUpperTR
  let sUpper := Real.sqrt (1 - t * 0.592)
  have hUpperS : (sUpper : ℝ) ∈ Icc (0.638748776) (0.638771947) := by
    apply sqrt_in_box (by linarith [hUpperRadicand.1]) (by norm_num) (by norm_num)
    enclose hUpperRadicand
  have hUpperOneSub : ((1 - 0.592) : ℝ) ∈ Icc (0.408) (0.408) := by
    enclose box_sub (box_point (1 : ℝ)) (box_point (0.592 : ℝ))
  have hUpperSquare : ((0.592 ^ 2) : ℝ) ∈ Icc (0.350464) (0.350464) := by
    enclose box_pow (box_point (0.592 : ℝ)) (by norm_num) 2
  have hUpperRDenom : (((0.592 ^ 2) * (1 - 0.592)) : ℝ) ∈ Icc (0.142989312) (0.142989312) := by
    enclose box_mul hUpperSquare hUpperOneSub
  have hUpperReciprocal : ((1 / ((0.592 ^ 2) * (1 - 0.592))) : ℝ) ∈ Icc (6.993529698) (6.993529699) := by
    enclose box_reciprocal (by norm_num) hUpperRDenom
  have hUpperR : (R 0.592 : ℝ) ∈ Icc (6.993529698) (6.993529699) := hUpperReciprocal
  have hUpperOneAddS : ((1 + sUpper) : ℝ) ∈ Icc (1.638748776) (1.638771947) := by
    enclose box_add (box_point (1 : ℝ)) hUpperS
  have hUpperInvOneSub : ((1 / (1 - 0.592)) : ℝ) ∈ Icc (2.450980392) (2.450980393) := by
    enclose box_div (box_point (1 : ℝ)) hUpperOneSub (by norm_num)
  have hUpperTwoDiv : ((2 / 0.592) : ℝ) ∈ Icc (3.378378378) (3.378378379) := by
    enclose box_div (box_point (2 : ℝ)) (box_point (0.592 : ℝ)) (by norm_num)
  have hUpperHBounds : (((1 / (1 - 0.592)) - (2 / 0.592)) : ℝ) ∈ Icc (-0.927397987) (-0.927397985) := by
    enclose box_sub hUpperInvOneSub hUpperTwoDiv
  have hUpperH : (H 0.592 : ℝ) ∈ Icc (-0.927397987) (-0.927397985) := hUpperHBounds
  have hUpperRrBounds : ((R 0.592 * H 0.592) : ℝ) ∈ Icc (-6.485785365) (-6.485785349) := by
    enclose box_mul hUpperR hUpperH
  have hUpperRr : (Rr 0.592 : ℝ) ∈ Icc (-6.485785365) (-6.485785349) := hUpperRrBounds
  have hUpperFourSquare : ((4 * (0.592 ^ 2)) : ℝ) ∈ Icc (1.401856) (1.401856) := by
    enclose box_mul (box_point (4 : ℝ)) hUpperSquare
  have hUpperEMul : (((1 + sUpper) * R 0.592) : ℝ) ∈ Icc (11.460638232) (11.460800282) := by
    enclose box_mul hUpperOneAddS hUpperR
  have hUpperEFourRadius : ((4 * 0.592) : ℝ) ∈ Icc (2.368) (2.368) := by
    enclose box_mul (box_point (4 : ℝ)) (box_point (0.592 : ℝ))
  have hUpperERatio : ((t / (4 * 0.592)) : ℝ) ∈ Icc (0.422276182) (0.422297298) := by
    enclose box_div ht hUpperEFourRadius (by norm_num)
  have hUpperEBounds : ((((1 + sUpper) * R 0.592) - (t / (4 * 0.592))) : ℝ) ∈ Icc (11.038340934) (11.0385241) := by
    enclose box_sub hUpperEMul hUpperERatio
  have hUpperE : (E t 0.592 sUpper : ℝ) ∈ Icc (11.038340934) (11.0385241) := hUpperEBounds
  have hUpperErMul : (((1 + sUpper) * Rr 0.592) : ℝ) ∈ Icc (-10.628723111) (-10.628572802) := by
    enclose box_mul hUpperOneAddS hUpperRr
  have hUpperErTR : ((t * R 0.592) : ℝ) ∈ Icc (6.993180021) (6.993529699) := by
    enclose box_mul ht hUpperR
  have hUpperErTwoS : ((2 * sUpper) : ℝ) ∈ Icc (1.277497552) (1.277543894) := by
    enclose box_mul (box_point (2 : ℝ)) hUpperS
  have hUpperErRatio : (((t * R 0.592) / (2 * sUpper)) : ℝ) ∈ Icc (5.473925439) (5.474397731) := by
    enclose box_div hUpperErTR hUpperErTwoS (by norm_num)
  have hUpperErDiff : ((((1 + sUpper) * Rr 0.592) - ((t * R 0.592) / (2 * sUpper))) : ℝ) ∈ Icc (-16.103120842) (-16.102498241) := by
    enclose box_sub hUpperErMul hUpperErRatio
  have hUpperErLast : ((t / (4 * (0.592 ^ 2))) : ℝ) ∈ Icc (0.713304362) (0.71334003) := by
    enclose box_div ht hUpperFourSquare (by norm_num)
  have hUpperErBounds : (((((1 + sUpper) * Rr 0.592) - ((t * R 0.592) / (2 * sUpper))) + (t / (4 * (0.592 ^ 2)))) : ℝ) ∈ Icc (-15.38981648) (-15.389158211) := by
    enclose box_add hUpperErDiff hUpperErLast
  have hUpperEr : (Er t 0.592 sUpper : ℝ) ∈ Icc (-15.38981648) (-15.389158211) := hUpperErBounds
  have hUpperDelta : ((0.592 - a) : ℝ) ∈ Icc (-0.11271) (-0.11269) := by
    enclose box_sub (box_point (0.592 : ℝ)) ha
  have hUpperCostDiff : ((E t 0.592 sUpper - E t a sA) : ℝ) ∈ Icc (0.867414926) (0.869282768) := by
    enclose box_sub hUpperE hAE
  have hUpperRadialMul : ((Er t 0.592 sUpper * (0.592 - a)) : ℝ) ∈ Icc (1.734204238) (1.734586216) := by
    enclose box_mul hUpperEr hUpperDelta
  have hUpperDoubleDiff : ((2 * (E t 0.592 sUpper - E t a sA)) : ℝ) ∈ Icc (1.734829852) (1.738565536) := by
    enclose box_mul (box_point (2 : ℝ)) hUpperCostDiff
  have hUpperNumerator : (((Er t 0.592 sUpper * (0.592 - a)) - (2 * (E t 0.592 sUpper - E t a sA))) : ℝ) ∈ Icc (-0.004361298) (-0.000243636) := by
    enclose box_sub hUpperRadialMul hUpperDoubleDiff
  exact ⟨le_trans (by norm_num) hLowerNumerator.1,
    le_trans hUpperNumerator.2 (by norm_num)⟩

private theorem quotient_scale_bounds {t a b : ℝ} (ht : t ∈ Icc 0.9999 1)
    (ha : a ∈ Icc 0.70469 0.70471) (hb : b ∈ Icc 0.5875 0.592) :
    147.28 ≤ Err t a (Real.sqrt (1 - t * a)) ∧
      quotientScaleDerivativeFormula t a b ≤ -3.85 := by
  have hATR : ((t * a) : ℝ) ∈ Icc (0.704619531) (0.70471) := by
    enclose box_mul ht ha
  have hARadicand : ((1 - (t * a)) : ℝ) ∈ Icc (0.29529) (0.295380469) := by
    enclose box_sub (box_point (1 : ℝ)) hATR
  let sA := Real.sqrt (1 - t * a)
  have hAS : (sA : ℝ) ∈ Icc (0.543405925) (0.543489162) := by
    apply sqrt_in_box (by linarith [hARadicand.1]) (by norm_num) (by norm_num)
    enclose hARadicand
  have hAOneSub : ((1 - a) : ℝ) ∈ Icc (0.29529) (0.29531) := by
    enclose box_sub (box_point (1 : ℝ)) ha
  have hASquare : ((a ^ 2) : ℝ) ∈ Icc (0.496587996) (0.496616185) := by
    enclose box_pow ha (by norm_num) 2
  have hARDenom : (((a ^ 2) * (1 - a)) : ℝ) ∈ Icc (0.146637469) (0.146655726) := by
    enclose box_mul hASquare hAOneSub
  have hAReciprocal : ((1 / ((a ^ 2) * (1 - a))) : ℝ) ∈ Icc (6.818690461) (6.819539418) := by
    enclose box_reciprocal (by norm_num) hARDenom
  have hAR : (R a : ℝ) ∈ Icc (6.818690461) (6.819539418) := hAReciprocal
  have hAOneAddS : ((1 + sA) : ℝ) ∈ Icc (1.543405925) (1.543489162) := by
    enclose box_add (box_point (1 : ℝ)) hAS
  have hAInvOneSub : ((1 / (1 - a)) : ℝ) ∈ Icc (3.386272053) (3.386501406) := by
    enclose box_div (box_point (1 : ℝ)) hAOneSub (by norm_num)
  have hATwoDiv : ((2 / a) : ℝ) ∈ Icc (2.838046856) (2.838127404) := by
    enclose box_div (box_point (2 : ℝ)) ha (by norm_num)
  have hAHBounds : (((1 / (1 - a)) - (2 / a)) : ℝ) ∈ Icc (0.548144649) (0.54845455) := by
    enclose box_sub hAInvOneSub hATwoDiv
  have hAH : (H a : ℝ) ∈ Icc (0.548144649) (0.54845455) := hAHBounds
  have hARrBounds : ((R a * H a) : ℝ) ∈ Icc (3.737628689) (3.740207423) := by
    enclose box_mul hAR hAH
  have hARr : (Rr a : ℝ) ∈ Icc (3.737628689) (3.740207423) := hARrBounds
  have hAFourSquare : ((4 * (a ^ 2)) : ℝ) ∈ Icc (1.986351984) (1.98646474) := by
    enclose box_mul (box_point (4 : ℝ)) hASquare
  have hAEMul : (((1 + sA) * R a) : ℝ) ∈ Icc (10.524007258) (10.525885182) := by
    enclose box_mul hAOneAddS hAR
  have hAEFourRadius : ((4 * a) : ℝ) ∈ Icc (2.81876) (2.81884) := by
    enclose box_mul (box_point (4 : ℝ)) ha
  have hAERatio : ((t / (4 * a)) : ℝ) ∈ Icc (0.354720381) (0.354765926) := by
    enclose box_div ht hAEFourRadius (by norm_num)
  have hAEBounds : ((((1 + sA) * R a) - (t / (4 * a))) : ℝ) ∈ Icc (10.169241332) (10.171164801) := by
    enclose box_sub hAEMul hAERatio
  have hAE : (E t a sA : ℝ) ∈ Icc (10.169241332) (10.171164801) := hAEBounds
  have hAEtNeg : ((-a) : ℝ) ∈ Icc (-0.70471) (-0.70469) := by
    enclose box_neg ha
  have hAEtMul : (((-a) * R a) : ℝ) ∈ Icc (-4.805797624) (-4.80506298) := by
    enclose box_mul hAEtNeg hAR
  have hAEtTwoS : ((2 * sA) : ℝ) ∈ Icc (1.08681185) (1.086978324) := by
    enclose box_mul (box_point (2 : ℝ)) hAS
  have hAEtRatio : ((((-a) * R a) / (2 * sA)) : ℝ) ∈ Icc (-4.421922364) (-4.420569273) := by
    enclose box_div hAEtMul hAEtTwoS (by norm_num)
  have hAEtFourR : ((4 * a) : ℝ) ∈ Icc (2.81876) (2.81884) := by
    enclose box_mul (box_point (4 : ℝ)) ha
  have hAEtLast : ((1 / (4 * a)) : ℝ) ∈ Icc (0.354755857) (0.354765926) := by
    enclose box_div (box_point (1 : ℝ)) hAEtFourR (by norm_num)
  have hAEtBounds : (((((-a) * R a) / (2 * sA)) - (1 / (4 * a))) : ℝ) ∈ Icc (-4.77668829) (-4.77532513) := by
    enclose box_sub hAEtRatio hAEtLast
  have hAEt : (Et a sA : ℝ) ∈ Icc (-4.77668829) (-4.77532513) := hAEtBounds
  have hASCube : ((sA ^ 3) : ℝ) ∈ Icc (0.160462335) (0.160536084) := by
    enclose box_pow hAS (by norm_num) 3
  have hAFourSCube : ((4 * (sA ^ 3)) : ℝ) ∈ Icc (0.64184934) (0.642144336) := by
    enclose box_mul (box_point (4 : ℝ)) hASCube
  have hAHSquare : ((H a ^ 2) : ℝ) ∈ Icc (0.300462556) (0.300802394) := by
    enclose box_pow hAH (by norm_num) 2
  have hAOneSubSq : (((1 - a) ^ 2) : ℝ) ∈ Icc (0.087196184) (0.087207997) := by
    enclose box_pow hAOneSub (by norm_num) 2
  have hAInvOneSubSq : ((1 / ((1 - a) ^ 2)) : ℝ) ∈ Icc (11.466838299) (11.468391782) := by
    enclose box_div (box_point (1 : ℝ)) hAOneSubSq (by norm_num)
  have hALogPlus : (((H a ^ 2) + (1 / ((1 - a) ^ 2))) : ℝ) ∈ Icc (11.767300855) (11.769194176) := by
    enclose box_add hAHSquare hAInvOneSubSq
  have hATwoDivSq : ((2 / (a ^ 2)) : ℝ) ∈ Icc (4.027254971) (4.027483581) := by
    enclose box_div (box_point (2 : ℝ)) hASquare (by norm_num)
  have hALogCurvature : ((((H a ^ 2) + (1 / ((1 - a) ^ 2))) + (2 / (a ^ 2))) : ℝ) ∈ Icc (15.794555826) (15.796677757) := by
    enclose box_add hALogPlus hATwoDivSq
  have hARrrBounds : ((R a * (((H a ^ 2) + (1 / ((1 - a) ^ 2))) + (2 / (a ^ 2)))) : ℝ) ∈ Icc (107.698187146) (107.726066638) := by
    enclose box_mul hAR hALogCurvature
  have hARrr : (Rrr a : ℝ) ∈ Icc (107.698187146) (107.726066638) := hARrrBounds
  have hAErrMul : (((1 + sA) * Rrr a) : ℝ) ∈ Icc (166.222020152) (166.274016321) := by
    enclose box_mul hAOneAddS hARrr
  have hAErrTRr : ((t * Rr a) : ℝ) ∈ Icc (3.737254926) (3.740207423) := by
    enclose box_mul ht hARr
  have hAErrFirstRatio : (((t * Rr a) / sA) : ℝ) ∈ Icc (6.876411136) (6.882897759) := by
    enclose box_div hAErrTRr hAS (by norm_num)
  have hAErrDiff1 : ((((1 + sA) * Rrr a) - ((t * Rr a) / sA)) : ℝ) ∈ Icc (159.339122393) (159.397605185) := by
    enclose box_sub hAErrMul hAErrFirstRatio
  have hATSquare : ((t ^ 2) : ℝ) ∈ Icc (0.99980001) (1) := by
    enclose box_pow ht (by norm_num) 2
  have hAErrTSquareR : (((t ^ 2) * R a) : ℝ) ∈ Icc (6.817326791) (6.819539418) := by
    enclose box_mul hATSquare hAR
  have hAErrSecondRatio : ((((t ^ 2) * R a) / (4 * (sA ^ 3))) : ℝ) ∈ Icc (10.616502254) (10.624828902) := by
    enclose box_div hAErrTSquareR hAFourSCube (by norm_num)
  have hAErrDiff2 : (((((1 + sA) * Rrr a) - ((t * Rr a) / sA)) - (((t ^ 2) * R a) / (4 * (sA ^ 3)))) : ℝ) ∈ Icc (148.714293491) (148.781102931) := by
    enclose box_sub hAErrDiff1 hAErrSecondRatio
  have hACube : ((a ^ 3) : ℝ) ∈ Icc (0.349940594) (0.349970392) := by
    enclose box_pow ha (by norm_num) 3
  have hAErrTwoCube : ((2 * (a ^ 3)) : ℝ) ∈ Icc (0.699881188) (0.699940784) := by
    enclose box_mul (box_point (2 : ℝ)) hACube
  have hAErrLast : ((t / (2 * (a ^ 3))) : ℝ) ∈ Icc (1.428549418) (1.428813944) := by
    enclose box_div ht hAErrTwoCube (by norm_num)
  have hAErrBounds : ((((((1 + sA) * Rrr a) - ((t * Rr a) / sA)) - (((t ^ 2) * R a) / (4 * (sA ^ 3)))) - (t / (2 * (a ^ 3)))) : ℝ) ∈ Icc (147.285479547) (147.352553513) := by
    enclose box_sub hAErrDiff2 hAErrLast
  have hAErr : (Err t a sA : ℝ) ∈ Icc (147.285479547) (147.352553513) := hAErrBounds
  have hAErtRadiusRr : ((a * Rr a) : ℝ) ∈ Icc (2.63386956) (2.635761574) := by
    enclose box_mul ha hARr
  have hAErtSum : ((R a + (a * Rr a)) : ℝ) ∈ Icc (9.452560021) (9.455300992) := by
    enclose box_add hAR hAErtRadiusRr
  have hAErtNeg : ((-(R a + (a * Rr a))) : ℝ) ∈ Icc (-9.455300992) (-9.452560021) := by
    enclose box_neg hAErtSum
  have hAErtTwoS : ((2 * sA) : ℝ) ∈ Icc (1.08681185) (1.086978324) := by
    enclose box_mul (box_point (2 : ℝ)) hAS
  have hAErtFirstRatio : (((-(R a + (a * Rr a))) / (2 * sA)) : ℝ) ∈ Icc (-8.70003487) (-8.69618079) := by
    enclose box_div hAErtNeg hAErtTwoS (by norm_num)
  have hAErtTRR : (((t * a) * R a) : ℝ) ∈ Icc (4.804582474) (4.805797624) := by
    enclose box_mul hATR hAR
  have hAErtSecondRatio : ((((t * a) * R a) / (4 * (sA ^ 3))) : ℝ) ∈ Icc (7.482091182) (7.487423177) := by
    enclose box_div hAErtTRR hAFourSCube (by norm_num)
  have hAErtDiff : ((((-(R a + (a * Rr a))) / (2 * sA)) - (((t * a) * R a) / (4 * (sA ^ 3)))) : ℝ) ∈ Icc (-16.187458047) (-16.178271972) := by
    enclose box_sub hAErtFirstRatio hAErtSecondRatio
  have hAErtLast : ((1 / (4 * (a ^ 2))) : ℝ) ∈ Icc (0.503406871) (0.503435448) := by
    enclose box_div (box_point (1 : ℝ)) hAFourSquare (by norm_num)
  have hAErtBounds : (((((-(R a + (a * Rr a))) / (2 * sA)) - (((t * a) * R a) / (4 * (sA ^ 3)))) + (1 / (4 * (a ^ 2)))) : ℝ) ∈ Icc (-15.684051176) (-15.674836524) := by
    enclose box_add hAErtDiff hAErtLast
  have hAErt : (Ert t a sA : ℝ) ∈ Icc (-15.684051176) (-15.674836524) := hAErtBounds
  have hBTR : ((t * b) : ℝ) ∈ Icc (0.58744125) (0.592) := by
    enclose box_mul ht hb
  have hBRadicand : ((1 - (t * b)) : ℝ) ∈ Icc (0.408) (0.41255875) := by
    enclose box_sub (box_point (1 : ℝ)) hBTR
  let sB := Real.sqrt (1 - t * b)
  have hBS : (sB : ℝ) ∈ Icc (0.638748776) (0.642307365) := by
    apply sqrt_in_box (by linarith [hBRadicand.1]) (by norm_num) (by norm_num)
    enclose hBRadicand
  have hBOneSub : ((1 - b) : ℝ) ∈ Icc (0.408) (0.4125) := by
    enclose box_sub (box_point (1 : ℝ)) hb
  have hBSquare : ((b ^ 2) : ℝ) ∈ Icc (0.34515625) (0.350464) := by
    enclose box_pow hb (by norm_num) 2
  have hBRDenom : (((b ^ 2) * (1 - b)) : ℝ) ∈ Icc (0.14082375) (0.1445664) := by
    enclose box_mul hBSquare hBOneSub
  have hBReciprocal : ((1 / ((b ^ 2) * (1 - b))) : ℝ) ∈ Icc (6.917236646) (7.101074926) := by
    enclose box_reciprocal (by norm_num) hBRDenom
  have hBR : (R b : ℝ) ∈ Icc (6.917236646) (7.101074926) := hBReciprocal
  have hBOneAddS : ((1 + sB) : ℝ) ∈ Icc (1.638748776) (1.642307365) := by
    enclose box_add (box_point (1 : ℝ)) hBS
  have hBEMul : (((1 + sB) * R b) : ℝ) ∈ Icc (11.335613086) (11.662147651) := by
    enclose box_mul hBOneAddS hBR
  have hBEFourRadius : ((4 * b) : ℝ) ∈ Icc (2.35) (2.368) := by
    enclose box_mul (box_point (4 : ℝ)) hb
  have hBERatio : ((t / (4 * b)) : ℝ) ∈ Icc (0.422255067) (0.425531915) := by
    enclose box_div ht hBEFourRadius (by norm_num)
  have hBEBounds : ((((1 + sB) * R b) - (t / (4 * b))) : ℝ) ∈ Icc (10.910081171) (11.239892584) := by
    enclose box_sub hBEMul hBERatio
  have hBE : (E t b sB : ℝ) ∈ Icc (10.910081171) (11.239892584) := hBEBounds
  have hBEtNeg : ((-b) : ℝ) ∈ Icc (-0.592) (-0.5875) := by
    enclose box_neg hb
  have hBEtMul : (((-b) * R b) : ℝ) ∈ Icc (-4.203836357) (-4.063876529) := by
    enclose box_mul hBEtNeg hBR
  have hBEtTwoS : ((2 * sB) : ℝ) ∈ Icc (1.277497552) (1.28461473) := by
    enclose box_mul (box_point (2 : ℝ)) hBS
  have hBEtRatio : ((((-b) * R b) / (2 * sB)) : ℝ) ∈ Icc (-3.290680558) (-3.163498311) := by
    enclose box_div hBEtMul hBEtTwoS (by norm_num)
  have hBEtFourR : ((4 * b) : ℝ) ∈ Icc (2.35) (2.368) := by
    enclose box_mul (box_point (4 : ℝ)) hb
  have hBEtLast : ((1 / (4 * b)) : ℝ) ∈ Icc (0.422297297) (0.425531915) := by
    enclose box_div (box_point (1 : ℝ)) hBEtFourR (by norm_num)
  have hBEtBounds : (((((-b) * R b) / (2 * sB)) - (1 / (4 * b))) : ℝ) ∈ Icc (-3.716212473) (-3.585795608) := by
    enclose box_sub hBEtRatio hBEtLast
  have hBEt : (Et b sB : ℝ) ∈ Icc (-3.716212473) (-3.585795608) := hBEtBounds
  have hDistance : ((a - b) : ℝ) ∈ Icc (0.11269) (0.11721) := by
    enclose box_sub ha hb
  have hDistanceSquare : (((a - b) ^ 2) : ℝ) ∈ Icc (0.012699036) (0.013738185) := by
    enclose box_pow hDistance (by norm_num) 2
  have hDistanceCube : (((a - b) ^ 3) : ℝ) ∈ Icc (0.001431054) (0.001610253) := by
    enclose box_pow hDistance (by norm_num) 3
  have hSecondDenom : ((((a - b) ^ 3) * Err t a sA) : ℝ) ∈ Icc (0.210773474) (0.237274892) := by
    enclose box_mul hDistanceCube hAErr
  have hScaleDiff : ((Et b sB - Et a sA) : ℝ) ∈ Icc (1.059112657) (1.190892682) := by
    enclose box_sub hBEt hAEt
  have hFirstTerm : (((Et b sB - Et a sA) / ((a - b) ^ 2)) : ℝ) ∈ Icc (77.092618639) (93.778195605) := by
    enclose box_div hScaleDiff hDistanceSquare (by norm_num)
  have hCostDiff : ((E t b sB - E t a sA) : ℝ) ∈ Icc (0.73891637) (1.070651252) := by
    enclose box_sub hBE hAE
  have hDoubleCostDiff : ((2 * (E t b sB - E t a sA)) : ℝ) ∈ Icc (1.47783274) (2.141302504) := by
    enclose box_mul (box_point (2 : ℝ)) hCostDiff
  have hSecondNumerator : (((2 * (E t b sB - E t a sA)) * Ert t a sA) : ℝ) ∈ Icc (-33.584298057) (-23.164786609) := by
    enclose box_mul hDoubleCostDiff hAErt
  have hSecondTerm : ((((2 * (E t b sB - E t a sA)) * Ert t a sA) / (((a - b) ^ 3) * Err t a sA)) : ℝ) ∈ Icc (-159.338352307) (-97.628478149) := by
    enclose box_div hSecondNumerator hSecondDenom (by norm_num)
  have hScaleDerivative : ((((Et b sB - Et a sA) / ((a - b) ^ 2)) + (((2 * (E t b sB - E t a sA)) * Ert t a sA) / (((a - b) ^ 3) * Err t a sA))) : ℝ) ∈ Icc (-82.245733668) (-3.850282544) := by
    enclose box_add hFirstTerm hSecondTerm
  exact ⟨le_trans (by norm_num) hAErr.1,
    le_trans hScaleDerivative.2 (by norm_num)⟩

private theorem normalizedCost_eq_profile (t r : ℝ) :
    normalizedCost t r = E t r (Real.sqrt (1 - t * r)) := by
  simp [normalizedCost, E, R, div_eq_mul_inv]

/-- The radial derivative of the original normalized cost brackets its minimizer. -/
private theorem cost_derivative_bounds {t : ℝ} (ht : t ∈ Icc 0.9999 1) :
    deriv (normalizedCost t) 0.70469 ≤ -0.000045 ∧
      0.00123 ≤ deriv (normalizedCost t) 0.70471 := by
  have hl : (0.70469 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hu : (0.70471 : ℝ) ∈ Ioo 0 1 := by norm_num
  rw [(F_radial hl (positive_rad ht.2 hl)).deriv,
    (F_radial hu (positive_rad ht.2 hu)).deriv]
  exact ⟨cost_radial_lower_bound ht, cost_radial_upper_bound ht⟩

/-- Opposite stationary-numerator signs for the original cost at the two test ratios. -/
private theorem quotient_test_bounds {t a : ℝ} (ht : t ∈ Icc 0.9999 1)
    (ha : a ∈ Icc 0.70469 0.70471) :
    0.00054 ≤ deriv (normalizedCost t) 0.5875 * (0.5875 - a) -
      2 * (normalizedCost t 0.5875 - normalizedCost t a) ∧
    deriv (normalizedCost t) 0.592 * (0.592 - a) -
      2 * (normalizedCost t 0.592 - normalizedCost t a) ≤ -0.00016 := by
  have hl : (0.5875 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hu : (0.592 : ℝ) ∈ Ioo 0 1 := by norm_num
  rw [(F_radial hl (positive_rad ht.2 hl)).deriv,
    (F_radial hu (positive_rad ht.2 hu)).deriv,
    normalizedCost_eq_profile t 0.5875, normalizedCost_eq_profile t 0.592,
    normalizedCost_eq_profile t a]
  rcases le_total t 0.99995 with h | h
  · exact quotient_stationary_signs_first_half ⟨ht.1, h⟩ ha
  · exact quotient_stationary_signs_second_half ⟨h, ht.2⟩ ha

/-- Positive anchor curvature and a uniform negative bound on the fixed-ratio
scale derivative expression, stated in derivatives of the original cost. -/
private theorem quotient_derivative_bounds {t a b : ℝ} (ht : t ∈ Icc 0.9999 1)
    (ha : a ∈ Icc 0.70469 0.70471) (hb : b ∈ Icc 0.5875 0.592) :
    147.28 ≤ deriv (deriv (normalizedCost t)) a ∧
    (deriv (fun u => normalizedCost u b) t - deriv (fun u => normalizedCost u a) t) /
        (a - b)^2 +
      2 * (normalizedCost t b - normalizedCost t a) *
        deriv (fun u => deriv (normalizedCost u) a) t /
          ((a - b)^3 * deriv (deriv (normalizedCost t)) a) ≤ -3.85 := by
  have ha' : a ∈ Ioo 0 1 := ⟨lt_of_lt_of_le (by norm_num) ha.1,
    lt_of_le_of_lt ha.2 (by norm_num)⟩
  have hb' : b ∈ Ioo 0 1 := ⟨lt_of_lt_of_le (by norm_num) hb.1,
    lt_of_le_of_lt hb.2 (by norm_num)⟩
  have hpa := positive_rad ht.2 ha'
  have hpb := positive_rad ht.2 hb'
  rw [(F_radial_radial ha' hpa).deriv, (F_scale hb' hpb).deriv,
    (F_scale ha' hpa).deriv, (F_radial_scale ha' hpa).deriv,
    normalizedCost_eq_profile t b, normalizedCost_eq_profile t a]
  exact quotient_scale_bounds ht ha hb

/-- Uniform signs at the test ratios and a negative derivative bound on the enclosed
off-diagonal ratios. Each bound uses derivatives of the normalized cost. -/
theorem near_unit_gap_certificate :
    let profile := normalizedCost
    ∀ t ∈ Icc (0.9999 : ℝ) 1,
      (deriv (profile t) 0.70469 ≤ -0.000045 ∧ 0.00123 ≤ deriv (profile t) 0.70471) ∧
      (∀ a ∈ Icc (0.70469 : ℝ) 0.70471,
        0.00054 ≤ deriv (profile t) 0.5875 * (0.5875 - a) -
          2 * (profile t 0.5875 - profile t a) ∧
        deriv (profile t) 0.592 * (0.592 - a) -
          2 * (profile t 0.592 - profile t a) ≤ -0.00016) ∧
      ∀ a ∈ Icc (0.70469 : ℝ) 0.70471, ∀ b ∈ Icc (0.5875 : ℝ) 0.592,
        147.28 ≤ deriv (deriv (profile t)) a ∧
        (deriv (fun u => profile u b) t - deriv (fun u => profile u a) t) /
            (a - b)^2 +
          2 * (profile t b - profile t a) *
            deriv (fun u => deriv (profile u) a) t /
            ((a - b)^3 * deriv (deriv (profile t)) a) ≤ -3.85 := by
  dsimp only
  intro t ht
  exact ⟨cost_derivative_bounds ht, fun _ ha => quotient_test_bounds ht ha,
    fun _ ha _ hb => quotient_derivative_bounds ht ha hb⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
