/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUnitSlope
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUnitSlope
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.FDeriv.Symmetric]
   utility: none
   digest: The sharp normalized gap coefficient has a strictly negative unit-scale left derivative. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic

/-! The endpoint derivative of the attained normalized gap coefficient. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope

open Set Filter Inclusion
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost)

private abbrev F := normalizedCost

private def pairedCost (p : ℝ × ℝ) := F p.1 p.2

private theorem pairedCost_smooth {t r : ℝ} (hr : r ∈ Ioo 0 1) (hp : 0 < 1-t*r) :
    ContDiffAt ℝ 2 pairedCost (t,r) := by
  have hr₀ := hr.1.ne'
  have hr₁ := (sub_pos.mpr hr.2).ne'
  have hd := mul_ne_zero (pow_ne_zero 2 hr₀) hr₁
  have hd' := mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) hr₀
  have hs : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.sqrt (1-q.1*q.2)) (t,r) :=
    (Real.contDiffAt_sqrt hp.ne').comp (t,r) (by fun_prop)
  unfold pairedCost F normalizedCost
  fun_prop

private theorem costGrad_at {t r : ℝ} (hd : DifferentiableAt ℝ pairedCost (t,r)) :
    fderiv ℝ pairedCost (t,r) (1,0) = deriv (fun u => F u r) t ∧
    fderiv ℝ pairedCost (t,r) (0,1) = deriv (F t) r := by
  have ht : HasFDerivAt (fun u => F u r)
      (fderiv ℝ pairedCost (t,r) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
    by
      have h := hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t r)
      exact h
  have hr : HasFDerivAt (F t)
      (fderiv ℝ pairedCost (t,r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r :=
    hd.hasFDerivAt.comp r (hasFDerivAt_prodMk_right t r)
  exact ⟨ht.hasDerivAt.deriv.symm,hr.hasDerivAt.deriv.symm⟩

private def G (r s : ℝ) : ℝ := -(1/(2*r*s^3) + 1/(4*r))

private theorem partial_scale_at_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun t => F t r) (G r (Real.sqrt (1-r))) 1 := by
  let s := Real.sqrt (1-r)
  have hr0 : 0 < r := hr.1
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hr.2)
  have hsq : s^2 = 1-r := Real.sq_sqrt (by linarith [hr.2])
  have hlin : HasDerivAt (fun t : ℝ => 1-t*r) (-r) 1 := by
    simpa only [id_eq, one_mul, zero_sub] using
      (hasDerivAt_const 1 (1:ℝ)).fun_sub ((hasDerivAt_id 1).mul_const r)
  have hs' : HasDerivAt (fun t : ℝ => Real.sqrt (1-t*r)) (-r/(2*s)) 1 := by
    have hsqrt : HasDerivAt Real.sqrt (1/(2*s)) ((fun t:ℝ => 1-t*r) 1) := by
      simpa [s] using Real.hasDerivAt_sqrt (show 1-r ≠ 0 by linarith [hr.2])
    have h := hsqrt.comp 1 hlin
    convert h using 1 <;> simp [Function.comp_def, div_eq_mul_inv, mul_comm]
  have h₁ := (hs'.const_add 1).div_const (r^2*(1-r))
  have h₂ := (hasDerivAt_id (1:ℝ)).div_const (4*r)
  have hh := h₁.fun_sub h₂
  convert hh using 1
  · rfl
  change -(1/(2*r*s^3)+1/(4*r)) = -r/(2*s)/(r^2*(1-r))-1/(4*r)
  rw [← hsq]
  field_simp [hr0.ne', hs.ne']
  ring

private def negativeMixed (r s : ℝ) : ℝ :=
  3/(4*r*s^5) - 1/(2*r^2*s^3) - 1/(4*r^2)

private theorem derivative_of_partial_scale_at_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (fun u => deriv (fun t => F t u) 1)
      (-negativeMixed r (Real.sqrt (1-r))) r := by
  let s := Real.sqrt (1-r)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hr.2)
  have hlin : HasDerivAt (fun x : ℝ => 1-x) (-1) r := by
    simpa using (hasDerivAt_const r (1:ℝ)).fun_sub (hasDerivAt_id r)
  have hds : HasDerivAt (fun x : ℝ => Real.sqrt (1-x)) (-1/(2*s)) r := by
    have h := (Real.hasDerivAt_sqrt (sub_pos.mpr hr.2).ne').comp r hlin
    simpa [s,Function.comp_def,neg_div] using h
  have he : (fun u => deriv (fun t => F t u) 1) =ᶠ[𝓝 r]
      (fun x => G x (Real.sqrt (1-x))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    exact (partial_scale_at_one hx).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  have hrp : 0 < r := hr.1
  have hD := (hasDerivAt_id r).fun_mul (hds.pow 3)
  have h₁ := (hasDerivAt_const r (1:ℝ)).fun_div (hD.const_mul (2:ℝ))
    (by simpa [id,s] using (show (2:ℝ)*r*s^3 ≠ 0 by positivity))
  have h₂ := (hasDerivAt_const r (1:ℝ)).fun_div ((hasDerivAt_id r).const_mul (4:ℝ))
    (by simpa [id] using (show (4:ℝ)*r ≠ 0 by positivity))
  convert (h₁.fun_add h₂).neg using 1
  · ext x
    simp [G,id,Pi.pow_apply,mul_assoc]
  · simp only [negativeMixed,id,Pi.pow_apply]
    change -negativeMixed r s = _
    unfold negativeMixed
    simp only [s] at hs ⊢
    field_simp [hs.ne',hr.1.ne']
    ring

private theorem mixed_eq {r : ℝ} (hr : r ∈ Ioo 0 1) :
    deriv (fun t => deriv (F t) r) 1 = deriv (fun u => deriv (fun t => F t u) 1) r := by
  let p : ℝ × ℝ := (1,r)
  let e₁ : ℝ × ℝ := (1,0)
  let e₂ : ℝ × ℝ := (0,1)
  have hs := pairedCost_smooth (t := 1) hr (by simpa using sub_pos.mpr hr.2)
  have hdiff := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hs.isSymmSndFDerivAt (by norm_num)
  have heq₁ : (fun t => deriv (F t) r) =ᶠ[𝓝 (1:ℝ)]
      (fun t => fderiv ℝ pairedCost (t,r) e₂) := by
    have hp : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1-t*r :=
      (show ContinuousAt (fun t : ℝ => 1-t*r) 1 by fun_prop)
        (Ioi_mem_nhds (show 0 < 1-(1:ℝ)*r by simpa using sub_pos.mpr hr.2))
    filter_upwards [hp] with t ht
    exact ((costGrad_at ((pairedCost_smooth hr ht).differentiableAt (by norm_num))).2).symm
  have heq₂ : (fun u => deriv (fun t => F t u) 1) =ᶠ[𝓝 r]
      (fun u => fderiv ℝ pairedCost (1,u) e₁) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with u hu
    exact ((costGrad_at ((pairedCost_smooth (t := 1) hu
      (by simpa using sub_pos.mpr hu.2)).differentiableAt (by norm_num))).1).symm
  rw [heq₁.deriv_eq,heq₂.deriv_eq]
  have hleft : HasFDerivAt (fun t => fderiv ℝ pairedCost (t,r))
      (fderiv ℝ (fderiv ℝ pairedCost) p ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) 1 :=
    hdiff.hasFDerivAt.comp 1 (hasFDerivAt_prodMk_left 1 r)
  have hright : HasFDerivAt (fun u => fderiv ℝ pairedCost (1,u))
      (fderiv ℝ (fderiv ℝ pairedCost) p ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r :=
    hdiff.hasFDerivAt.comp r (hasFDerivAt_prodMk_right 1 r)
  have h₁ := (hleft.clm_apply (hasFDerivAt_const e₂ 1)).hasDerivAt.deriv
  have h₂ := (hright.clm_apply (hasFDerivAt_const e₁ r)).hasDerivAt.deriv
  rw [h₁,h₂]
  simpa [e₁,e₂,p] using hsymm e₁ e₂


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_minimizer_left)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (legalRatios normalize_minimizer normalizedCost_strictConvex)

private theorem endpoint_design_pos {r : ℝ} (hr : r ∈ Ioo 0 1) :
    0 < 1-(1:ℝ)*r := by simpa using sub_pos.mpr hr.2

private theorem hasDerivAt_cost_path {r : ℝ → ℝ} {d : ℝ}
    (hr : r 1 ∈ Ioo 0 1) (hd : HasDerivAt r d 1) :
    HasDerivAt (fun t => F t (r t))
      (G (r 1) (Real.sqrt (1-r 1)) + deriv (F 1) (r 1) * d) 1 := by
  have hc := (pairedCost_smooth hr (endpoint_design_pos hr)).differentiableAt (by norm_num)
  have hgrad := costGrad_at hc
  have hpair := (hasFDerivAt_id (𝕜 := ℝ) (1 : ℝ)).prodMk hd.hasFDerivAt
  have ht := (hc.hasFDerivAt.comp 1 hpair).hasDerivAt
  have hsum : (1,d) = ((1,0) : ℝ × ℝ) + d • ((0,1) : ℝ × ℝ) := by
    ext <;> simp [smul_eq_mul]
  convert ht using 1
  · rfl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply_one]
  rw [hsum,map_add,map_smul,hgrad.1,hgrad.2,(partial_scale_at_one hr).deriv]
  simp [smul_eq_mul,mul_comm]

private theorem quotient_off_diagonal {a b : ℝ} (hne : b ≠ a)
    (hb : DifferentiableAt ℝ (F 1) b) :
    HasDerivAt (quadraticGapQuotient (F 1) a)
      ((deriv (F 1) b * (b-a) - 2*(F 1 b-F 1 a))/(b-a)^3) b := by
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hne
  have hnum := hb.hasDerivAt.sub_const (F 1 a)
  have hden := ((hasDerivAt_id b).sub_const a).pow 2
  have h := HasDerivAt.fun_div hnum hden (by change (b-a)^2 ≠ 0; exact pow_ne_zero 2 hn)
  have he : quadraticGapQuotient (F 1) a =ᶠ[𝓝 b] (fun x => (F 1 x-F 1 a)/(x-a)^2) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with x hx
    simp [quadraticGapQuotient,hx]
  convert h.congr_of_eventuallyEq he using 1
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [hn]

private theorem moving_quotient_hasDerivAt
    {a b A B : ℝ → ℝ} {sa sb ga gb e : ℝ}
    (ha : HasDerivAt a sa 1) (hb : HasDerivAt b sb 1)
    (hA : HasDerivAt A ga 1) (hB : HasDerivAt B (gb + e * sb) 1)
    (hne : b 1 ≠ a 1)
    (hstationary : e * (b 1 - a 1) = 2 * (B 1 - A 1)) :
    HasDerivAt (fun t => (B t - A t) / (b t - a t)^2)
      ((gb - ga) / (b 1 - a 1)^2 +
        2 * ((B 1 - A 1) / (b 1 - a 1)^2) * sa / (b 1 - a 1)) 1 := by
  have hn : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hne
  have hnum : HasDerivAt (fun t => B t - A t) (gb + e * sb - ga) 1 :=
    by change HasDerivAt (B - A) _ _; exact HasDerivAt.sub hB hA
  have hdiff : HasDerivAt (fun t => b t - a t) (sb - sa) 1 :=
    by change HasDerivAt (b - a) _ _; exact HasDerivAt.sub hb ha
  have h := HasDerivAt.fun_div hnum (HasDerivAt.pow hdiff 2) (pow_ne_zero _ hn)
  convert h using 1
  simp only [Pi.pow_apply]
  norm_num
  field_simp [hn]
  linear_combination -sb * hstationary

private theorem minimum_value_hasDerivWithinAt {a b : ℝ → ℝ}
    (hoptA : ∀ t ∈ Ioc (0:ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (F t) (Ioo 0 1) (a t))
    (hoptB : ∀ t ∈ Ioc (0:ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (F t) (a t)) (Ioo 0 1) (b t)) :
    let k (t : ℝ) := quadraticGapQuotient (F t) (a t) (b t)
    let d := b 1-a 1
    let sa := negativeMixed (a 1) (Real.sqrt (1-a 1)) / iteratedDeriv 2 (F 1) (a 1)
    HasDerivWithinAt k
      ((G (b 1) (Real.sqrt (1-b 1))-G (a 1) (Real.sqrt (1-a 1)))/d^2 +
        2*k 1*sa/d) (Iic 1) 1 := by
  have hunit : (1:ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨A,B,hA,hB,hAs,hBs,hAe,hBe,hAd⟩ :=
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths.scale_optimizer_paths_at_one
      a b hoptA hoptB
  obtain ⟨ha,ham⟩ := hoptA 1 hunit
  obtain ⟨hb,hbm⟩ := hoptB 1 hunit
  obtain ⟨a₀,ha₀,hu,_,_,hleft⟩ := scale_gap_quotient_minimizer_left hunit
  have ha₀' : a₀ ∈ Ioo 0 1 := ⟨by linarith [ha₀.1],ha₀.2⟩
  have hm₀ := normalize_minimizer hunit ha₀' ((hu (a₀,1)).mpr rfl).2
  have heqa := (normalizedCost_strictConvex hunit).eq_of_isMinOn ham hm₀ ha ha₀'
  have hba : b 1 < a 1 := by
    rw [heqa]
    exact hleft (b 1) hb (heqa ▸ hbm)
  let ga := G (a 1) (Real.sqrt (1-a 1))
  let gb := G (b 1) (Real.sqrt (1-b 1))
  let sa := negativeMixed (a 1) (Real.sqrt (1-a 1)) / iteratedDeriv 2 (F 1) (a 1)
  let sb := deriv B 1
  let e := deriv (F 1) (b 1)
  have hAderiv : HasDerivAt A sa 1 := by
    rw [mixed_eq ha,(derivative_of_partial_scale_at_one ha).deriv,neg_neg] at hAd
    exact hAd
  have hBderiv : HasDerivAt B sb 1 := (hBs.differentiableAt (by norm_num)).hasDerivAt
  have haStat := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hAv : HasDerivAt (fun t => F t (A t)) ga 1 := by
    simpa only [hA,haStat,zero_mul,add_zero] using
      hasDerivAt_cost_path (hA.symm ▸ ha) hAderiv
  have hBv : HasDerivAt (fun t => F t (B t)) (gb+e*sb) 1 := by
    simpa only [hB] using hasDerivAt_cost_path (hB.symm ▸ hb) hBderiv
  have hf : DifferentiableAt ℝ (F 1) (b 1) := by
    have h := ((pairedCost_smooth hb (endpoint_design_pos hb)).differentiableAt
      (by norm_num)).hasFDerivAt.comp (b 1)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) 1 (b 1))
    exact h.differentiableAt
  have hx := (hbm.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
  rw [(quotient_off_diagonal hba.ne hf).deriv,div_eq_zero_iff] at hx
  have hstation :
      e*(B 1-A 1) = 2*(F 1 (B 1)-F 1 (A 1)) := by
    rw [hA,hB]
    exact sub_eq_zero.mp (hx.resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr hba.ne)))
  have hne : B 1 ≠ A 1 := by simpa only [hA,hB] using hba.ne
  have hD := moving_quotient_hasDerivAt hAderiv hBderiv hAv hBv hne hstation
  have hsep := hBs.continuousAt.eventually_lt hAs.continuousAt (by simpa only [hA,hB] using hba)
  have heq : (fun t => quadraticGapQuotient (F t) (a t) (b t)) =ᶠ[𝓝[Iic 1] 1]
      (fun t => (F t (B t)-F t (A t))/(B t-A t)^2) := by
    filter_upwards [hAe,hBe,hsep.filter_mono nhdsWithin_le_nhds] with t ha' hb' hsep'
    simp [← ha', ← hb', quadraticGapQuotient, hsep'.ne]
  have hpt : quadraticGapQuotient (F 1) (a 1) (b 1) =
      (F 1 (B 1)-F 1 (A 1))/(B 1-A 1)^2 := by
    simp [hA,hB,quadraticGapQuotient,hba.ne]
  have hv := hD.hasDerivWithinAt.congr_of_eventuallyEq heq hpt
  simpa only [hA,hB,← show quadraticGapQuotient (F 1) (a 1) (b 1) =
       (F 1 (b 1)-F 1 (a 1))/(b 1-a 1)^2 by simp [quadraticGapQuotient,hba.ne]] using hv



open Set Inclusion


open Set Filter Inclusion
open scoped Topology ContDiff

private def E (r s : ℝ) := (1+s)*(1/r^2+1/r+1/s^2)-1/(4*r)



private abbrev M := negativeMixed

private def C (r s : ℝ) := (1+s)*(6/r^4+2/r^3+2/s^6) -
  (-2/r^3-1/r^2+1/s^4)/s - (1/r^2+1/r+1/s^2)/(4*s^3) - 1/(2*r^3)

private theorem E_frac {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (he : s^2=1-r) :
    E r s = (4*(1+s)-r*s^2)/(4*r^2*s^2) := by
  unfold E
  field_simp [hr.ne',hs.ne']
  linear_combination (4*r+4)*(1+s)*he

private theorem G_frac {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    G r s = -(2+s^3)/(4*r*s^3) := by
  unfold G
  field_simp [hr.ne',hs.ne']
  ring

private def curvatureNumerator (r s : ℝ) :=
  (1+s)*(24*s^6+8*r*s^6+8*r^4)
    -(-8*r*s^5-4*r^2*s^5+4*r^4*s)
    -(r^2*s^3+r^3*s^3+r^4*s) - 2*r*s^6

private theorem curvature_frac {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    C r s = curvatureNumerator r s/(4*r^4*s^6) := by
  unfold C curvatureNumerator
  field_simp [hr.ne',hs.ne']
  ring

private theorem mixed_frac {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    M r s = (3*r-2*s^2-s^5)/(4*r^2*s^5) := by
  unfold M negativeMixed
  field_simp [hr.ne',hs.ne']
  ring

private theorem numerical_slope {a b sa sb : ℝ}
    (ha : a ∈ Icc 0.7047012898 0.7047013007)
    (hb : b ∈ Icc 0.5897341295 0.5897469400)
    (hsa : sa ∈ Icc 0.54341393 0.54341394)
    (hsb : sb ∈ Icc 0.64051 0.64052)
    (hsa2 : sa^2=1-a) :
    let d := a-b
    let k := (E b sb-E a sa)/d^2
    let slope := (G b sb-G a sa)/d^2 - 2*k*(M a sa/C a sa)/d
    slope ∈ Ioo (-42:ℝ) (-41) := by
  have ha' : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hb' : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have hsa' : 0 < sa := lt_of_lt_of_le (by norm_num) hsa.1
  have hsb' : 0 < sb := lt_of_lt_of_le (by norm_num) hsb.1
  have hEa : E a sa ∈ Icc 10.169963 10.169966 := by
    rw [E_frac ha' hsa' hsa2]
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
    · apply (div_le_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
  have hi₁ : 1/b^2 ∈ Icc 2.87520 2.87533 := by
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
    · apply (div_le_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
  have hi₂ : 1/b ∈ Icc 1.69564 1.69568 := by
    constructor
    · apply (le_div_iff₀ hb').mpr
      dyadic_interval +kernel [prec := 52]
    · apply (div_le_iff₀ hb').mpr
      dyadic_interval +kernel [prec := 52]
  have hi₃ : 1/sb^2 ∈ Icc 2.43744 2.43752 := by
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
    · apply (div_le_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
  have hEb : E b sb ∈ Icc 11.07315 11.07385 := by
    unfold E
    rw [show 1/(4*b) = (1/b)/4 by ring]
    generalize h₁ : (1:ℝ)/b^2 = u at hi₁ ⊢
    generalize h₂ : (1:ℝ)/b = v at hi₂ ⊢
    generalize h₃ : (1:ℝ)/sb^2 = z at hi₃ ⊢
    rw [div_eq_mul_inv, show (4:ℝ)⁻¹ = 0.25 by norm_num, mul_comm v]
    dyadic_interval +kernel [prec := 52]
  have hGa : G a sa ∈ Icc (-4.776292) (-4.776289) := by
    rw [G_frac ha' hsa']
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
    · apply (div_le_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [prec := 52]
  have hGb : G b sb ∈ Icc (-3.65047) (-3.65020) := by
    rw [G_frac hb' hsb']
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [binSplit := 2, prec := 52]
    · apply (div_le_iff₀ (by positivity)).mpr
      dyadic_interval +kernel [binSplit := 2, prec := 52]
  have hP : 0 < curvatureNumerator a sa := by
    unfold curvatureNumerator
    dyadic_interval +kernel [prec := 52]
  have hapt : M a sa / C a sa ∈ Icc 0.10644 0.10647 := by
    rw [mixed_frac ha' hsa',curvature_frac ha' hsa']
    have he : (3*a-2*sa^2-sa^5)/(4*a^2*sa^5) / (curvatureNumerator a sa/(4*a^4*sa^6))
        = (a^2*sa*(3*a-2*sa^2-sa^5))/curvatureNumerator a sa := by
      field_simp [ha'.ne',hsa'.ne',hP.ne']
    rw [he]
    constructor
    · apply (le_div_iff₀ hP).mpr
      unfold curvatureNumerator
      dyadic_interval +kernel [prec := 52]
    · apply (div_le_iff₀ hP).mpr
      unfold curvatureNumerator
      dyadic_interval +kernel [prec := 52]
  let d := a-b
  have hd : d ∈ Icc 0.11495 0.11497 := by
    change a-b ∈ _
    dyadic_interval +kernel [prec := 52]
  have hd' : 0 < d := lt_of_lt_of_le (by norm_num) hd.1
  let k := (E b sb-E a sa)/d^2
  have hk : k ∈ Icc 68.32 68.42 := by
    dsimp only [k]
    generalize hea : E a sa = ea at hEa ⊢
    generalize heb : E b sb = eb at hEb ⊢
    constructor
    · apply (le_div_iff₀ (pow_pos hd' 2)).mpr
      dyadic_interval +kernel [prec := 52]
    · apply (div_le_iff₀ (pow_pos hd' 2)).mpr
      dyadic_interval +kernel [prec := 52]
  let g := G b sb-G a sa
  have hg : g ∈ Icc 1.1257 1.1262 := by
    have hlo := sub_le_sub hGb.1 hGa.2
    have hhi := sub_le_sub hGb.2 hGa.1
    exact ⟨by dsimp [g]; linarith,by dsimp [g]; linarith⟩
  let p := M a sa / C a sa
  change g/d^2 - 2*k*p/d ∈ _
  have he : g/d^2 - 2*k*p/d = (g-2*k*p*d)/d^2 := by
    field_simp
  have hp : p ∈ Icc 0.10644 0.10647 := hapt
  rw [he]
  constructor
  · apply (lt_div_iff₀ (pow_pos hd' 2)).mpr
    dyadic_interval +kernel [prec := 52]
  · apply (div_lt_iff₀ (pow_pos hd' 2)).mpr
    dyadic_interval +kernel [prec := 52]



open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (endpointFirstDerivative endpointSecondDerivative hasDerivAt_endpointResidual
    hasDerivAt_endpointFirstDerivative)

private theorem hasDerivAt_F {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (normalizedCost 1) (endpointFirstDerivative x + 128*x) x := by
  have h := (hasDerivAt_endpointResidual hx).fun_add (((hasDerivAt_id x).pow 2).const_mul (64 : ℝ))
  convert h using 1
  · ext r
    change normalizedCost 1 r = normalizedCost 1 r - 64*r^2 + 64*r^2
    ring
  · change endpointFirstDerivative x + 128*x =
      endpointFirstDerivative x + 64*(2*x^(2-1)*1)
    ring

private theorem F_second_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (normalizedCost 1) x = endpointSecondDerivative x + 128 := by
  have he : (fun y => endpointFirstDerivative y + 128*y) =ᶠ[nhds x] deriv (normalizedCost 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_F hy).deriv.symm
  have h := (hasDerivAt_endpointFirstDerivative hx).fun_add ((hasDerivAt_id x).const_mul (128 : ℝ))
  rw [show iteratedDeriv 2 (normalizedCost 1) x = deriv (deriv (normalizedCost 1)) x by
    simp [iteratedDeriv_eq_iterate, Function.iterate_succ_apply'] ]
  simpa using (h.congr_of_eventuallyEq he.symm).deriv

private theorem costCurvature_profile {r : ℝ} (hr : r ∈ Ioo 0 1) :
    endpointSecondDerivative r + 128 = C r (Real.sqrt (1 - r)) := by
  let s := Real.sqrt (1 - r)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hr.2)
  have hsq : s^2 = 1 - r := Real.sq_sqrt (sub_pos.mpr hr.2).le
  unfold endpointSecondDerivative C
  change 6 * r⁻¹^4 * ((1 - r)⁻¹ + s⁻¹) -
    4 * r⁻¹^3 * ((1 - r)⁻¹^2 + s⁻¹^3 / 2) +
    r⁻¹^2 * (2 * (1 - r)⁻¹^3 + 3 * s⁻¹^5 / 4) - r⁻¹^3 / 2 - 128 + 128 =
    (1 + s) * (6 / r^4 + 2 / r^3 + 2 / s^6) - (-2 / r^3 - 1 / r^2 + 1 / s^4) / s -
      (1 / r^2 + 1 / r + 1 / s^2) / (4 * s^3) - 1 / (2 * r^3)
  have he : r = 1 - s^2 := by linarith
  rw [← hsq]
  field_simp [hr.1.ne', hs.ne']
  rw [he]
  ring



private theorem endpoint_curvature_formula {r : ℝ} (hr : r ∈ Ioo 0 1) :
    iteratedDeriv 2 (normalizedCost 1) r = C r (Real.sqrt (1-r)) := by
  rw [F_second_eq hr, costCurvature_profile hr]
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)


private theorem endpoint_value_formula {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    normalizedCost 1 r = E r (Real.sqrt (1-r)) := by
  let s := Real.sqrt (1-r)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hr.2)
  have hs2 : s^2 = 1-r := Real.sq_sqrt (sub_pos.mpr hr.2).le
  change normalizedCost 1 r = E r s
  rw [E_frac hr.1 hs hs2]
  unfold normalizedCost
  simp only [one_mul]
  change (1+s)/(r^2*(1-r))-1/(4*r) = _
  rw [← hs2]
  field_simp [hr.1.ne',hs.ne']

/-- The left derivative of the attained coefficient lies strictly between −42 and −41. -/
theorem unit_gap_coefficient_left_derivative :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      let k (t : ℝ) := quadraticGapQuotient (profile t) (a t) (b t)
      ∃ L ∈ Ioo (-42 : ℝ) (-41),
        Tendsto (fun t => (k t - k 1) / (t - 1)) (𝓝[Iio 1] 1) (𝓝 L) ∧
        ∀ᶠ t in 𝓝[Iio 1] 1, k 1 < k t := by
  dsimp only
  intro a b hoptA hoptB
  have hunit : (1:ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨ha,ham⟩ := hoptA 1 hunit
  obtain ⟨hb,hbm⟩ := hoptB 1 hunit
  obtain ⟨hsa, hsb⟩ :=
    D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths.endpoint_optimizer_sqrt_brackets
      ha hb ham hbm
  let sa := Real.sqrt (1 - a 1)
  let sb := Real.sqrt (1 - b 1)
  have haSq : sa ^ 2 = 1 - a 1 := Real.sq_sqrt (sub_pos.mpr ha.2).le
  have hbSq : sb ^ 2 = 1 - b 1 := Real.sq_sqrt (sub_pos.mpr hb.2).le
  have haRange : a 1 ∈ Icc 0.7047012898 0.7047013007 := by
    have hlo : 0.54341393 ≤ sa := by convert hsa.1 using 1; norm_num
    have hhi : sa ≤ 0.54341394 := by convert hsa.2 using 1; norm_num
    have hpl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.54341393) hlo 2
    have hpu := pow_le_pow_left₀ (Real.sqrt_nonneg (1 - a 1)) hhi 2
    rw [haSq] at hpl hpu
    norm_num at hpl hpu
    exact ⟨by linarith, by linarith⟩
  have hbRange : b 1 ∈ Icc 0.5897341295 0.5897469400 := by
    have hlo : 0.64051 ≤ sb := by convert hsb.1 using 1; norm_num
    have hhi : sb ≤ 0.64052 := by convert hsb.2 using 1; norm_num
    have hpl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.64051) hlo 2
    have hpu := pow_le_pow_left₀ (Real.sqrt_nonneg (1 - b 1)) hhi 2
    rw [hbSq] at hpl hpu
    norm_num at hpl hpu
    exact ⟨by linarith, by linarith⟩
  have haRoot : sa ∈ Icc 0.54341393 0.54341394 := by
    convert hsa using 1; norm_num
  have hbRoot : sb ∈ Icc 0.64051 0.64052 := by
    convert hsb using 1; norm_num
  have hba : b 1 < a 1 := by linarith [haRange.1,hbRange.2]
  let d := a 1-b 1
  let k (t : ℝ) := quadraticGapQuotient (normalizedCost t) (a t) (b t)
  have hd : b 1-a 1 = -d := by dsimp [d]; ring
  have hk : k 1 = (E (b 1) sb-E (a 1) sa)/d^2 := by
    unfold k quadraticGapQuotient
    rw [ite_eq_right hba.ne,hd,neg_sq,endpoint_value_formula ha,endpoint_value_formula hb]
  have hc : iteratedDeriv 2 (normalizedCost 1) (a 1) = C (a 1) sa := by
    exact endpoint_curvature_formula ha
  have hcert := numerical_slope haRange hbRange haRoot hbRoot
    (show sa^2 = 1-a 1 from Real.sq_sqrt (sub_pos.mpr ha.2).le)
  let L := (G (b 1) sb-G (a 1) sa)/d^2 - 2*k 1*(M (a 1) sa/C (a 1) sa)/d
  have hlo : L ∈ Ioo (-42:ℝ) (-41) := by
    dsimp only at hcert
    simpa only [L,hk,d] using hcert
  have hderiv := minimum_value_hasDerivWithinAt hoptA hoptB
  dsimp only at hderiv
  change HasDerivWithinAt k
    ((G (b 1) sb-G (a 1) sa)/(b 1-a 1)^2 +
      2*k 1*(M (a 1) sa/iteratedDeriv 2 (normalizedCost 1) (a 1))/(b 1-a 1))
    (Iic 1) 1 at hderiv
  rw [hc,hd,neg_sq,div_neg,← sub_eq_add_neg] at hderiv
  have hex : HasDerivWithinAt k L (Iio 1) 1 := hderiv.mono Iio_subset_Iic_self
  have hs : slope k 1 = (fun t => (k t-k 1)/(t-1)) :=
    funext fun t => slope_def_field k 1 t
  have hlim := (hasDerivWithinAt_iff_tendsto_slope'
    (show (1:ℝ) ∉ Iio 1 by simp)).mp hex
  rw [hs] at hlim
  refine ⟨L, hlo, hlim, ?_⟩
  have hL : L < 0 := hlo.2.trans (by norm_num)
  have hsign : ∀ᶠ t in 𝓝[Iio 1] (1 : ℝ), (k t - k 1) / (t - 1) < 0 :=
    hlim (Iio_mem_nhds hL)
  have hlt : ∀ᶠ t in 𝓝[Iio 1] (1 : ℝ), t < 1 := self_mem_nhdsWithin
  filter_upwards [hsign, hlt] with t hq ht
  have hden : t - 1 < 0 := sub_neg.mpr ht
  have hnum := mul_pos_of_neg_of_neg hq hden
  rw [div_mul_cancel₀ _ hden.ne] at hnum
  exact sub_pos.mp hnum


end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUnitSlope
