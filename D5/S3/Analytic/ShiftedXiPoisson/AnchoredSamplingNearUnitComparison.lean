/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingNearUnitComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.MeanValue]
   utility: none
   digest: On the explicit interval from 9999/10000 to unit scale the attained gap exceeds the unit value. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths

import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison

open Set Filter
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate (near_unit_gap_certificate)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
  (costPair costPair_smooth cost_differentiableAt gapStationaryEquation
    hasDerivAt_gap_of_off_diagonal costRadial_smooth implicit_branch_with_derivative)

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost_strictConvex normalize_minimizer)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_unique)

private theorem minimizer_bracket_of_test_derivatives {f : ℝ → ℝ} {lo hi a dl dh : ℝ}
    (hc : StrictConvexOn ℝ (Ioo (0:ℝ) 1) f)
    (hlo : lo ∈ Ioo (0:ℝ) 1) (hhi : hi ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (ham : IsMinOn f (Ioo (0:ℝ) 1) a) (had : DifferentiableAt ℝ f a)
    (hld : HasDerivAt f dl lo) (hhd : HasDerivAt f dh hi) (hln : dl < 0) (hhp : 0 < dh) :
    a ∈ Ioo lo hi := by
  have hzero := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  constructor
  · by_contra! h
    rcases h.eq_or_lt with h | hn
    · have he := h.symm ▸ hzero
      rw [hld.deriv] at he
      linarith
    · have hm := (hc.convexOn.deriv_le_slope ha hlo hn had).trans
        (hc.convexOn.slope_le_deriv ha hlo hn hld.differentiableAt)
      rw [hzero, hld.deriv] at hm
      linarith
  · by_contra! h
    rcases h.eq_or_lt with h | hn
    · have he := h ▸ hzero
      rw [hhd.deriv] at he
      linarith
    · have hm := (hc.convexOn.deriv_le_slope hhi ha hn hhd.differentiableAt).trans
        (hc.convexOn.slope_le_deriv hhi ha hn had)
      rw [hzero,hhd.deriv] at hm
      linarith


private theorem positive_rad {t r : ℝ} (ht : t ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    0 < 1-t*r := by
  have h := mul_le_mul_of_nonneg_right ht hr.1.le
  linarith [hr.2]

private theorem cost_target {t : ℝ} (ht : t ∈ Icc 0.9999 1) : t ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) ht.1, ht.2⟩

private theorem bound_actual_a {t a : ℝ} (ht : t ∈ Icc 0.9999 1) (ha : a ∈ Ioo (0:ℝ) 1)
    (ham : IsMinOn (normalizedCost t) (Ioo (0:ℝ) 1) a) :
    a ∈ Icc (0.70469:ℝ) 0.70471 := by
  have hl : (0.70469 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hh : (0.70471 : ℝ) ∈ Ioo 0 1 := by norm_num
  obtain ⟨hlo,hhi⟩ := (near_unit_gap_certificate t ht).1
  exact Ioo_subset_Icc_self (minimizer_bracket_of_test_derivatives
    (normalizedCost_strictConvex (cost_target ht)) hl hh ha ham
    (cost_differentiableAt ha (positive_rad ht.2 ha))
    (cost_differentiableAt hl (positive_rad ht.2 hl)).hasDerivAt
    (cost_differentiableAt hh (positive_rad ht.2 hh)).hasDerivAt
    (lt_of_le_of_lt hlo (by norm_num)) (lt_of_lt_of_le (by norm_num) hhi))

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (scale_gap_quotient_minimizer_left)

private theorem bound_actual_b {t a b : ℝ} (ht : t ∈ Icc 0.9999 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ham : IsMinOn (normalizedCost t) (Ioo (0:ℝ) 1) a)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo (0:ℝ) 1) b) :
    b ∈ Icc (0.5875:ℝ) 0.592 := by
  let ht' := cost_target ht
  obtain ⟨a₀, ha₀, hu, hcv, _⟩ := scale_gap_quotient_unique ht'
  have ha₀' : a₀ ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) ha₀.1, ha₀.2⟩
  have ha₀m := normalize_minimizer ht' ha₀' ((hu (a₀, 1)).mpr rfl).2
  have hea := (normalizedCost_strictConvex ht').eq_of_isMinOn ham ha₀m ha ha₀'
  have hconv : StrictConvexOn ℝ (Ioo (0:ℝ) 1) (quadraticGapQuotient (normalizedCost t) a) := by
    rwa [hea]
  obtain ⟨a₁, ha₁, hu₁, _, _, hleft⟩ := scale_gap_quotient_minimizer_left ht'
  have ha₁' : a₁ ∈ Ioo (0:ℝ) 1 := ⟨lt_trans (by norm_num) ha₁.1, ha₁.2⟩
  have ha₁m := normalize_minimizer ht' ha₁' ((hu₁ (a₁, 1)).mpr rfl).2
  have hea₁ := (normalizedCost_strictConvex ht').eq_of_isMinOn ham ha₁m ha ha₁'
  have hba : b < a := by
    rw [hea₁]
    exact hleft b hb (hea₁ ▸ hbm)
  have haR := bound_actual_a ht ha ham
  have hl : (0.5875 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hh : (0.592 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hla : (0.5875 : ℝ) < a := lt_of_lt_of_le (by norm_num) haR.1
  have hha : (0.592 : ℝ) < a := lt_of_lt_of_le (by norm_num) haR.1
  obtain ⟨hlo,hhi⟩ := (near_unit_gap_certificate t ht).2.1 a haR
  have hd (r : ℝ) (hr : r ∈ Ioo 0 1) (hra : r < a) :=
    hasDerivAt_gap_of_off_diagonal hra.ne (cost_differentiableAt hr (positive_rad ht.2 hr))
  have hLn : gapStationaryEquation (fun _ => a) (t, 0.5875) / (0.5875-a)^3 < 0 := by
    apply div_neg_of_pos_of_neg
    · unfold gapStationaryEquation
      exact lt_of_lt_of_le (by norm_num) hlo
    · exact Odd.pow_neg (by decide) (sub_neg.mpr hla)
  have hHp : 0 < gapStationaryEquation (fun _ => a) (t, 0.592) / (0.592-a)^3 := by
    apply div_pos_of_neg_of_neg
    · unfold gapStationaryEquation
      exact lt_of_le_of_lt hhi (by norm_num)
    · exact Odd.pow_neg (by decide) (sub_neg.mpr hha)
  exact Ioo_subset_Icc_self (minimizer_bracket_of_test_derivatives hconv hl hh hb hbm
    (hd b hb hba).differentiableAt (hd _ hl hla) (hd _ hh hha) hLn hHp)

private theorem actual_a_derivative {a : ℝ → ℝ}
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    {t : ℝ} (ht : t ∈ Icc 0.9999 1) :
    HasDerivWithinAt a
      (-deriv (fun u => deriv (normalizedCost u) (a t)) t / deriv (deriv (normalizedCost t)) (a t))
      (Icc 0.9999 1) t := by
  obtain ⟨ha,ham⟩ := hopt t (cost_target ht)
  have hp := positive_rad ht.2 ha
  have haR := bound_actual_a ht ha ham
  have hstat := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hcurv := ((near_unit_gap_certificate t ht).2.2 (a t) haR 0.59 (by norm_num)).1
  have hdpos : 0 < deriv (deriv (normalizedCost t)) (a t) := by linarith
  have hSmooth := costRadial_smooth (p := (t,a t)) ha hp
  have hDiff : DifferentiableAt ℝ (fun r => deriv (normalizedCost t) r) (a t) :=
    (hSmooth.differentiableAt (by norm_num)).comp (a t)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a t)).differentiableAt
  obtain ⟨A, hAt, hAs, hAz, hAd⟩ := implicit_branch_with_derivative
    (equation := fun q => deriv (normalizedCost q.1) q.2)
    hSmooth hstat hDiff.hasDerivAt hdpos.ne'
  have hAm : ∀ᶠ u in 𝓝 t, A u ∈ Ioo 0 1 := by
    apply hAs.continuousAt
    rw [hAt]
    exact isOpen_Ioo.mem_nhds ha
  have hAe : A =ᶠ[𝓝[Icc 0.9999 1] t] a := by
    have hmem : ∀ᶠ u in 𝓝[Icc 0.9999 1] t, u ∈ Icc 0.9999 1 := self_mem_nhdsWithin
    filter_upwards [hmem,hAm.filter_mono nhdsWithin_le_nhds,hAz.filter_mono nhdsWithin_le_nhds] with u hu hU hZ
    have hU' := cost_target hu
    obtain ⟨hau, hauM⟩ := hopt u hU'
    have hc := normalizedCost_strictConvex hU'
    have hmin : IsMinOn (normalizedCost u) (Ioo 0 1) (A u) := by
      apply hc.convexOn.isMinOn_of_rightDeriv_eq_zero
      · simpa only [interior_Ioo] using hU
      · have hhd := (cost_differentiableAt hU (positive_rad hu.2 hU)).hasDerivAt
        rw [hZ] at hhd
        exact hhd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
    exact hc.eq_of_isMinOn hmin hauM hU hau
  exact hAd.hasDerivWithinAt.congr_of_eventuallyEq hAe.symm hAt.symm


private theorem fixed_b_slope {a : ℝ → ℝ}
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (normalizedCost t) (Ioo 0 1) (a t))
    {t b : ℝ} (ht : t ∈ Icc 0.9999 1) (hb : b ∈ Icc 0.5875 0.592) :
    ∃ m < 0, HasDerivWithinAt
      (fun u => quadraticGapQuotient (normalizedCost u) (a u) b) m (Icc 0.9999 1) t := by
  obtain ⟨ha,ham⟩ := hopt t (cost_target ht)
  have haR := bound_actual_a ht ha ham
  have hb' : b ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) hb.1,lt_of_le_of_lt hb.2 (by norm_num)⟩
  let ap := -deriv (fun u => deriv (normalizedCost u) (a t)) t /
    deriv (deriv (normalizedCost t)) (a t)
  let ga := deriv (fun u => normalizedCost u (a t)) t
  let gb := deriv (fun u => normalizedCost u b) t
  have hA : HasDerivWithinAt a ap (Icc 0.9999 1) t := actual_a_derivative hopt ht
  have hp := positive_rad ht.2 ha
  have hfd := ((costPair_smooth (p := (t,a t)) ha hp).differentiableAt (by norm_num)).hasFDerivAt
  let L := fderiv ℝ costPair (t,a t)
  have h₁ : L (1,0) = ga := by
    have hc := hfd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t (a t))
    exact hc.hasDerivAt.deriv.symm
  have h₂ : L (0,1) = 0 := by
    have hc := hfd.comp (a t) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a t))
    exact hc.hasDerivAt.deriv.symm.trans ((ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero)
  have hDiffPairB : DifferentiableAt ℝ costPair (t,b) :=
    (costPair_smooth hb' (positive_rad ht.2 hb')).differentiableAt (by norm_num)
  have hDiffB : DifferentiableAt ℝ (fun u => normalizedCost u b) t := by
    change DifferentiableAt ℝ (costPair ∘ (fun u : ℝ => (u,b))) t
    exact hDiffPairB.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t b).differentiableAt
  have hbv : HasDerivWithinAt (fun u => normalizedCost u b) gb (Icc 0.9999 1) t :=
    hDiffB.hasDerivAt.hasDerivWithinAt
  have hav : HasDerivWithinAt (fun u => normalizedCost u (a u)) ga (Icc 0.9999 1) t := by
    have hpair := (hasDerivAt_id t).hasDerivWithinAt.prodMk hA
    have hh := hfd.comp_hasDerivWithinAt t hpair
    have hsplit : ((1,ap) : ℝ × ℝ) = ((1,0) : ℝ × ℝ) + ap • ((0,1) : ℝ × ℝ) := by
      apply Prod.ext
      · change (1:ℝ) = 1+ap*0
        ring
      · change ap = 0+ap*1
        ring
    change HasDerivWithinAt (fun u => normalizedCost u (a u)) (L (1,ap)) _ _ at hh
    rwa [hsplit,map_add,map_smul,h₁,h₂,smul_zero,add_zero] at hh
  have hba (u) (hu : u ∈ Icc (0.9999:ℝ) 1) : b < a u := by
    obtain ⟨ham',hmm'⟩ := hopt u (cost_target hu)
    have har := bound_actual_a hu ham' hmm'
    linarith [hb.2,har.1]
  let d := a t - b
  let m := (gb-ga)/d^2 - 2*(normalizedCost t b-normalizedCost t (a t))*ap/d^3
  have hd : 0 < d := sub_pos.mpr (hba t ht)
  have hexpr : m =
      (gb-ga)/d^2 + 2*(normalizedCost t b-normalizedCost t (a t))*
        deriv (fun u => deriv (normalizedCost u) (a t)) t /
          (d^3 * deriv (deriv (normalizedCost t)) (a t)) := by
    have hc : 0 < deriv (deriv (normalizedCost t)) (a t) := by
      linarith [((near_unit_gap_certificate t ht).2.2 (a t) haR b hb).1]
    dsimp only [m,ap]
    field_simp [hc.ne',hd.ne']
    ring
  refine ⟨m, ?_, ?_⟩
  · rw [hexpr]
    exact lt_of_le_of_lt ((near_unit_gap_certificate t ht).2.2 (a t) haR b hb).2 (by norm_num)
  have hden := (hA.sub_const b).pow 2
  have h := (hbv.fun_sub hav).fun_div hden (pow_ne_zero 2 hd.ne')
  have hf : HasDerivWithinAt
      (fun u => (normalizedCost u b-normalizedCost u (a u))/(a u-b)^2) m
      (Icc 0.9999 1) t := by
    convert h using 1
    dsimp only [m,d]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp [show a t-b ≠ 0 from hd.ne']
  apply hf.congr
  · intro u hu
    rw [quadraticGapQuotient,ite_eq_right (hba u hu).ne,show b-a u = -(a u-b) by ring,neg_sq]
  · rw [quadraticGapQuotient,ite_eq_right (hba t ht).ne,show b-a t = -(a t-b) by ring,neg_sq]

/-- On the explicit left interval, the attained normalized quadratic-gap coefficient
strictly exceeds its unit-scale value. -/
theorem near_unit_gap_strict_comparison :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
        IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∀ t ∈ Ico (0.9999 : ℝ) 1,
        quadraticGapQuotient (profile 1) (a 1) (b 1) <
          quadraticGapQuotient (profile t) (a t) (b t) := by
  dsimp only
  intro a b ha hb t ht
  have ht' : t ∈ Icc (0.9999:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have hu : (1:ℝ) ∈ Icc 0.9999 1 := by norm_num
  obtain ⟨hat,ham⟩ := ha t (cost_target ht')
  obtain ⟨hbt,hbm⟩ := hb t (cost_target ht')
  have hbR := bound_actual_b ht' hat hbt ham hbm
  let Q := fun u : ℝ => quadraticGapQuotient (normalizedCost u) (a u) (b t)
  have hanti : StrictAntiOn Q (Icc 0.9999 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro u hU
      obtain ⟨m,_,hm⟩ := fixed_b_slope ha hU hbR
      exact hm.continuousWithinAt
    · rw [interior_Icc]
      intro u hU
      obtain ⟨m,hneg,hm⟩ := fixed_b_slope ha (Ioo_subset_Icc_self hU) hbR
      rw [(hm.hasDerivAt (Icc_mem_nhds hU.1 hU.2)).deriv]
      exact hneg
  exact lt_of_le_of_lt ((hb 1 (cost_target hu)).2 hbt) (hanti ht' hu ht.2)


end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitComparison
