/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathSampleLocalization
   generality: I
   mirror - B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/AllPathSampleLocalization
   mirror - E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Relative localization of near-minimizing Hessian samples for arbitrary moving caps. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteOffsetLocalization
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedSampleLocalization
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalSampleLocalization

/-! Localization in the intrinsic half-gap scale of the moving scalar profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization

open Set Filter Topology
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap
open ProfileHalfGap SaturatedMovingCapWeakGap

open private centeredMinimum centered_minimum_continuous centered_minimum_interior
  normalizedOffset glue_sequence_limit capForOffset capForOffset_limit
  offset_capForOffset_eventuallyEq positive_time_sequence negativeFallbackOffset
  negativeFallbackOffset_limit negative_scalar_limit
  fourth_root_balance quarter_root_four from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap

private theorem negative_optimizer_scale {ι : Type*} {l : Filter ι}
    {A b D : ℝ} (hA : 0 < A) (hD : 0 < D)
    {w z : ι → ℝ} (hw : Tendsto w l atBot) (hz : ∀ n, 0 < z n)
    (hRoot : ∀ n, 2 * (z n) ^ 4 * (A * z n + D * max 0 (z n - w n)) = 3 * b) :
    Tendsto (fun n => (-w n) ^ ((4 : ℝ)⁻¹) * z n) l
      (𝓝 ((3 * b / (2 * D)) ^ ((4 : ℝ)⁻¹))) := by
  let C := 3 * b / (2 * D)
  have hIdentity : ∀ᶠ n in l, (-w n) * (z n) ^ 4 = C - ((A + D) / D) * (z n) ^ 5 := by
    filter_upwards [hw.eventually_lt_atBot 0] with n hn
    have h := hRoot n
    rw [max_eq_right (sub_pos.mpr (hn.trans (hz n))).le] at h
    dsimp [C]
    apply (eq_sub_iff_add_eq).2
    field_simp
    linarith only [h]
  have hWneg : Tendsto (fun n => -w n) l atTop := tendsto_neg_atBot_atTop.comp hw
  have hUpper : Tendsto (fun n => C / (-w n)) l (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hWneg).const_mul C
  have hPower : Tendsto (fun n => (z n) ^ 4) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => pow_nonneg (hz n).le _) ?_ hUpper
    filter_upwards [hIdentity,hw.eventually_lt_atBot 0] with n h hn
    apply (le_div_iff₀ (neg_pos.mpr hn)).2
    have hTerm := mul_nonneg (div_pos (add_pos hA hD) hD).le (pow_nonneg (hz n).le 5)
    linarith only [h,hTerm]
  have hCont := Real.continuous_rpow_const (q := (4 : ℝ)⁻¹) (by norm_num)
  have hZero : Tendsto z l (𝓝 0) := by
    have ht := (hCont.continuousAt (x := (0 : ℝ)).tendsto).comp hPower
    rw [Real.zero_rpow (by norm_num : (4 : ℝ)⁻¹ ≠ 0)] at ht
    exact ht.congr fun n => Real.pow_rpow_inv_natCast (hz n).le (by decide : (4 : ℕ) ≠ 0)
  have hProd : Tendsto (fun n => (-w n) * (z n) ^ 4) l (𝓝 C) := by
    have ht := (tendsto_const_nhds (x := C)).sub ((hZero.pow 5).const_mul ((A + D) / D))
    simp only [zero_pow (by decide : (5 : ℕ) ≠ 0),mul_zero,sub_zero] at ht
    exact ht.congr' (hIdentity.mono fun _ h => h.symm)
  refine ((hCont.tendsto C).comp hProd).congr' ?_
  filter_upwards [hw.eventually_lt_atBot 0] with n hn
  change ((-w n) * (z n) ^ 4) ^ ((4 : ℝ)⁻¹) = _
  rw [Real.mul_rpow (neg_pos.mpr hn).le (pow_nonneg (hz n).le 4)]
  congr 1
  simpa only [Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (hz n).le (by decide : (4 : ℕ) ≠ 0)

private abbrev Sample := (ℝ × ℝ) × (ℝ × ℝ)

private noncomputable def sampleHessian (c β γ : ℝ) (p : Sample) : ℝ :=
  lineHessian (normalizeCost 1 β γ c) p.1 p.2

private noncomputable def sampleExcess (cap share : ℝ → ℝ) (t : ℝ) (p : Sample) : ℝ :=
  let H := sampleHessian (cap t) (t ^ 5 * share t) (t ^ 5 * (1 - share t))
  H p - sInf (H '' cappedUnitDirections)

open private feasible_nonempty from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Localization

private theorem exists_approximate_sample {rho c β γ ε : ℝ}
    (hr : anchorRadialNumerator rho = 0) (hc : c ∈ Ioo 0 1)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hε : 0 < ε) :
    ∃ p ∈ cappedUnitDirections, 0 ≤ sampleHessian c β γ p -
      sInf (sampleHessian c β γ '' cappedUnitDirections) ∧
      sampleHessian c β γ p - sInf (sampleHessian c β γ '' cappedUnitDirections) < ε := by
  let H := sampleHessian c β γ
  have hc' : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  have hBdd : BddBelow (H '' cappedUnitDirections) := by
    refine ⟨capBaseline rho c, ?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have hLower := (pure_anchor_glb_image hc hr).1 ⟨p,hp,rfl⟩
    have hInner := mul_nonneg hβ (fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hc' hp)
    have hOuter := mul_nonneg hγ (fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hc' hp)
    dsimp [H,sampleHessian]
    rw [hessian_add_weights hc' hp]
    exact hLower.trans ((le_add_of_nonneg_right hInner).trans (le_add_of_nonneg_right hOuter))
  obtain ⟨_,⟨p,hp,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt (feasible_nonempty.image H)
    (lt_add_of_pos_right (sInf (H '' cappedUnitDirections)) hε)
  exact ⟨p,hp,sub_nonneg.mpr (csInf_le hBdd ⟨p,hp,rfl⟩),sub_lt_iff_lt_add'.2 hlt⟩

private theorem extend_near_sample
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) (hr : rho ∈ Ioo 0 1)
    {cap share P : ℝ → ℝ} (hP : ∀ w, 0 < P w)
    (hShare : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1)
    {p : ℝ → Sample} (hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections)
    (hNear : Tendsto (fun t => sampleExcess cap share t (p t) /
      (t ^ 2 * P (normalizedOffset rho cap t))) (𝓝[>] 0) (𝓝 0))
    {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] 0)) (hxPos : ∀ n, 0 < x n)
    {glued : ℝ → ℝ} (hGlued : Tendsto glued (𝓝[>] 0) (𝓝 rho))
    (hEq : ∀ n, glued (x n) = cap (x n)) :
    ∃ q : ℝ → Sample, (∀ n, q (x n) = p (x n)) ∧
      (∀ᶠ t in 𝓝[>] 0, q t ∈ cappedUnitDirections) ∧
      Tendsto (fun t => sampleExcess glued share t (q t) /
        (t ^ 2 * P (normalizedOffset rho glued t))) (𝓝[>] 0) (𝓝 0) := by
  classical
  let scale (t : ℝ) := t ^ 2 * P (normalizedOffset rho glued t)
  have hScale {t : ℝ} (ht : 0 < t) : 0 < scale t := mul_pos (pow_pos ht _) (hP _)
  let Accept (t : ℝ) (r : Sample) := r ∈ cappedUnitDirections ∧
    0 ≤ sampleExcess glued share t r ∧ sampleExcess glued share t r < scale t * t
  let fallback (t : ℝ) : Sample := Classical.epsilon (Accept t)
  have hAccept : ∀ᶠ t in 𝓝[>] 0, Accept t (fallback t) := by
    filter_upwards [hShare, hGlued.eventually (Ioo_mem_nhds hr.1 hr.2),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hs hc ht
    apply Classical.epsilon_spec
    have ht' : 0 < t := ht
    exact exists_approximate_sample hRoot hc (mul_nonneg (pow_nonneg ht'.le _) hs.1)
      (mul_nonneg (pow_nonneg ht'.le _) (sub_nonneg.mpr hs.2)) (mul_pos (hScale ht') ht')
  let q := (range x).piecewise p fallback
  have hFallback : Tendsto (fun t => sampleExcess glued share t (fallback t) / scale t)
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · exact hAccept.mono fun t ht =>
        div_nonneg ht.2.1 (mul_nonneg (sq_nonneg t) (hP _).le)
    · filter_upwards [hAccept,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht hp
      change sampleExcess glued share t (fallback t) / scale t ≤ t
      exact ((div_lt_iff₀ (hScale hp)).2 (by simpa only [mul_comm] using ht.2.2)).le
  refine ⟨q, fun n => Set.piecewise_eq_of_mem _ _ _ (mem_range_self n), ?_, ?_⟩
  · apply tendsto_principal.mp
    exact glue_sequence_limit hxPos (tendsto_principal.mpr (hx.eventually hp))
      (tendsto_principal.mpr (hAccept.mono fun _ ht => ht.1))
  · have hAlong : Tendsto ((fun t => sampleExcess glued share t (p t) / scale t) ∘ x)
        atTop (𝓝 0) := by
      exact (hNear.comp hx).congr fun n => by simp [scale,sampleExcess,normalizedOffset,hEq n]
    refine (glue_sequence_limit hxPos hAlong hFallback).congr ?_
    intro t
    by_cases ht : t ∈ range x <;> simp [q,ht,scale]


open AllPathWeakGap
open SubcriticalJointWeakGap (limitSlope limitSlope_pos quarterRoot)
open private centered_minimum_lower power_five_right_zero
  positive_rpow_right_zero power_fifth_root_cancel eps_as_fifth_power from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap

private theorem finite_or_positive_offset_localization
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    {cap share : ℝ → ℝ} (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hs : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1)
    {p : ℝ → Sample} (hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections)
    {z : ℝ → ℝ} (hz : ∀ w, 0 < z w) (hzCont : Continuous z)
    (hplateau : ∀ w, (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹) ≤ w →
      z w = (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹))
    (hGap : ∀ w y, 0 < y →
      anchorScaleCoefficient rho 1 * (y - z w) ^ 2 ≤
        centeredProfile (anchorScaleCoefficient rho 1) (leadingGap rho 1)
          (radialScaleCoefficient rho 1) w y -
        centeredMinimum (anchorScaleCoefficient rho 1) (leadingGap rho 1)
          (radialScaleCoefficient rho 1) w)
    (hA : 0 < anchorScaleCoefficient rho 1)
    (hNear : Tendsto (fun t => sampleExcess cap share t (p t) / t ^ 2) (𝓝[>] 0) (𝓝 0))
    (hoffset : (∃ w : ℝ, Tendsto (normalizedOffset rho cap) (𝓝[>] 0) (𝓝 w)) ∨
      Tendsto (normalizedOffset rho cap) (𝓝[>] 0) atTop) :
    let W := normalizedOffset rho cap
    Tendsto (fun t => capGap (p t) / (t * z (W t))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => (1 - capMean (p t) - t * max (W t) (z (W t))) / (t * z (W t)))
        (𝓝[>] 0) (𝓝 0) := by
  intro W
  have hT : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hReform {z₀ : ℝ} (hz₀ : 0 < z₀)
      (hzLim : Tendsto (fun t => z (W t)) (𝓝[>] 0) (𝓝 z₀))
      (hyLim : Tendsto (fun t => capGap (p t) / t) (𝓝[>] 0) (𝓝 z₀))
      (hrLim : Tendsto (fun t => (1 - capMean (p t)) / t - max (W t) (z (W t))) (𝓝[>] 0) (𝓝 0)) :
      Tendsto (fun t => capGap (p t) / (t * z (W t))) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun t => (1 - capMean (p t) - t * max (W t) (z (W t))) / (t * z (W t)))
          (𝓝[>] 0) (𝓝 0) := by
    constructor
    · have h := hyLim.div hzLim hz₀.ne'
      rw [div_self hz₀.ne'] at h
      exact h.congr fun _ => div_div _ _ _
    · have h := hrLim.div hzLim hz₀.ne'
      rw [zero_div] at h
      refine h.congr' ?_
      filter_upwards [hT] with t ht
      change ((1 - capMean (p t)) / t - max (W t) (z (W t))) / z (W t) = _
      field_simp [ht.ne', (hz (W t)).ne']
  rcases hoffset with ⟨w,hw⟩ | hw
  · obtain ⟨a,ha,hMin,hy,hr⟩ :=
      FiniteOffsetLocalization.finite_offset_near_minimizers_localize hRoot hw hs hp hNear
    have h := hGap w a ha
    change _ ≤ _ - centeredMinimum _ _ _ _ at h
    rw [hMin] at h
    change _ ≤ centeredMinimum _ _ _ _ - centeredMinimum _ _ _ _ at h
    have hZero : (a - z w) ^ 2 = 0 :=
      le_antisymm ((nonpos_of_mul_nonpos_right (by simpa only [sub_self] using h) hA))
        (sq_nonneg _)
    have haEq : a = z w := by
      by_contra hne
      exact (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hZero
    subst a
    have hzLim := (hzCont.tendsto w).comp hw
    apply hReform (hz w) hzLim hy
    simpa only [sub_self, Function.comp_def] using hr.sub (hw.max hzLim)
  · let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹)
    have hSlack : ∀ a < k, ∀ᶠ t in 𝓝[>] 0, a < W t :=
      fun a _ => hw.eventually_gt_atTop a
    obtain ⟨hy,hr⟩ :=
      SaturatedSampleLocalization.saturated_near_minimizers_localize hRoot hc hSlack hs hp hNear
    have hzLim : Tendsto (fun t => z (W t)) (𝓝[>] 0) (𝓝 k) :=
      tendsto_const_nhds.congr' ((hw.eventually_ge_atTop k).mono fun t ht => (hplateau _ ht).symm)
    have hk : 0 < k := (hz k).trans_eq (hplateau k le_rfl)
    apply hReform hk hzLim hy
    refine hr.congr' ?_
    filter_upwards [hT, hw.eventually_ge_atTop k] with t ht htW
    rw [hplateau _ htW, max_eq_left htW]
    dsimp [W,normalizedOffset]
    field_simp [ht.ne']
    ring

private theorem negative_offset_localization
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) (hr : rho ∈ Ioo 0 1)
    {cap share : ℝ → ℝ} (hc : Tendsto cap (𝓝[>] 0) (𝓝 rho))
    (hs : ∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1)
    {p : ℝ → Sample} (hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections)
    {z : ℝ → ℝ} (hz : ∀ w, 0 < z w)
    (hw : Tendsto (normalizedOffset rho cap) (𝓝[>] 0) atBot)
    (hzScale : Tendsto (fun t => (-normalizedOffset rho cap t) ^ ((4 : ℝ)⁻¹) *
      z (normalizedOffset rho cap t))
      (𝓝[>] 0) (𝓝 ((3 * leadingGap rho 1 / (2 * radialScaleCoefficient rho 1)) ^ ((4 : ℝ)⁻¹))))
    (hNear : Tendsto (fun t => sampleExcess cap share t (p t) /
      (t ^ 2 * ((-normalizedOffset rho cap t) ^ ((4 : ℝ)⁻¹)) ^ 3)) (𝓝[>] 0) (𝓝 0)) :
    let W := normalizedOffset rho cap
    Tendsto (fun t => capGap (p t) / (t * z (W t))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => (1 - capMean (p t) - t * max (W t) (z (W t))) / (t * z (W t)))
        (𝓝[>] 0) (𝓝 0) := by
  intro W
  let δ (t : ℝ) := rho / cap t - 1
  let S (t : ℝ) := (-W t) ^ ((4 : ℝ)⁻¹)
  let j := (3 * leadingGap rho 1 / (2 * radialScaleCoefficient rho 1)) ^ ((4 : ℝ)⁻¹)
  have hSlope : limitSlope rho = 2 * radialScaleCoefficient rho 1 := by
    simp only [limitSlope,radialScaleCoefficient,mul_one,one_pow]
    field_simp [(sub_pos.mpr hr.2).ne']
    ring
  have hj : 0 < j := by
    dsimp [j]
    rw [← hSlope]
    exact Real.rpow_pos_of_pos (div_pos (mul_pos (by norm_num)
      (leadingGap_pos zero_lt_one (by simpa using hr.2))) (limitSlope_pos hr)) _
  have hTime : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hNeg := hw.eventually_lt_atBot 0
  have hS {t : ℝ} (ht : W t < 0) : 0 < S t := Real.rpow_pos_of_pos (neg_pos.mpr ht) _
  have hDelta {t : ℝ} (ht : 0 < t) : δ t = t * (-W t) := by
    dsimp [δ,W,normalizedOffset]
    field_simp [ht.ne']
    ring
  have hSub : ∀ᶠ t in 𝓝[>] 0, cap t < rho := by
    filter_upwards [hTime,hNeg,hc.eventually (Ioi_mem_nhds hr.1)] with t ht hw' hc'
    have hPos : 0 < cap t := hc'
    have hδ : 0 < δ t := hDelta ht ▸ mul_pos ht (neg_pos.mpr hw')
    exact (one_lt_div hPos).1 (sub_pos.mp hδ)
  have hRatio : Tendsto (fun t => t ^ 5 / (δ t) ^ 5) (𝓝[>] 0) (𝓝 0) := by
    have hInv := (tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp hw)).pow 5
    rw [zero_pow (by decide : (5 : ℕ) ≠ 0)] at hInv
    refine hInv.congr' ?_
    filter_upwards [hTime,hNeg] with t ht hw'
    change ((-W t)⁻¹) ^ 5 = t ^ 5 / (δ t) ^ 5
    rw [hDelta ht,mul_pow,inv_pow]
    field_simp [ht.ne',(neg_pos.mpr hw').ne']
  have hLength {t : ℝ} (ht : 0 < t) (hw' : W t < 0) :
      quarterRoot (t ^ 5 / δ t) = t / S t := by
    have hFour : (S t) ^ 4 = -W t := quarter_root_four (neg_pos.mpr hw').le
    have hPos : 0 < t / S t := div_pos ht (hS hw')
    have hPow : (t / S t) ^ 4 = t ^ 5 / δ t := by
      rw [div_pow, hFour, hDelta ht]
      field_simp [ht.ne',(neg_pos.mpr hw').ne']
    rw [← hPow]
    exact Real.pow_rpow_inv_natCast hPos.le (by decide : (4 : ℕ) ≠ 0)
  have hEnergy {t : ℝ} (ht : 0 < t) (hw' : W t < 0) :
      δ t * quarterRoot (t ^ 5 / δ t) = t ^ 2 * (S t) ^ 3 := by
    rw [hLength ht hw', hDelta ht, ← quarter_root_four (neg_pos.mpr hw').le]
    change t * (S t) ^ 4 * (t / S t) = _
    field_simp [(hS hw').ne']
  let root (e : ℝ) := e ^ ((5 : ℝ)⁻¹)
  have hRootT : Tendsto root (𝓝[>] 0) (𝓝[>] 0) := positive_rpow_right_zero (by norm_num)
  have hSmall : Tendsto (fun e => e / (δ (root e)) ^ 5) (𝓝[>] 0) (𝓝 0) := by
    refine (hRatio.comp hRootT).congr' ?_
    filter_upwards [hTime] with e he
    change (root e) ^ 5 / (δ (root e)) ^ 5 = _
    rw [eps_as_fifth_power he.le]
  have hNearE : Tendsto (fun e =>
      (sampleHessian (cap (root e)) (e * share (root e)) (e * (1 - share (root e))) (p (root e)) -
        sInf (sampleHessian (cap (root e)) (e * share (root e)) (e * (1 - share (root e))) ''
          cappedUnitDirections)) / (δ (root e) * quarterRoot (e / δ (root e))))
      (𝓝[>] 0) (𝓝 0) := by
    refine (hNear.comp hRootT).congr' ?_
    filter_upwards [hTime, hRootT.eventually hTime, hRootT.eventually hNeg] with e he ht hw'
    dsimp only [Function.comp_def]
    rw [← hEnergy ht hw']
    have hPow : (root e) ^ 5 = e := eps_as_fifth_power he.le
    rw [sampleExcess,hPow]
  obtain ⟨hy,hm⟩ := SubcriticalSampleLocalization.subcritical_near_minimizers_localize hRoot
    (cap := cap ∘ root) (hc.comp hRootT) (hRootT.eventually hSub)
    (share := share ∘ root) (hRootT.eventually hs) hSmall
    (p := p ∘ root) (hRootT.eventually hp) hNearE
  have hY : Tendsto (fun t => capGap (p t) / (t / S t)) (𝓝[>] 0) (𝓝 j) := by
    rw [hSlope] at hy
    refine (hy.comp power_five_right_zero).congr' ?_
    filter_upwards [hTime,hNeg] with t ht hw'
    change capGap (p (root (t ^ 5))) / quarterRoot (t ^ 5 / δ (root (t ^ 5))) = _
    rw [show root (t ^ 5) = t from power_fifth_root_cancel ht.le,hLength ht hw']
  have hM : Tendsto (fun t => (1 - capMean (p t)) / (t / S t)) (𝓝[>] 0) (𝓝 j) := by
    rw [hSlope] at hm
    refine (hm.comp power_five_right_zero).congr' ?_
    filter_upwards [hTime,hNeg] with t ht hw'
    change (1 - capMean (p (root (t ^ 5)))) / quarterRoot (t ^ 5 / δ (root (t ^ 5))) = _
    rw [show root (t ^ 5) = t from power_fifth_root_cancel ht.le,hLength ht hw']
  constructor
  · have h := hY.div hzScale hj.ne'
    rw [div_self hj.ne'] at h
    refine h.congr' ?_
    filter_upwards [hTime,hNeg] with t ht hw'
    change capGap (p t) / (t / S t) / (S t * z (W t)) = _
    field_simp [ht.ne',(hS hw').ne',(hz (W t)).ne']
  · have h := (hM.div hzScale hj.ne').sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [div_self hj.ne',sub_self] at h
    refine h.congr' ?_
    filter_upwards [hTime,hNeg] with t ht hw'
    change (1 - capMean (p t)) / (t / S t) / (S t * z (W t)) - 1 = _
    rw [max_eq_right (hw'.le.trans (hz (W t)).le)]
    field_simp [ht.ne',(hS hw').ne',(hz (W t)).ne']

/-- The current scalar optimum predicts both depths along any cap path to the radial threshold. -/
theorem all_path_near_minimizers_localize :
    let readHessian (input : ℝ × ℝ × ℝ × Sample) :=
      lineHessian (normalizeCost 1 input.1 input.2.1 input.2.2.1)
        input.2.2.2.1 input.2.2.2.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    let P (w : ℝ) := sInf (centeredProfile A b D w '' Ioi 0)
    ∃ z : ℝ → ℝ,
      (∀ w, 0 < z w ∧ centeredProfile A b D w (z w) = P w) ∧
      ∀ {cap share : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
      (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
      ∀ {p : ℝ → Sample}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
      let H (t : ℝ) (r : Sample) := readHessian (t ^ 5 * share t,t ^ 5 * (1 - share t),cap t,r)
      let Q (t : ℝ) := sInf (H t '' cappedUnitDirections)
      let W (t : ℝ) := (1 - rho / cap t) / t
      Tendsto (fun t => (H t (p t) - Q t) / (t ^ 2 * P (W t))) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun t => capGap (p t) / (t * z (W t))) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun t => (1 - capMean (p t) - t * max (W t) (z (W t))) / (t * z (W t)))
        (𝓝[>] 0) (𝓝 0) := by
  classical
  intro readHessian rho hRoot A b D P
  have hr : rho ∈ Ioo 0 1 := by
    obtain ⟨r, hBracket, _, hUnique, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
    rw [hUnique rho hRoot]
    exact ⟨(by norm_num : (0 : ℝ) < 82224 / 100000).trans hBracket.1,
      hBracket.2.trans (by norm_num)⟩
  have hA : 0 < A := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hD : 0 < D := by
    have hNum : 0 < 76 - 106 * rho + 72 * rho ^ 2 := by nlinarith only [sq_nonneg (rho - 53 / 72)]
    have hDen := sub_pos.mpr hr.2
    simpa [D,radialScaleCoefficient] using
      (div_pos (mul_pos hr.1 hNum) (mul_pos (by norm_num) (pow_pos hDen 2)))
  let k := (3 * b / (2 * A)) ^ ((5 : ℝ)⁻¹)
  obtain ⟨hk,hK⟩ : 0 < k ∧ 3 * b = 2 * A * k ^ 5 := fifth_root_balance hA hb
  have hP (w : ℝ) : 0 < P w :=
    (show 0 < (5 / 3 : ℝ) * A * k ^ 2 by positivity).trans_le
      (centered_minimum_lower hA hD.le hk hK)
  obtain ⟨z,hModel,hLip,_⟩ := centered_profile_optimizer hA hb hD
  have hz (w : ℝ) : 0 < z w := (hModel w).1.1
  have hMin (w : ℝ) : centeredProfile A b D w (z w) = P w := (hModel w).2.2.1
  have hPlateau (w : ℝ) : k ≤ w → z w = k := (hModel w).2.2.2.2.2.1
  have hGap (w y : ℝ) (hy : 0 < y) :
      A * (y - z w) ^ 2 ≤ centeredProfile A b D w y - P w := by
    rw [← hMin]
    exact (hModel w).2.2.2.1 y hy
  have hCont : Continuous z := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_le_add
    intro x y
    rcases le_total x y with hxy | hyx
    · have h := (hLip x y hxy).1
      linarith [dist_nonneg (x := x) (y := y)]
    · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyx)]
      have h := (hLip y x hyx).2
      have hDen : 0 < 5 * A + D := by positivity
      have hBound : D * (x - y) / (5 * A + D) ≤ x - y := by
        apply (div_le_iff₀ hDen).2
        have hTerm := mul_nonneg (show 0 ≤ 5 * A by positivity) (sub_nonneg.mpr hyx)
        nlinarith only [hTerm]
      linarith only [h,hBound]
  refine ⟨z,fun w => ⟨hz w,hMin w⟩,?_⟩
  intro cap share hc hShare p hp H Q W hNear
  change Tendsto (fun t => sampleExcess cap share t (p t) / (t ^ 2 * P (W t))) (𝓝[>] 0) (𝓝 0)
    at hNear
  have hBoth : Tendsto
      (fun t => (capGap (p t) / (t * z (W t)),
        (1 - capMean (p t) - t * max (W t) (z (W t))) / (t * z (W t))))
      (𝓝[>] 0) (𝓝 (1,0)) := by
    refine tendsto_of_subseq_tendsto fun x hx => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (positive_time_sequence hx)
    let x' (n : ℕ) := x (n + N)
    have hShift : Tendsto (fun n : ℕ => n + N) atTop atTop := by
      refine tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m,?_⟩
      intro n hn
      exact hn.trans (Nat.le_add_right n N)
    have hx' : Tendsto x' atTop (𝓝[>] (0 : ℝ)) := hx.comp hShift
    obtain ⟨w,φ,hφ,hW⟩ := CompactSpace.tendsto_subseq (fun n => (W (x' n) : EReal))
    refine ⟨fun n => φ n + N,?_⟩
    let u (n : ℕ) := x' (φ n)
    have hu : Tendsto u atTop (𝓝[>] (0 : ℝ)) := hx'.comp hφ.tendsto_atTop
    have huPos (n : ℕ) : 0 < u n := hN _ (Nat.le_add_left _ _)
    change Tendsto (fun n => (W (u n) : EReal)) atTop (𝓝 w) at hW
    have hFallback : ∃ fall : ℝ → ℝ, Tendsto fall (𝓝[>] 0) (𝓝 rho) ∧
        Tendsto (fun t => (normalizedOffset rho fall t : EReal)) (𝓝[>] 0) (𝓝 w) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hNegProd : Tendsto (fun t => t * negativeFallbackOffset t) (𝓝[>] 0) (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).neg.comp ht
        rw [Real.sqrt_zero,neg_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hp
        have ht' : 0 < t := hp
        have hS := (Real.sqrt_pos.2 ht').ne'
        change -Real.sqrt t = t * negativeFallbackOffset t
        rw [negativeFallbackOffset, mul_neg]
        field_simp [hS]
        nlinarith only [Real.sq_sqrt ht'.le]
      induction w using EReal.rec with
      | bot =>
        refine ⟨capForOffset rho negativeFallbackOffset, capForOffset_limit hNegProd,?_⟩
        exact EReal.tendsto_coe_nhds_bot_iff.mpr
          (negativeFallbackOffset_limit.congr' (offset_capForOffset_eventuallyEq hr.1.ne').symm)
      | coe w =>
        let v : ℝ → ℝ := fun _ => w
        have hv : Tendsto (fun t => t * v t) (𝓝[>] 0) (𝓝 0) := by
          simpa only [v,zero_mul] using ht.mul_const w
        exact ⟨capForOffset rho v, capForOffset_limit hv, EReal.tendsto_coe.mpr
          (tendsto_const_nhds.congr' (offset_capForOffset_eventuallyEq hr.1.ne').symm)⟩
      | top =>
        let v : ℝ → ℝ := fun t => -negativeFallbackOffset t
        have hv : Tendsto (fun t => t * v t) (𝓝[>] 0) (𝓝 0) := by
          simpa only [v,mul_neg,neg_zero] using hNegProd.neg
        exact ⟨capForOffset rho v, capForOffset_limit hv, EReal.tendsto_coe_nhds_top_iff.mpr
          ((tendsto_neg_atBot_atTop.comp negativeFallbackOffset_limit).congr'
            (offset_capForOffset_eventuallyEq hr.1.ne').symm)⟩
    obtain ⟨fall,hFall,hFallW⟩ := hFallback
    let glued := (range u).piecewise cap fall
    let V := normalizedOffset rho glued
    have hGlued : Tendsto glued (𝓝[>] 0) (𝓝 rho) :=
      glue_sequence_limit huPos (hc.comp hu) hFall
    have hCapEq (n : ℕ) : glued (u n) = cap (u n) :=
      Set.piecewise_eq_of_mem _ _ _ (mem_range_self n)
    have hV : Tendsto (fun t => (V t : EReal)) (𝓝[>] 0) (𝓝 w) := by
      have hAlong : Tendsto ((fun t => (W t : EReal)) ∘ u) atTop (𝓝 w) := hW
      have h := glue_sequence_limit huPos hAlong hFallW
      refine h.congr ?_
      intro t
      by_cases ht : t ∈ range u <;> simp [glued,V,W,normalizedOffset,ht]
    obtain ⟨q,hqEq,hq,hqNear⟩ :=
      extend_near_sample hRoot hr hP hShare hp hNear hu huPos hGlued hCapEq
    have hTimes : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hOffset : Tendsto (fun t => capGap (q t) / (t * z (V t))) (𝓝[>] 0) (𝓝 1) ∧
        Tendsto (fun t => (1 - capMean (q t) - t * max (V t) (z (V t))) / (t * z (V t)))
          (𝓝[>] 0) (𝓝 0) := by
      have hFiniteOrPos {m : ℝ} (hPm : Tendsto (fun t => P (V t)) (𝓝[>] 0) (𝓝 m))
          (hVlim : (∃ w : ℝ, Tendsto V (𝓝[>] 0) (𝓝 w)) ∨ Tendsto V (𝓝[>] 0) atTop) :=
        finite_or_positive_offset_localization hRoot hGlued hShare hq hz hCont hPlateau hGap hA
          (show Tendsto (fun t => sampleExcess glued share t (q t) / t ^ 2) (𝓝[>] 0) (𝓝 0) from by
            have h := hqNear.mul hPm
            rw [zero_mul] at h
            refine h.congr' ?_
            filter_upwards [hTimes] with t ht
            change _ / (t ^ 2 * P (V t)) * P (V t) = _
            field_simp [(hP (V t)).ne',ht.ne']) hVlim
      induction w using EReal.rec with
      | coe w =>
        have hw := EReal.tendsto_coe.mp hV
        exact hFiniteOrPos ((centered_minimum_continuous hA hb hD).continuousAt.tendsto.comp hw)
          (Or.inl ⟨w,hw⟩)
      | top =>
        have hw := EReal.tendsto_coe_nhds_top_iff.mp hV
        have hPm : Tendsto (fun t => P (V t)) (𝓝[>] 0) (𝓝 ((5 / 3) * A * k ^ 2)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hw.eventually_ge_atTop k] with t hvt
          exact (centered_minimum_interior hA hb hD.le hk hK hvt).symm
        exact hFiniteOrPos hPm (Or.inr hw)
      | bot =>
        have hw := EReal.tendsto_coe_nhds_bot_iff.mp hV
        let j := (3 * b / (2 * D)) ^ ((4 : ℝ)⁻¹)
        let S (t : ℝ) := (-V t) ^ ((4 : ℝ)⁻¹)
        have hjBal : 3 * b = 2 * D * j ^ 4 := (fourth_root_balance (mul_pos (by norm_num) hD) hb).2
        have hj : 0 < j := (fourth_root_balance (mul_pos (by norm_num) hD) hb).1
        have hDen : Tendsto (fun t => P (V t) / (S t) ^ 3) (𝓝[>] 0) (𝓝 ((8 / 3) * D * j)) := by
          refine tendsto_of_subseq_tendsto fun seq hSeq => ⟨id,?_⟩
          exact negative_scalar_limit hA hD hj hjBal (hw.comp hSeq)
        have hZ := negative_optimizer_scale hA hD hw (fun t => hz (V t))
          (fun t => (hModel (V t)).2.1)
        refine negative_offset_localization hRoot hr hGlued hShare hq hz hw hZ ?_
        have h := hqNear.mul hDen
        rw [zero_mul] at h
        refine h.congr' ?_
        filter_upwards [hTimes, hw.eventually_lt_atBot 0] with t ht hvt
        have hS : 0 < S t := Real.rpow_pos_of_pos (neg_pos.mpr hvt) _
        change _ / (t ^ 2 * P (V t)) * (P (V t) / (S t) ^ 3) = _
        have hS' : 0 < (-normalizedOffset rho glued t) ^ ((4 : ℝ)⁻¹) := hS
        dsimp only [S,V]
        have hP' : 0 < P (normalizedOffset rho glued t) := hP _
        field_simp [hP'.ne',ht.ne',hS'.ne']
    refine (hOffset.1.prodMk_nhds hOffset.2).comp hu |>.congr fun n => ?_
    have hOffEq : V (u n) = W (u n) := by simp [V,W,normalizedOffset,hCapEq n]
    simp only [Function.comp_def,hqEq,hOffEq]
    rfl
  exact ⟨continuous_fst.continuousAt.tendsto.comp hBoth,
    continuous_snd.continuousAt.tendsto.comp hBoth⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathSampleLocalization
