/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeakOuterCurvatureLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas]
   utility: none
   digest: A weak outer weight produces fourth-root shifts in the limiting curvature and minimizing gap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit

private def mixedHessian (α γ c : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  lineHessian (normalizeCost α 0 γ c) p.1 p.2

private theorem mixedHessian_floors {α γ c : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hc : c ∈ Icc (0 : ℝ) (1/2)) {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ cappedUnitDirections) :
    3*α/(4*p.1.1 ^ 2*p.1.2) + 3*γ/(8*p.1.2 ^ 2*(p.1.2-p.1.1)) ≤
      mixedHessian α γ c p := by
  have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hDomain := mem_rationalDomain hc' hp.1
  have hAnchor := anchorCost_hessian_floor_extended hα hc
    ⟨hp.1.1, hp.1.2.1.le, hp.1.2.2⟩ p.2
  have hOuter := normalizedOuter_hessian_floor_extended hγ hc'
    ⟨hp.1.1.le, hp.1.2.1, hp.1.2.2⟩ p.2
  rw [hp.2, mul_one] at hAnchor hOuter
  rw [← normalizeCost_pureOuter] at hOuter
  have hSplit : normalizeCost α 0 γ c = fun z =>
      normalizeCost α 0 0 c z + normalizeCost 0 0 γ c z := by
    funext z
    simp [normalizeCost]
  unfold mixedHessian
  rw [hSplit, lineHessian_add (normalizeCost_slice_smoothAt hDomain)
    (normalizeCost_slice_smoothAt hDomain)]
  exact add_le_add hAnchor hOuter

private theorem mixedHessian_joint {α γ : ℝ} : ContinuousOn
    (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => mixedHessian α γ p.1 p.2)
    (Icc (0 : ℝ) (1/2) ×ˢ cappedUnitDirections) := by
  intro p hp
  have hc : p.1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.1, hp.1.2.trans (by norm_num)⟩
  exact (normalizedHessian_continuousAt (α := α) (β := 0) (γ := γ) (d := p.2.2)
    (mem_rationalDomain hc hp.2.1)).continuousWithinAt

private theorem mixedHessian_localization {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    ∃ δ > 0, (separatedDirections δ).Nonempty ∧ ∀ c ∈ Icc (0 : ℝ) (1/2),
      IsLeast (mixedHessian α γ c '' cappedUnitDirections)
        (sInf (mixedHessian α γ c '' separatedDirections δ)) := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((1/3, 2/3), (1,0))
  have hp₀ : p₀ ∈ cappedUnitDirections := by
    refine ⟨?_, ?_⟩
    · change 0 < (1:ℝ)/3 ∧ 1/3 < 2/3 ∧ 2/3 ≤ 1
      norm_num
    · norm_num [p₀, euclideanSquare]
  have hTrial : ContinuousOn (fun c => mixedHessian α γ c p₀) (Icc 0 (1/2)) := by
    intro c hc
    have hMap : ContinuousAt (fun r : ℝ => (r,p₀)) c := by fun_prop
    have hc' : c ∈ Icc (0:ℝ) 1 := ⟨hc.1,hc.2.trans (by norm_num)⟩
    exact ((normalizedHessian_continuousAt (α := α) (β := 0) (γ := γ) (d := p₀.2)
      (mem_rationalDomain hc' hp₀.1)).comp (x := c) hMap).continuousWithinAt
  obtain ⟨c₀, hc₀, hUpper⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1/2 by norm_num)) hTrial
  let A := max 1 (mixedHessian α γ c₀ p₀)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  let δ := min (1/3) (min (3*α/(4*A)) (3*γ/(8*A)))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hpδ : p₀ ∈ separatedDirections δ := by
    have hcut : δ ≤ 1/3 := min_le_left ..
    change δ ≤ (1:ℝ)/3 ∧ δ ≤ 2/3-1/3 ∧ 2/3 ≤ 1 ∧ (1:ℝ)^2+0^2 = 1
    exact ⟨hcut, by linarith, by norm_num, by norm_num⟩
  refine ⟨δ,hδ,⟨p₀,hpδ⟩,?_⟩
  intro c hc
  have hCont : ContinuousOn (mixedHessian α γ c) (separatedDirections δ) := by
    intro p hp
    have hMap : ContinuousAt (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (c,q)) p := by fun_prop
    have hT : MapsTo (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (c,q)) (separatedDirections δ)
        (Icc (0:ℝ) (1/2) ×ˢ cappedUnitDirections) :=
      fun _ hq => ⟨hc,separatedDirections_subset hδ hq⟩
    have hJ := mixedHessian_joint (α := α) (γ := γ) (c,p) (hT hp)
    exact hJ.comp hMap.continuousWithinAt hT
  obtain ⟨p, hp, hVal, hMin⟩ := (separatedDirections_isCompact hδ).exists_sInf_image_eq_and_le
    ⟨p₀,hpδ⟩ hCont
  rw [hVal]
  refine ⟨⟨p,separatedDirections_subset hδ hp,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  by_cases hqδ : q ∈ separatedDirections δ
  · exact hMin q hqδ
  have hP : mixedHessian α γ c p ≤ A :=
    (hMin p₀ hpδ).trans ((hUpper hc).trans (le_max_right ..))
  refine hP.trans ?_
  have hu := hq.1.1
  have huv := hq.1.2.1
  have hv := hu.trans huv
  have hv₁ := hq.1.2.2
  have hu₁ := huv.le.trans hv₁
  have hg := sub_pos.mpr huv
  have hFloor := mixedHessian_floors hα hγ hc hq
  by_cases huδ : δ ≤ q.1.1
  · have hgδ : q.1.2-q.1.1 < δ :=
      lt_of_not_ge fun h => hqδ ⟨huδ,h,hv₁,hq.2⟩
    have hProduct : q.1.2^2*(q.1.2-q.1.1) ≤ δ :=
      (mul_le_of_le_one_left hg.le (pow_le_one₀ hv.le hv₁)).trans hgδ.le
    have hCut := hProduct.trans ((min_le_right ..).trans (min_le_right ..) :
      δ ≤ 3*γ/(8*A))
    have hA' : A ≤ 3*γ/(8*q.1.2^2*(q.1.2-q.1.1)) := by
      rw [le_div_iff₀ (by positivity : 0 < 8*A)] at hCut
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hCut]
    exact (hA'.trans (le_add_of_nonneg_left (by positivity))).trans hFloor
  · have hSquare : q.1.1^2 ≤ q.1.1 := by
      nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hu₁)]
    have hProduct : q.1.1^2*q.1.2 ≤ δ :=
      ((mul_le_of_le_one_right (sq_nonneg q.1.1) hv₁).trans hSquare).trans
        (le_of_not_ge huδ)
    have hCut := hProduct.trans ((min_le_right ..).trans (min_le_left ..) :
      δ ≤ 3*α/(4*A))
    have hA' : A ≤ 3*α/(4*q.1.1^2*q.1.2) := by
      rw [le_div_iff₀ (by positivity : 0 < 4*A)] at hCut
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hCut]
    exact (hA'.trans (le_add_of_nonneg_right (by positivity))).trans hFloor

private def mixedCoefficient (α γ c : ℝ) : ℝ := sInf (mixedHessian α γ c '' cappedUnitDirections)

private theorem mixedCoefficient_isLeast {α γ c : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hc : c ∈ Icc (0 : ℝ) (1/2)) :
    IsLeast (mixedHessian α γ c '' cappedUnitDirections) (mixedCoefficient α γ c) := by
  obtain ⟨_, _, _, hLoc⟩ := mixedHessian_localization hα hγ
  rw [mixedCoefficient, (hLoc c hc).csInf_eq]
  exact hLoc c hc

private theorem eventually_cap_half : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Ioc 0 (1/2) := by
  have hUpper : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ 1/2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),hUpper] with c hc hc₁
  exact ⟨hc,hc₁⟩

private theorem mixedCoefficient_tendsto {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (mixedCoefficient α γ) (𝓝[>] 0) (𝓝 (mixedCoefficient α γ 0)) := by
  obtain ⟨δ,hδ,hNonempty,hLoc⟩ := mixedHessian_localization hα hγ
  have hCont := (mixedHessian_joint (α := α) (γ := γ)).mono
    (prod_mono_right (separatedDirections_subset hδ))
  have hNear := eventually_cap_half.mono fun c hc => (show c ∈ Icc 0 (1/2) from ⟨hc.1.le,hc.2⟩)
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[Icc 0 (1/2)] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (tendsto_id.mono_left nhdsWithin_le_nhds) hNear
  rw [mixedCoefficient, (hLoc 0 (by norm_num)).csInf_eq]
  exact ((compactInf_continuousWithin_zero (separatedDirections_isCompact hδ)
    hNonempty (by norm_num) hCont).comp hId).congr'
      (hNear.mono fun c hc => (hLoc c hc).csInf_eq.symm)

private theorem mixedPhysicalModulus_mul {α γ c : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hc : c ∈ Ioc (0 : ℝ) (1/2)) :
    c ^ 5 * optimalPhysicalModulus α 0 γ c = mixedCoefficient α γ c := by
  let m := mixedCoefficient α γ c
  have hc' : c ∈ Ioc (0:ℝ) 1 := ⟨hc.1, hc.2.trans (by norm_num)⟩
  have hcClosed : c ∈ Icc (0:ℝ) 1 := ⟨hc'.1.le,hc'.2⟩
  have hMin := mixedCoefficient_isLeast hα hγ ⟨hc.1.le,hc.2⟩
  have hLower (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections) :
      m ≤ lineHessian (normalizeCost α 0 γ c) p.1 p.2 := hMin.2 ⟨p,hp,rfl⟩
  have hConv := normalized_convex_of_hessian_lower hcClosed hLower
  have hNorm : c^5*(m/c^5) = m := by field_simp [hc.1.ne']
  have hMax : IsGreatest {k | ConvexOn ℝ (depthTriangle c)
      (fun z => transformedCost α 0 γ z - k/2*euclideanSquare z)} (m/c^5) := by
    constructor
    · apply (normalize_modulus_iff hc').mpr
      rwa [hNorm]
    · intro k hk
      have hBound := hessian_lower_of_normalized_convex hcClosed ((normalize_modulus_iff hc').mp hk)
      obtain ⟨p,hp,hpEq⟩ := hMin.1
      have hp' := hBound p hp
      change lineHessian (normalizeCost α 0 γ c) p.1 p.2 = m at hpEq
      rw [hpEq] at hp'
      exact (le_div_iff₀ (pow_pos hc.1 5)).mpr (by simpa only [mul_comm] using hp')
  rw [optimalPhysicalModulus, hMax.csSup_eq]
  exact hNorm

private theorem mixedPhysicalModulus_tendsto {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun c => c ^ 5 * optimalPhysicalModulus α 0 γ c) (𝓝[>] 0)
      (𝓝 (mixedCoefficient α γ 0)) :=
  (mixedCoefficient_tendsto hα hγ).congr'
    (eventually_cap_half.mono fun _ hc => (mixedPhysicalModulus_mul hα hγ hc).symm)

private theorem mixedLimit_belowEdge {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ cappedUnitDirections) (hv₁ : p.1.2 < 1) :
    mixedCoefficient α γ 0 < mixedHessian α γ 0 p := by
  let v := p.1.2
  have hv : 0 < v := hp.1.1.trans hp.1.2.1
  let q := (v⁻¹ • p.1, p.2)
  have hq : q ∈ cappedUnitDirections := by
    change (0 < v⁻¹*p.1.1 ∧ v⁻¹*p.1.1 < v⁻¹*v ∧ v⁻¹*v ≤ 1) ∧ euclideanSquare p.2 = 1
    exact ⟨⟨mul_pos (inv_pos.mpr hv) hp.1.1,
      mul_lt_mul_of_pos_left hp.1.2.1 (inv_pos.mpr hv), (inv_mul_cancel₀ hv.ne').le⟩,hp.2⟩
  have hZero : (0 : ℝ) ∈ Icc 0 (1/2) := by norm_num
  have hpq : v • q.1 = p.1 := by simp [q,smul_smul,hv.ne']
  have hEq := normalizeCost_zero_hessian_scale α 0 γ hv hq.1 q.2
  rw [hpq] at hEq
  have hQPos : 0 < mixedHessian α γ 0 q := by
    have hu := hq.1.1
    have hv := hu.trans hq.1.2.1
    have hg := sub_pos.mpr hq.1.2.1
    exact (by positivity : 0 < 3*α/(4*q.1.1^2*q.1.2) + 3*γ/(8*q.1.2^2*(q.1.2-q.1.1))).trans_le
      (mixedHessian_floors hα hγ hZero hq)
  have hCoeff : 1 < (v ^ 5)⁻¹ :=
    (one_lt_inv₀ (pow_pos hv 5)).mpr (pow_lt_one₀ hv.le hv₁ (by norm_num))
  refine ((mixedCoefficient_isLeast hα hγ hZero).2 ⟨q,hq,rfl⟩).trans_lt ?_
  change mixedHessian α γ 0 p = (v^5)⁻¹ * mixedHessian α γ 0 q at hEq
  rw [hEq]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hCoeff hQPos

private theorem mixedLimit_formula {α γ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    mixedHessian α γ 0 (z,d) =
      (z.2^5)⁻¹ * (α * anchorRayleigh d (z.2/z.1) +
        γ * outerQuadratic ((z.2-z.1)/z.2) d) := by
  have hDomain := mem_rationalDomain (show (0:ℝ) ∈ Icc 0 1 by norm_num) hz
  have hSplit : normalizeCost α 0 γ 0 = fun w =>
      normalizeCost α 0 0 0 w + γ * normalizeCost 0 0 1 0 w := by
    funext w
    simp [normalizeCost]
  have hOuterScale : lineHessian (fun w => γ * normalizeCost 0 0 1 0 w) z d =
      γ * lineHessian (normalizeCost 0 0 1 0) z d :=
    iteratedDeriv_const_mul_field γ _
  unfold mixedHessian
  rw [hSplit, lineHessian_add (normalizeCost_slice_smoothAt hDomain)
    (contDiffAt_const.mul (normalizeCost_slice_smoothAt (α := 0) (β := 0) (γ := 1) hDomain)),
    hOuterScale, ← limitingHessian_eq hz, ← limitingHessian_eq hz, limitingAnchor_scale]
  obtain ⟨u,v⟩ := z
  rw [anchorHessian_formula hz.1 (hz.1.trans hz.2.1),
    outerHessian_at_gap (hz.1.trans hz.2.1) hz.2.1]
  ring

private theorem mixedCoefficient_edge {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    IsLeast ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections)
      (mixedCoefficient α γ 0) ∧
    ∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
      mixedCoefficient α γ 0 < lineHessian (limitingCost α 0 γ) p.1 p.2 := by
  have hMin := mixedCoefficient_isLeast (c := 0) hα hγ (by norm_num)
  have hBelow (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections) (hv : p.1.2 < 1) :
      mixedCoefficient α γ 0 < lineHessian (limitingCost α 0 γ) p.1 p.2 := by
    rw [limitingHessian_eq hp.1]
    exact mixedLimit_belowEdge hα hγ hp hv
  obtain ⟨p,hp,hVal⟩ := hMin.1
  have hCap : p ∈ capEdgeUnitDirections := ⟨hp,
    hp.1.2.2.eq_of_not_lt fun hv => (mixedLimit_belowEdge hα hγ hp hv).ne' hVal⟩
  refine ⟨⟨⟨p,hCap,?_⟩,?_⟩,hBelow⟩
  · change lineHessian (limitingCost α 0 γ) p.1 p.2 = mixedCoefficient α γ 0
    rw [limitingHessian_eq hp.1]
    exact hVal
  · rintro _ ⟨q,hq,rfl⟩
    change mixedCoefficient α γ 0 ≤ lineHessian (limitingCost α 0 γ) q.1 q.2
    rw [limitingHessian_eq hq.1.1]
    exact hMin.2 ⟨q,hq.1,rfl⟩

private theorem mixedLimit_edge {α s g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1) (d : ℝ × ℝ) :
    mixedHessian α (α*s^4) 0 ((1-g,1),d) =
      α * (anchorRayleigh d (1-g)⁻¹ + s^4 * outerQuadratic g d) := by
  have hz : (1-g,1) ∈ depthTriangle (1:ℝ) :=
    ⟨sub_pos.mpr hg.2, sub_lt_self _ hg.1, le_rfl⟩
  rw [mixedLimit_formula hz]
  dsimp only
  simp only [one_pow, inv_one, one_mul, one_div, div_one, sub_sub_cancel]
  ring

private theorem outer_rayleigh_gap_floor {g x y : ℝ} (hg : 0 < g) :
    (4 / 3) * (y - x)^2 / g^3 ≤
      2 * (y - x)^2 / g^3 + 4 * y * (y - x) / g^2 + 6 * y^2 / g := by
  have hg3 : 0 < g^3 := pow_pos hg 3
  have hSq : (4 / 3) * (y - x)^2 ≤
      2 * (y - x)^2 + 4 * y * (y - x) * g + 6 * y^2 * g^2 := by
    nlinarith only [sq_nonneg (g * y + (y - x) / 3)]
  calc
    _ ≤ (2 * (y - x)^2 + 4 * y * (y - x) * g + 6 * y^2 * g^2) / g^3 :=
      div_le_div_of_nonneg_right hSq hg3.le
    _ = _ := by field_simp [hg.ne']

private theorem anchor_rayleigh_derivative_floor {r x y : ℝ} (hr : 1 ≤ r)
    (hunit : x^2 + y^2 = 1) :
    10 / 3 ≤ (24 * r^3 + 6 * r^2) * x^2 +
      (12 * r^2 + 8 * r) * x * y + (4 * r + 6) * y^2 := by
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hPow : (1 : ℝ) ≤ r^3 := one_le_pow₀ hr
  have hCompare : x^2 ≤ r^3 * x^2 := by
    simpa using mul_le_mul_of_nonneg_right hPow (sq_nonneg x)
  calc
    _ ≤ 15 * (r^3 * x^2) + (10 / 3) * y^2 := by nlinarith only [hunit, hCompare, sq_nonneg x]
    _ ≤ r * (2*y + 3*r*x)^2 + 15 * (r^3 * x^2) +
        (2/3) * (3*r*x + 2*y)^2 + (10/3) * y^2 := by
      linarith only [mul_nonneg hr₀ (sq_nonneg (2*y + 3*r*x)),
        mul_nonneg (show (0 : ℝ) ≤ 2/3 by norm_num) (sq_nonneg (3*r*x + 2*y))]
    _ = _ := by ring

private theorem rayleigh_between_trial_and_square_bound {a b d p q : ℝ}
    (hgap : a < d) (hunit : p^2 + q^2 = 1) :
    a - b^2 / (d-a) ≤ a*p^2 + 2*b*p*q + d*q^2 := by
  have hgapPos : 0 < d-a := sub_pos.mpr hgap
  have hkey : 0 ≤ (d-a)*q^2 + 2*b*p*q + b^2*p^2/(d-a) := by
    have hSq : 0 ≤ ((d-a)*q + b*p)^2 / (d-a) := by positivity
    convert hSq using 1
    field_simp [hgapPos.ne']
    ring
  have hcomp : b^2*p^2/(d-a) ≤ b^2/(d-a) := by
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg b) (by nlinarith only [hunit, sq_nonneg q]))
      hgapPos.le
  have hBase : a * (p^2 + q^2) = a := by rw [hunit,mul_one]
  linarith only [hkey, hcomp, hBase]

private theorem localized_relative_gap
    {s gap excess upper curvature : ℝ} (hs : 0 < s) (hgap : 0 < gap)
    (hexcess : 0 ≤ excess) (hunit : excess ≤ 2)
    (hUpper : 0 < upper) (hsmall : upper * s ≤ 4)
    (hlower : 4 + (10/3)*gap + 4*excess + (4/3)*(2-excess)*s^4/gap^3 ≤ curvature)
    (htrial : curvature ≤ 4 + upper*s) :
    gap/s ≤ 3*upper/10 ∧ 4/(3*upper) ≤ (gap/s)^3 ∧ excess ≤ upper*s/4 := by
  have hOuterNonneg : 0 ≤ (4/3)*(2-excess)*s^4/gap^3 := by positivity
  have hAnchorPos : 0 < (10/3 : ℝ)*gap := by positivity
  have hExcess : excess ≤ upper*s/4 := by
    linarith only [hlower, htrial, hOuterNonneg, hAnchorPos]
  have hExcessOne : excess ≤ 1 := by linarith only [hExcess,hsmall]
  have hOuter : (4/3 : ℝ)*s^4/gap^3 ≤ (4/3)*(2-excess)*s^4/gap^3 := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    linarith only [hExcessOne]
  refine ⟨(div_le_iff₀ hs).mpr ?_, ?_, hExcess⟩
  · linarith only [hlower,htrial,hexcess,hOuterNonneg]
  · have h := le_trans hOuter (show (4/3)*(2-excess)*s^4/gap^3 ≤ upper*s by
      linarith only [hlower,htrial,hAnchorPos,hexcess])
    have hCross := (div_le_iff₀ (pow_pos hgap 3)).mp h
    have hRatio : (4/3 : ℝ) * s^3 ≤ upper*gap^3 := by
      apply (mul_le_mul_iff_right₀ hs).mp
      nlinarith only [hCross]
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hs 3)).mpr
    apply (mul_le_mul_iff_right₀ (show 0 < 3*upper by positivity)).mp
    field_simp
    nlinarith only [hRatio]

private theorem antiDiagonal_polynomial_factor (x : ℝ) :
    3*x^4 - x^3 - x^2 + 3*x - 4 =
      (x-1) * (3*x^3 + 2*x^2 + x + 4) := by ring

private theorem rotated_offDiagonal_scaled {r s : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) (hden : 1 - r*s ≠ 0) :
    let x := (1-r*s)⁻¹
    (3*x^4 + x^3 - x^2 - 3*x) - s^4 * (2/(r*s)^2 + 3/(r*s)) =
      s * (r*x*(3*x^3 + 4*x^2 + 3*x) - s*(2/r^2 + 3*s/r)) := by
  intro x
  have hx : x - 1 = r*s*x := by
    dsimp [x]
    field_simp [hden]
    ring
  rw [show 3*x^4 + x^3 - x^2 - 3*x =
      (x-1)*(3*x^3+4*x^2+3*x) by ring, hx]
  field_simp [hr, hs]

private theorem scaled_rayleigh_lower {a b d m p q s : ℝ} (hs : 0 < s)
    (hgap : 4 ≤ d - a) (hunit : p^2 + q^2 = 1)
    (hm : a*p^2 + 2*(s*b)*p*q + d*q^2 = m) :
    (a - 4) / s - s * b^2 / 4 ≤ (m - 4) / s := by
  have h := rayleigh_between_trial_and_square_bound
    (b := s*b) (lt_of_sub_pos (zero_lt_four.trans_le hgap)) hunit
  rw [hm] at h
  have hCorrection : (s*b)^2 / (d-a) ≤ (s*b)^2 / 4 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hgap
  apply (le_div_iff₀ hs).mpr
  have heq : ((a-4)/s-s*b^2/4)*s = a-4-(s*b)^2/4 := by
    field_simp [hs.ne']
  rw [heq]
  linarith only [h, hCorrection]

private theorem anchor_scaled_trial_coefficient {x : ℝ} (hx : x ∈ Icc 1 2) :
    0 ≤ x*(3*x^3+2*x^2+x+4)-10 ∧
    x*(3*x^3+2*x^2+x+4)-10 ≤ 66*(x-1) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx.1
  rw [show x*(3*x^3+2*x^2+x+4)-10 =
    (x-1)*(3*x^3+5*x^2+6*x+10) by ring]
  have h₃ : x^3 ≤ 2^3 := pow_le_pow_left₀ hx0 hx.2 3
  have h₂ : x^2 ≤ 2^2 := pow_le_pow_left₀ hx0 hx.2 2
  refine ⟨mul_nonneg (sub_nonneg.mpr hx.1) (by positivity), ?_⟩
  rw [mul_comm 66]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hx.1)
  linarith only [h₃, h₂, hx.2]

private theorem anchor_offDiagonal_coefficient_bound {x : ℝ} (hx : x ∈ Icc 1 2) :
    0 ≤ x*(3*x^3+4*x^2+3*x) ∧ x*(3*x^3+4*x^2+3*x) ≤ 92 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx.1
  have h₃ : x^3 ≤ 2^3 := pow_le_pow_left₀ hx0 hx.2 3
  have h₂ : x^2 ≤ 2^2 := pow_le_pow_left₀ hx0 hx.2 2
  have hcoef : 3*x^3+4*x^2+3*x ≤ 46 := by linarith only [h₃, h₂, hx.2]
  exact ⟨by positivity, (mul_le_mul hx.2 hcoef (by positivity) (by norm_num)).trans_eq (by norm_num)⟩

private def scaledAnchorTrial (r s : ℝ) : ℝ :=
  let x := (1 - r*s)⁻¹
  r*x*(3*x^3 + 2*x^2 + x + 4) + (4/r^3 + 4*s/r^2 + 3*s^2/r)

private def scaledMixedOffDiagonal (r s : ℝ) : ℝ :=
  let x := (1-r*s)⁻¹
  r*x*(3*x^3+4*x^2+3*x) - s*(2/r^2+3*s/r)

private theorem rescaledHessian_compact_profile_bounds
    {lo hi r s : ℝ} (hlo : 0 < lo) (hr : r ∈ Icc lo hi)
    (hs : 0 < s) (hs₁ : s ≤ 1) (hSmall : r*s ≤ 1/2) :
    let profile := 10*r + 4/r^3
    (profile ≤ scaledAnchorTrial r s ∧
      scaledAnchorTrial r s ≤ profile + (132*hi^2 + 4/lo^2 + 3/lo)*s) ∧
    |scaledMixedOffDiagonal r s| ≤ 92*hi + 2/lo^2 + 3/lo := by
  intro profile
  have hr₀ : 0 < r := hlo.trans_le hr.1
  have hHi : 0 < hi := hr₀.trans_le hr.2
  have hDen : 0 < 1 - r*s := by linarith
  let x := (1-r*s)⁻¹
  have hx : x ∈ Icc 1 2 := by
    constructor
    · exact (one_le_inv₀ hDen).mpr (by linarith [mul_nonneg hr₀.le hs.le])
    · have hInv : 1 / (1 - r*s) ≤ 2 := (div_le_iff₀ hDen).mpr (by linarith)
      simpa only [x, one_div] using hInv
  have hxDiff : x-1 = r*s*x := by
    dsimp [x]
    field_simp [hDen.ne']
    ring
  have hxFloor := anchor_scaled_trial_coefficient hx
  have hxOff := anchor_offDiagonal_coefficient_bound hx
  have hA : r * (x*(3*x^3 + 2*x^2 + x + 4)-10) ≤ 132*hi^2*s := by
    calc
      _ ≤ r * (66*(x-1)) := mul_le_mul_of_nonneg_left hxFloor.2 hr₀.le
      _ = 66 * r^2 * x * s := by rw [hxDiff]; ring
      _ ≤ 132*hi^2*s := by
        have hp := pow_le_pow_left₀ hr₀.le hr.2 2
        have hprod := mul_le_mul hp hx.2 (zero_le_one.trans hx.1) (sq_nonneg hi)
        nlinarith only [mul_le_mul_of_nonneg_right hprod hs.le]
  have hlo2 : lo^2 ≤ r^2 := pow_le_pow_left₀ hlo.le hr.1 2
  have hR₂ : 4/r^2 ≤ 4/lo^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlo2
  have hR₁ : 3/r ≤ 3/lo := div_le_div_of_nonneg_left (by norm_num) hlo hr.1
  have hS₂ : s^2 ≤ s := by nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  have h₂ : 4*s/r^2 ≤ (4/lo^2)*s := by
    rw [mul_comm 4 s, mul_div_assoc, mul_comm s]
    exact mul_le_mul_of_nonneg_right hR₂ hs.le
  have h₁ : 3*s^2/r ≤ (3/lo)*s := by
    rw [mul_comm 3 (s^2), mul_div_assoc, mul_comm (s^2)]
    exact mul_le_mul hR₁ hS₂ (sq_nonneg _) (by positivity)
  constructor
  · constructor
    · dsimp [scaledAnchorTrial, profile]
      change 10*r + 4/r^3 ≤ r*x*(3*x^3+2*x^2+x+4)+(4/r^3+4*s/r^2+3*s^2/r)
      nlinarith only [mul_nonneg hr₀.le hxFloor.1, show 0 ≤ 4*s/r^2 by positivity,
        show 0 ≤ 3*s^2/r by positivity]
    · dsimp [scaledAnchorTrial, profile]
      change r*x*(3*x^3+2*x^2+x+4)+(4/r^3+4*s/r^2+3*s^2/r) ≤
        10*r+4/r^3+(132*hi^2+4/lo^2+3/lo)*s
      nlinarith only [hA, h₂, h₁]
  · have hHead : r*x*(3*x^3+4*x^2+3*x) ≤ 92*hi := by
      rw [mul_assoc, mul_comm 92]
      exact mul_le_mul hr.2 hxOff.2 hxOff.1 hHi.le
    have hTail : s*(2/r^2+3*s/r) ≤ 2/lo^2+3/lo := by
      have hfirst : 2/r^2 ≤ 2/lo^2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hlo2
      have hsecond : 3*s/r ≤ 3/lo := by
        calc
          _ ≤ 3 / r := div_le_div_of_nonneg_right (by linarith) hr₀.le
          _ ≤ _ := hR₁
      exact (mul_le_of_le_one_left (by positivity) hs₁).trans (add_le_add hfirst hsecond)
    have hHead₀ : 0 ≤ r*x*(3*x^3+4*x^2+3*x) := by
      rw [mul_assoc]
      exact mul_nonneg hr₀.le hxOff.1
    have hTail₀ : 0 ≤ s*(2/r^2+3*s/r) := by positivity
    change |r*x*(3*x^3+4*x^2+3*x)-s*(2/r^2+3*s/r)| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hHead, hTail, hHead₀, hTail₀, show 0 ≤ 92*hi by positivity,
      show 0 ≤ 2/lo^2+3/lo by positivity]

private def mixedRotatedForm (r s p q : ℝ) : ℝ :=
  let x := (1-r*s)⁻¹
  let a := 4 + s * scaledAnchorTrial r s
  let b := s * scaledMixedOffDiagonal r s
  let d := a + (4*x^3 + 4*x^2 - s*(4/r^3 + 4*s/r^2))
  a*p^2 + 2*b*p*q + d*q^2

private theorem mixedRotatedForm_uniform_bounds {lo hi r s p q : ℝ}
    (hlo : 0 < lo) (hr : r ∈ Icc lo hi) (hs : 0 < s) (hs₁ : s ≤ 1)
    (hSmall : r*s ≤ 1/2) (hSeparation : s*(4/r^3 + 4*s/r^2) ≤ 4)
    (hunit : p^2 + q^2 = 1) :
    let profile := 10*r + 4/r^3
    let C := 92*hi + 2/lo^2 + 3/lo
    profile - s*C^2/4 ≤ (mixedRotatedForm r s p q - 4)/s ∧
      (mixedRotatedForm r s 1 0 - 4)/s ≤ profile + (132*hi^2 + 4/lo^2 + 3/lo)*s := by
  intro profile C
  let x := (1-r*s)⁻¹
  let a := 4 + s * scaledAnchorTrial r s
  let d := a + (4*x^3 + 4*x^2 - s*(4/r^3 + 4*s/r^2))
  have hBounds := rescaledHessian_compact_profile_bounds hlo hr hs hs₁ hSmall
  have hDen : 0 < 1 - r*s := by linarith
  have hr₀ := hlo.trans_le hr.1
  have hx : 1 ≤ x := (one_le_inv₀ hDen).mpr (by linarith [mul_pos hr₀ hs])
  have hGap : 4 ≤ d-a := by
    have h₂ : 1 ≤ x^2 := one_le_pow₀ hx
    have h₃ : 1 ≤ x^3 := one_le_pow₀ hx
    dsimp [d]
    linarith only [hSeparation,h₂,h₃]
  have hA : (a-4)/s = scaledAnchorTrial r s := by
    dsimp [a]
    rw [show 4+s*scaledAnchorTrial r s-4 = scaledAnchorTrial r s*s by ring,
      mul_div_cancel_right₀ _ hs.ne']
  have hSquare : (scaledMixedOffDiagonal r s)^2 ≤ C^2 :=
    sq_le_sq.mpr (by simpa [C, abs_of_nonneg (show 0 ≤ 92*hi + 2/lo^2 + 3/lo by
      have hhi := hr₀.trans_le hr.2
      positivity)] using hBounds.2)
  have hRayleigh := scaled_rayleigh_lower (a := a) (b := scaledMixedOffDiagonal r s)
    (d := d) hs hGap hunit (show _ = mixedRotatedForm r s p q from rfl)
  rw [hA] at hRayleigh
  constructor
  · have hError := mul_le_mul_of_nonneg_left hSquare hs.le
    linarith only [hBounds.1.1, hRayleigh, hError]
  · have hTrial : mixedRotatedForm r s 1 0 = a := by
      simp [mixedRotatedForm,a]
    rw [hTrial,hA]
    exact hBounds.1.2

private theorem rotate_quadratic {a b d p q k : ℝ} (hk : k^2 = 1/2) :
    a*(k*(p+q))^2 + 2*b*(k*(p+q))*(k*(q-p)) + d*(k*(q-p))^2 =
      ((a+d)/2-b)*p^2 + 2*((a-d)/2)*p*q + ((a+d)/2+b)*q^2 := by
  calc
    _ = k^2*(a*(p+q)^2 + 2*b*(p+q)*(q-p) + d*(q-p)^2) := by ring
    _ = _ := by rw [hk]; ring

private theorem mixedRotatedForm_matches_edge_polynomial {r s p q k : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) (hden : 1-r*s ≠ 0) (hk : k^2 = 1/2) :
    let x := (1-r*s)⁻¹
    let g := r*s
    let a := 6*x^4 + 2*x^3 + 2*s^4/g^3
    let b := 2*x^3 + 2*x^2 - 2*s^4/g^3 - 2*s^4/g^2
    let d := 2*x^2 + 6*x + 2*s^4/g^3 + 4*s^4/g^2 + 6*s^4/g
    mixedRotatedForm r s p q =
      a*(k*(p+q))^2 + 2*b*(k*(p+q))*(k*(q-p)) + d*(k*(q-p))^2 := by
  intro x g a b d
  rw [rotate_quadratic hk]
  have hx : x - 1 = r*s*x := by
    dsimp [x]
    field_simp [hden]
    ring
  have hA : (a+d)/2-b = 4+s*scaledAnchorTrial r s := by
    dsimp [a,b,d,g,scaledAnchorTrial]
    change _ = 4+s*(r*x*(3*x^3+2*x^2+x+4)+(4/r^3+4*s/r^2+3*s^2/r))
    calc
      _ = (3*x^4-x^3-x^2+3*x) + s*(4/r^3+4*s/r^2+3*s^2/r) := by
        field_simp [hr,hs]
        ring
      _ = _ := by
        rw [show 3*x^4-x^3-x^2+3*x = 4 + (x-1)*(3*x^3+2*x^2+x+4) by
          linarith only [antiDiagonal_polynomial_factor x], hx]
        ring
  have hB : (a-d)/2 = s*scaledMixedOffDiagonal r s := by
    calc
      _ = (3*x^4+x^3-x^2-3*x)-s^4*(2/(r*s)^2+3/(r*s)) := by
        dsimp [a,d,g]
        ring
      _ = _ := rotated_offDiagonal_scaled hr hs hden
  have hD : (a+d)/2+b = (a+d)/2-b + (4*x^3+4*x^2-s*(4/r^3+4*s/r^2)) := by
    dsimp [b,g]
    field_simp [hr,hs]
    ring
  rw [hD,hA,hB]
  rfl

private theorem anchorEdgeRayleigh_gap_floor {d₁ d₂ g : ℝ}
    (hunit : d₁^2 + d₂^2 = 1) (hg : 0 ≤ g) (hg₁ : g < 1) :
    4 + 4*(d₁+d₂)^2 + (10/3)*g ≤ anchorRayleigh (d₁,d₂) (1-g)⁻¹ := by
  let x := (1-g)⁻¹
  have hden : 0 < 1 - g := sub_pos.mpr hg₁
  have hx : 1 ≤ x := (one_le_inv₀ hden).mpr (by linarith)
  have hlocal : g ≤ x-1 := by
    have hident : x-1=g*x := by
      dsimp [x]
      field_simp [hden.ne']
      ring
    rw [hident]
    simpa using mul_le_mul_of_nonneg_left hx hg
  let f := fun t : ℝ => anchorRayleigh (d₁,d₂) t - (10/3)*t
  have hf : Continuous f := by unfold f anchorRayleigh; fun_prop
  have hDeriv (t : ℝ) :
      HasDerivAt f ((24*t^3+6*t^2)*d₁^2 + (12*t^2+8*t)*d₁*d₂ +
        (4*t+6)*d₂^2 - 10/3) t := by
    convert (anchorRayleigh_derivative (d₁,d₂) t).sub
      ((hasDerivAt_id t).const_mul (10/3)) using 1
    · funext y
      simp [f, Pi.sub_apply]
    · norm_num
  have hMono : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hf.continuousOn
    · intro t _
      exact (hDeriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hDeriv t).deriv]
      exact sub_nonneg.mpr (anchor_rayleigh_derivative_floor (interior_subset ht) hunit)
  have hAt := hMono (by simp) hx hx
  change anchorRayleigh (d₁,d₂) 1 - (10/3)*1 ≤ anchorRayleigh (d₁,d₂) x - (10/3)*x at hAt
  have hEndpoint : anchorRayleigh (d₁,d₂) 1 = 4 + 4*(d₁+d₂)^2 := by
    unfold anchorRayleigh
    norm_num
    nlinarith only [hunit]
  linarith only [hEndpoint, hlocal, hAt]

private theorem invCube_profile_quadratic_gap {a b r₀ r hi : ℝ}
    (ha : 0 < a) (hr₀ : 0 < r₀) (hr : 0 < r) (hhi : r ≤ hi)
    (hb : b = a * r₀ ^ 4 / 3) :
    a * (r-r₀)^2 / hi ≤ (a*r + b/r^3) - (a*r₀ + b/r₀^3) := by
  have hHi := hr.trans_le hhi
  have hIdentity :
      (a*r + b/r^3) - (a*r₀ + b/r₀^3) =
        a*(r-r₀)^2*(3*r^2+2*r*r₀+r₀^2)/(3*r^3) := by
    rw [hb]
    field_simp [hr.ne', hr₀.ne']
    ring
  calc
    _ ≤ a*(r-r₀)^2/r :=
      div_le_div_of_nonneg_left (by positivity) hr hhi
    _ = a*(r-r₀)^2*(3*r^2)/(3*r^3) := by
      field_simp [hr.ne']
    _ ≤ a*(r-r₀)^2*(3*r^2+2*r*r₀+r₀^2)/(3*r^3) := by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      linarith only [mul_nonneg hr.le hr₀.le, sq_nonneg r₀]
    _ = _ := hIdentity.symm

private theorem tendsto_profile_value_and_minimizer {X : Type*} {l : Filter X}
    {s r value : X → ℝ} {r₀ hi lowerError upperError : ℝ}
    (hscale : Tendsto s l (𝓝 0)) (hr₀ : 0 < r₀) (hroot : 4 = 10*r₀^4/3)
    (hr : ∀ᶠ x in l, 0 < r x ∧ r x ≤ hi)
    (hlower : ∀ᶠ x in l, 10*r x + 4/(r x)^3 - lowerError*s x ≤ value x)
    (hupper : ∀ᶠ x in l, value x ≤ 10*r₀ + 4/r₀^3 + upperError*s x) :
    Tendsto value l (𝓝 (10*r₀ + 4/r₀^3)) ∧ Tendsto r l (𝓝 r₀) := by
  let minimum := 10*r₀ + 4/r₀^3
  have hbelow : ∀ᶠ x in l, minimum - lowerError*s x ≤ value x := by
    filter_upwards [hr, hlower] with x hx hl
    have hgap := invCube_profile_quadratic_gap (show (0:ℝ) < 10 by norm_num)
      hr₀ hx.1 hx.2 hroot
    have hHi := hx.1.trans_le hx.2
    dsimp [minimum]
    linarith only [hgap, hl, show 0 ≤ 10*(r x-r₀)^2/hi by positivity]
  have hvalue : Tendsto value l (𝓝 minimum) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ hbelow hupper
    · simpa using tendsto_const_nhds.sub (hscale.const_mul lowerError)
    · simpa using tendsto_const_nhds.add (hscale.const_mul upperError)
  refine ⟨hvalue, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hSmall : ∀ᶠ x in l, (lowerError+upperError)*s x < 10*ε^2/(max 1 hi) :=
    (hscale.const_mul (lowerError+upperError)).eventually_lt_const
      (by simpa using (show 0 < 10*ε^2/(max 1 hi) by positivity))
  filter_upwards [hr, hlower, hupper, hSmall] with x hx hl hu hsmall
  have hgap := invCube_profile_quadratic_gap (show (0:ℝ) < 10 by norm_num)
    hr₀ hx.1 (hx.2.trans (le_max_right 1 hi)) hroot
  have hbound : 10*(r x-r₀)^2/(max 1 hi) < 10*ε^2/(max 1 hi) := by
    nlinarith only [hgap, hl, hu, hsmall]
  have hsq := (div_lt_div_iff_of_pos_right
    (show 0 < max (1:ℝ) hi from zero_lt_one.trans_le (le_max_left 1 hi))).mp hbound
  rw [Real.dist_eq]
  exact sq_lt_sq.mp (by linarith only [hsq]) |>.trans_eq (abs_of_pos hε)

private def weakOuterEdge (g s : ℝ) (d : ℝ × ℝ) : ℝ :=
  anchorRayleigh d (1-g)⁻¹ + s^4 * outerQuadratic g d

private theorem weakOuterEdge_floor {g s : ℝ} {d : ℝ × ℝ}
    (hg : g ∈ Ioo (0:ℝ) 1) (hd : d.1^2 + d.2^2 = 1) :
    4+(10/3)*g+4*(d.1+d.2)^2+(4/3)*(2-(d.1+d.2)^2)*s^4/g^3 ≤
      weakOuterEdge g s d := by
  have hA := anchorEdgeRayleigh_gap_floor hd hg.1.le hg.2
  have hO := mul_le_mul_of_nonneg_left (outer_rayleigh_gap_floor (x := d.1) (y := d.2) hg.1)
    (show 0 ≤ s^4 by positivity)
  have hComplement : (d.2-d.1)^2 = 2-(d.1+d.2)^2 := by nlinarith only [hd]
  conv at hO =>
    lhs
    rw [hComplement]
  unfold weakOuterEdge outerQuadratic
  calc
    _ = (4+4*(d.1+d.2)^2+(10/3)*g) + s^4*((4/3)*(2-(d.1+d.2)^2)/g^3) := by ring
    _ ≤ _ := add_le_add hA (hO.trans_eq (by ring))

private theorem edgeRotation_square : (Real.sqrt 2 / 2)^2 = (1/2:ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private def rotateDirection (d : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt 2 / 2 * (d.1-d.2), Real.sqrt 2 / 2 * (d.1+d.2))

private theorem rotateDirection_unit {d : ℝ × ℝ} (hd : d.1^2+d.2^2 = 1) :
    (rotateDirection d).1^2+(rotateDirection d).2^2 = 1 := by
  change (Real.sqrt 2/2*(d.1-d.2))^2 + (Real.sqrt 2/2*(d.1+d.2))^2 = 1
  rw [mul_pow, mul_pow, edgeRotation_square]
  nlinarith only [hd]

private theorem inverse_rotateDirection (d : ℝ × ℝ) :
    (Real.sqrt 2/2 * ((rotateDirection d).1+(rotateDirection d).2),
      Real.sqrt 2/2 * ((rotateDirection d).2-(rotateDirection d).1)) = d := by
  apply Prod.ext <;> simp only [rotateDirection] <;>
    nlinarith only [edgeRotation_square, congrArg (· * d.1) edgeRotation_square,
      congrArg (· * d.2) edgeRotation_square]

private theorem weakOuterEdge_eq_rotated {r s p q : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hden : 1-r*s ≠ 0) :
    weakOuterEdge (r*s) s (Real.sqrt 2/2*(p+q), Real.sqrt 2/2*(q-p)) =
      mixedRotatedForm r s p q := by
  rw [mixedRotatedForm_matches_edge_polynomial hr hs hden edgeRotation_square]
  unfold weakOuterEdge anchorRayleigh outerQuadratic
  dsimp only
  ring

private theorem weakOuterEdge_eq_rotatedDirection {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    (hden : 1-r*s ≠ 0) (d : ℝ × ℝ) :
    weakOuterEdge (r*s) s d = mixedRotatedForm r s (rotateDirection d).1 (rotateDirection d).2 := by
  rw [← weakOuterEdge_eq_rotated hr hs hden, inverse_rotateDirection]

private theorem rotated_bounds_eventually {lo hi : ℝ} (hlo : 0 < lo) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 ∧ ∀ r ∈ Icc lo hi,
      r*s ≤ 1/2 ∧ s*(4/r^3 + 4*s/r^2) ≤ 4 := by
  have hs : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  let B := 4/lo^3+4/lo^2
  have hOne : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 := hs.eventually_lt_const (by simp)
  have hHalf : ∀ᶠ s : ℝ in 𝓝[>] 0, hi*s < 1/2 :=
    (hs.const_mul hi).eventually_lt_const (by norm_num)
  have hFour : ∀ᶠ s : ℝ in 𝓝[>] 0, B*s < 4 :=
    (hs.const_mul B).eventually_lt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),hOne,hHalf,hFour] with s hpos hone hhalf hfour
  refine ⟨hpos,hone.le,fun r hr => ⟨(mul_le_mul_of_nonneg_right hr.2 hpos.le).trans hhalf.le,?_⟩⟩
  have hR := hlo.trans_le hr.1
  have hInv (n : ℕ) : 4/r^n ≤ 4/lo^n :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hlo n) (pow_le_pow_left₀ hlo.le hr.1 n)
  have hMid : 4*s/r^2 ≤ 4/r^2 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hB : 4/r^3+4*s/r^2 ≤ B := add_le_add (hInv 3) (hMid.trans (hInv 2))
  exact (mul_le_mul_of_nonneg_left hB hpos.le).trans (by simpa [mul_comm] using hfour.le)

private def trialDirection : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))

private theorem trialDirection_unit : trialDirection.1^2+trialDirection.2^2 = 1 := by
  change (Real.sqrt 2/2)^2 + (-(Real.sqrt 2/2))^2 = 1
  rw [neg_sq,edgeRotation_square]
  norm_num

private theorem weakOuterEdge_asymptotic {g : ℝ → ℝ} {d : ℝ → ℝ × ℝ} {value : ℝ → ℝ}
    (hMin : ∀ᶠ s : ℝ in 𝓝[>] 0,
      g s ∈ Ioo 0 1 ∧ (d s).1^2+(d s).2^2 = 1 ∧
      value s = weakOuterEdge (g s) s (d s) ∧
      ∀ gap ∈ Ioo (0:ℝ) 1, ∀ dir : ℝ × ℝ, dir.1^2+dir.2^2 = 1 →
        value s ≤ weakOuterEdge gap s dir) :
    let r₀ := Real.sqrt (Real.sqrt (6/5 : ℝ))
    Tendsto (fun s => (value s-4)/s) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) ∧
      Tendsto (fun s => g s/s) (𝓝[>] 0) (𝓝 r₀) := by
  intro r₀
  have hr₀ : 0 < r₀ := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num))
  have hRoot : r₀^4 = 6/5 := by
    change (Real.sqrt (Real.sqrt (6/5 : ℝ)))^(2*2) = 6/5
    rw [pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
  have hBalance : 4 = 10*r₀^4/3 := by rw [hRoot]; norm_num
  let P := fun r : ℝ => 10*r+4/r^3
  have hCoefficient : P r₀ = (40/3)*r₀ := by
    dsimp [P]
    rw [hBalance]
    field_simp [hr₀.ne']
    ring
  let E := fun lo hi : ℝ => 132*hi^2+4/lo^2+3/lo
  let U := P r₀ + E r₀ r₀
  have hU : 0 < U := by dsimp [U,P,E]; positivity
  have hTrial : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ value s ≤ 4+U*s := by
    filter_upwards [hMin,rotated_bounds_eventually (hi := r₀) hr₀] with s hmin hsmall
    obtain ⟨hs,hs₁,hbounds⟩ := hsmall
    have hR : r₀ ∈ Icc r₀ r₀ := ⟨le_rfl,le_rfl⟩
    obtain ⟨hHalf,hFour⟩ := hbounds r₀ hR
    have hGap : r₀*s ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hr₀ hs, hHalf.trans_lt (by norm_num)⟩
    have hEq := weakOuterEdge_eq_rotated (p := 1) (q := 0) hr₀.ne' hs.ne'
      (sub_ne_zero.mpr (ne_of_gt hGap.2))
    simp only [add_zero, mul_one, zero_sub, mul_neg] at hEq
    change weakOuterEdge (r₀*s) s trialDirection = mixedRotatedForm r₀ s 1 0 at hEq
    have hBound := (mixedRotatedForm_uniform_bounds
      hr₀ hR hs hs₁ hHalf hFour (by norm_num : (1:ℝ)^2+0^2=1)).2
    have hAt := hmin.2.2.2 (r₀*s) hGap trialDirection trialDirection_unit
    rw [hEq] at hAt
    have hCompare : P r₀ + E r₀ r₀*s ≤ U := by
      dsimp [U]
      have hE : 0 ≤ E r₀ r₀ := by dsimp [E]; positivity
      have hCompare := mul_le_of_le_one_right hE hs₁
      linarith only [hCompare]
    refine ⟨hs,?_⟩
    have hB : (mixedRotatedForm r₀ s 1 0-4)/s ≤ U := hBound.trans hCompare
    have hCross := (div_le_iff₀ hs).mp hB
    linarith only [hAt,hCross]
  let lo := min r₀ (min 1 (4/(3*U)))
  let hi := max r₀ (3*U/10)
  have hLo : 0 < lo := lt_min hr₀ (lt_min (by norm_num) (by positivity))
  have hr₀mem : r₀ ∈ Icc lo hi := ⟨min_le_left ..,le_max_left ..⟩
  have hLoc : ∀ᶠ s : ℝ in 𝓝[>] 0, g s/s ∈ Icc lo hi := by
    have hs : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hSmall : ∀ᶠ s : ℝ in 𝓝[>] 0, U*s < 4 :=
      (hs.const_mul U).eventually_lt_const (by norm_num)
    filter_upwards [hMin,hTrial,hSmall] with s hmin htrial hSmall
    obtain ⟨hGap,hUnit,hValue,_⟩ := hmin
    have hExcessUpper : ((d s).1+(d s).2)^2 ≤ 2 := by
      nlinarith only [hUnit,sq_nonneg ((d s).1-(d s).2)]
    have hFloor := weakOuterEdge_floor (s := s) hGap hUnit
    rw [← hValue] at hFloor
    obtain ⟨hHigh,hLow,_⟩ := localized_relative_gap htrial.1 hGap.1 (sq_nonneg _)
      hExcessUpper hU hSmall.le hFloor htrial.2
    refine ⟨?_,hHigh.trans (le_max_right ..)⟩
    by_cases hOne : g s/s ≤ 1
    · have hR : 0 < g s/s := div_pos hGap.1 htrial.1
      have hCube : (g s/s)^3 ≤ g s/s := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hR.le hOne (n := 2)) hR.le
      exact ((min_le_right ..).trans (min_le_right ..)).trans (hLow.trans hCube)
    · exact ((min_le_right ..).trans (min_le_left ..)).trans (le_of_not_ge hOne)
  let K := 92*hi+2/lo^2+3/lo
  have hscale : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [← hCoefficient]
  apply tendsto_profile_value_and_minimizer hscale hr₀ hBalance
    (hLoc.mono fun s hs => ⟨hLo.trans_le hs.1,hs.2⟩)
    (lowerError := K^2/4) (upperError := E lo hi)
  · filter_upwards [hMin,hLoc,rotated_bounds_eventually (hi := hi) hLo] with s hmin hloc hsmall
    obtain ⟨hs,hs₁,hbounds⟩ := hsmall
    obtain ⟨hHalf,hFour⟩ := hbounds _ hloc
    have hUnit := rotateDirection_unit hmin.2.1
    have hR : 0 < g s/s := hLo.trans_le hloc.1
    have hDen : 1-(g s/s)*s ≠ 0 := by rw [div_mul_cancel₀ _ hs.ne']; exact sub_ne_zero.mpr (ne_of_gt hmin.1.2)
    have hEq := weakOuterEdge_eq_rotatedDirection hR.ne' hs.ne' hDen (d s)
    rw [div_mul_cancel₀ _ hs.ne', ← hmin.2.2.1] at hEq
    rw [hEq]
    have hBound := (mixedRotatedForm_uniform_bounds hLo hloc hs hs₁ hHalf hFour hUnit).1
    dsimp only [id]
    convert hBound using 1
    dsimp [K]
    ring
  · filter_upwards [hMin,rotated_bounds_eventually (hi := hi) hLo] with s hmin hsmall
    obtain ⟨hs,hs₁,hbounds⟩ := hsmall
    obtain ⟨hHalf,hFour⟩ := hbounds r₀ hr₀mem
    have hGap : r₀*s ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hr₀ hs,hHalf.trans_lt (by norm_num)⟩
    have hEq := weakOuterEdge_eq_rotated (p := 1) (q := 0) hr₀.ne' hs.ne'
      (sub_ne_zero.mpr (ne_of_gt hGap.2))
    simp only [add_zero,mul_one,zero_sub,mul_neg] at hEq
    change weakOuterEdge (r₀*s) s trialDirection = mixedRotatedForm r₀ s 1 0 at hEq
    have hAt := hmin.2.2.2 (r₀*s) hGap trialDirection trialDirection_unit
    rw [hEq] at hAt
    exact (div_le_div_of_nonneg_right (sub_le_sub_right hAt 4) hs.le).trans
      (mixedRotatedForm_uniform_bounds hLo hr₀mem hs hs₁ hHalf hFour
        (by norm_num : (1:ℝ)^2+0^2=1)).2

private theorem weakOuterEdge_matches_hessian {α s g : ℝ} (hg : g ∈ Ioo (0:ℝ) 1)
    (d : ℝ × ℝ) :
    mixedHessian α (α*s^4) 0 ((1-g,1),d) = α * weakOuterEdge g s d := by
  rw [mixedLimit_edge hg]
  rfl

private theorem fourthRoot_pow_four {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (Real.sqrt x))^4 = x := by
  change (Real.sqrt (Real.sqrt x))^(2*2) = x
  rw [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

private theorem fourthRoot_tendsto :
    Tendsto (fun x : ℝ => Real.sqrt (Real.sqrt x)) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h : ContinuousAt (fun x : ℝ => Real.sqrt (Real.sqrt x)) 0 :=
      (Real.continuous_sqrt.comp Real.continuous_sqrt).continuousAt
    simpa using h.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with x hx
    exact Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

private theorem mixedCoefficient_weakOuter_asymptotic {α : ℝ} (hα : 0 < α)
    (points : ℝ → (ℝ × ℝ) × (ℝ × ℝ))
    (hPoints : ∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ capEdgeUnitDirections ∧
      lineHessian (limitingCost α 0 (α*ε)) (points ε).1 (points ε).2 = mixedCoefficient α (α*ε) 0) :
    let scale := fun ε : ℝ => Real.sqrt (Real.sqrt ε)
    let r₀ := Real.sqrt (Real.sqrt (6/5 : ℝ))
    Tendsto (fun ε => (mixedCoefficient α (α*ε) 0 / α - 4) / scale ε)
      (𝓝[>] 0) (𝓝 ((40/3)*r₀)) ∧
      Tendsto (fun ε => (1-(points ε).1.1) / scale ε) (𝓝[>] 0) (𝓝 r₀) := by
  intro scale r₀
  let g := fun s : ℝ => 1-(points (s^4)).1.1
  let d := fun s : ℝ => (points (s^4)).2
  let value := fun s : ℝ => mixedCoefficient α (α*s^4) 0 / α
  have hPow : Tendsto (fun s : ℝ => s^4) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h.pow 4
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs
      exact pow_pos (mem_Ioi.mp hs) 4
  have hMin : ∀ᶠ s : ℝ in 𝓝[>] 0,
      g s ∈ Ioo 0 1 ∧ (d s).1^2+(d s).2^2 = 1 ∧ value s = weakOuterEdge (g s) s (d s) ∧
      ∀ gap ∈ Ioo (0:ℝ) 1, ∀ dir : ℝ × ℝ, dir.1^2+dir.2^2 = 1 →
        value s ≤ weakOuterEdge gap s dir := by
    filter_upwards [hPow.eventually hPoints, self_mem_nhdsWithin (s := Ioi (0:ℝ))] with s hs hpos
    obtain ⟨hp,hEq⟩ := hs
    have hGap : g s ∈ Ioo (0:ℝ) 1 := by
      have hu := hp.1.1.1
      have huv := hp.1.1.2.1
      rw [hp.2] at huv
      exact ⟨sub_pos.mpr huv,sub_lt_self _ hu⟩
    have hDepth : (1-g s,1) = (points (s^4)).1 := by
      apply Prod.ext
      · simp [g]
      · exact hp.2.symm
    have hEq' : α * weakOuterEdge (g s) s (d s) = mixedCoefficient α (α*s^4) 0 := by
      rw [← weakOuterEdge_matches_hessian hGap, hDepth]
      change lineHessian (normalizeCost α 0 (α*s^4) 0) (points (s^4)).1 (points (s^4)).2 = _
      rwa [← limitingHessian_eq hp.1.1]
    refine ⟨hGap,hp.1.2,?_ ,?_⟩
    · dsimp [value]
      rw [← hEq', mul_div_cancel_left₀ _ hα.ne']
    · intro gap hgap dir hdir
      have hz : (1-gap,1) ∈ depthTriangle (1:ℝ) :=
        ⟨sub_pos.mpr hgap.2,sub_lt_self _ hgap.1,le_rfl⟩
      have hTrial : ((1-gap,1),dir) ∈ cappedUnitDirections := ⟨hz,hdir⟩
      have hBound := (mixedCoefficient_isLeast (c := 0) hα
        (mul_pos hα (pow_pos hpos 4)) (by norm_num)).2 ⟨_,hTrial,rfl⟩
      change mixedCoefficient α (α*s^4) 0 ≤ mixedHessian α (α*s^4) 0 ((1-gap,1),dir) at hBound
      rw [weakOuterEdge_matches_hessian hgap] at hBound
      exact (div_le_iff₀ hα).mpr (by simpa only [mul_comm] using hBound)
  have hAsymptotic := weakOuterEdge_asymptotic hMin
  dsimp only at hAsymptotic
  have hNear : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  refine ⟨(hAsymptotic.1.comp fourthRoot_tendsto).congr' ?_,
    (hAsymptotic.2.comp fourthRoot_tendsto).congr' ?_⟩
  · filter_upwards [hNear] with ε hε
    change (mixedCoefficient α (α*(scale ε)^4) 0 / α - 4) / scale ε = _
    have hScale : (scale ε)^4 = ε := fourthRoot_pow_four (mem_Ioi.mp hε).le
    rw [hScale]
  · filter_upwards [hNear] with ε hε
    change (1-(points ((scale ε)^4)).1.1) / scale ε = _
    have hScale : (scale ε)^4 = ε := fourthRoot_pow_four (mem_Ioi.mp hε).le
    rw [hScale]

/-- The limiting curvature and all minimizing depths have exact fourth-root laws
when the outer weight approaches zero relative to a fixed positive anchor weight. -/
theorem weak_outer_curvature_limit :
    let readCost := fun input : ℝ × (ℝ × (ℝ × ℝ)) => transformedCost input.1 0 input.2.1 input.2.2
    ∀ {α : ℝ}, 0 < α →
    let scale := fun ε : ℝ => Real.sqrt (Real.sqrt ε)
    let r₀ := Real.sqrt (Real.sqrt (6/5 : ℝ))
    ∃ L : ℝ → ℝ,
      (∀ γ > 0, 0 < L γ ∧
        IsLeast ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections) (L γ) ∧
        (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
          L γ < lineHessian (limitingCost α 0 γ) p.1 p.2) ∧
        Tendsto (fun c => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
          (fun z => readCost (α, γ, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))})
          (𝓝[>] 0) (𝓝 (L γ))) ∧
      Tendsto (fun ε => (L (α*ε)/α - 4) / scale ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) ∧
      ∀ points : ℝ → (ℝ × ℝ) × (ℝ × ℝ),
        (∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ cappedUnitDirections ∧
          lineHessian (limitingCost α 0 (α*ε)) (points ε).1 (points ε).2 = L (α*ε)) →
        Tendsto (fun ε => (1-(points ε).1.1)/scale ε) (𝓝[>] 0) (𝓝 r₀) := by
  intro readCost α hα scale r₀
  let L := fun γ => mixedCoefficient α γ 0
  have hFixed (γ : ℝ) (hγ : 0 < γ) : 0 < L γ ∧
      IsLeast ((fun p => lineHessian (limitingCost α 0 γ) p.1 p.2) '' capEdgeUnitDirections) (L γ) ∧
      (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
        L γ < lineHessian (limitingCost α 0 γ) p.1 p.2) ∧
      Tendsto (fun c => c^5 * optimalPhysicalModulus α 0 γ c) (𝓝[>] 0) (𝓝 (L γ)) := by
    obtain ⟨hMin,hBelow⟩ := mixedCoefficient_edge hα hγ
    obtain ⟨p,hp,hVal⟩ := hMin.1
    have hu := hp.1.1.1
    have hv := hu.trans hp.1.1.2.1
    have hg := sub_pos.mpr hp.1.1.2.1
    have hFloor := mixedHessian_floors hα hγ (c := 0) (by norm_num) hp.1
    change lineHessian (limitingCost α 0 γ) p.1 p.2 = L γ at hVal
    rw [limitingHessian_eq hp.1.1] at hVal
    change mixedHessian α γ 0 p = L γ at hVal
    rw [hVal] at hFloor
    exact ⟨(by positivity : 0 < 3*α/(4*p.1.1^2*p.1.2) + 3*γ/(8*p.1.2^2*(p.1.2-p.1.1))).trans_le hFloor,
      hMin,hBelow,mixedPhysicalModulus_tendsto hα hγ⟩
  refine ⟨L,hFixed,?_,?_⟩
  · have hExists (ε : ℝ) (hε : 0 < ε) :
        ∃ p ∈ capEdgeUnitDirections,
          lineHessian (limitingCost α 0 (α*ε)) p.1 p.2 = L (α*ε) :=
      (hFixed (α*ε) (mul_pos hα hε)).2.1.1
    let points : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun ε =>
      if hε : 0 < ε then (hExists ε hε).choose else ((0,0),(0,0))
    have hPoints : ∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ capEdgeUnitDirections ∧
        lineHessian (limitingCost α 0 (α*ε)) (points ε).1 (points ε).2 = L (α*ε) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
      simpa only [points,dite_eq_left (mem_Ioi.mp hε)] using (hExists ε (mem_Ioi.mp hε)).choose_spec
    exact (mixedCoefficient_weakOuter_asymptotic hα points hPoints).1
  · intro points hPoints
    have hEdge : ∀ᶠ ε : ℝ in 𝓝[>] 0, points ε ∈ capEdgeUnitDirections ∧
        lineHessian (limitingCost α 0 (α*ε)) (points ε).1 (points ε).2 = L (α*ε) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)),hPoints] with ε hε hp
      have hNot : ¬ (points ε).1.2 < 1 := by
        intro hlt
        exact ((hFixed (α*ε) (mul_pos hα (mem_Ioi.mp hε))).2.2.1 _ hp.1 hlt).ne' hp.2
      exact ⟨⟨hp.1,hp.1.1.2.2.eq_of_not_lt hNot⟩,hp.2⟩
    exact (mixedCoefficient_weakOuter_asymptotic hα points hEdge).2

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeakOuterCurvatureLimit
