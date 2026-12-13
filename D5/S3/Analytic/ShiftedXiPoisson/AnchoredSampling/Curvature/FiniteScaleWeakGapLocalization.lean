/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapLocalization
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform finite-scale localization of near-minimizers of the weak-gap Hessian. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Anchor
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability

/-! Finite-scale infimum and sample estimates for the weak-gap Hessian. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization

open Set Topology Filter
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap MovingCapWeakGap WeightedCappedLimit
open AllPathWeakGap ProfileHalfGap FiniteScaleWeightedComparison

private theorem pure_anchor_window {rho eta : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) (hEta : 0 < eta) :
    ∃ delta > 0, ∀ {c : ℝ} {p : (ℝ × ℝ) × (ℝ × ℝ)}, p ∈ cappedUnitDirections →
      |c-rho| < delta →
      |lineHessian (normalizeCost 1 0 0 c) p.1 p.2 - diagonalCurvature rho 1| < delta →
      |p.1.1-1| < eta := by
  let X := ℝ × ((ℝ × ℝ) × (ℝ × ℝ))
  let B : X → ℝ × ℝ := fun x => (x.1,lineHessian (normalizeCost 1 0 0 x.1) x.2.1 x.2.2)
  let S : Set X := {x | x.2 ∈ cappedUnitDirections}
  let ref := (rho,diagonalCurvature rho 1)
  let l := comap B (𝓝 ref) ⊓ 𝓟 S
  have hB : Tendsto B l (𝓝 ref) := tendsto_inf_left tendsto_comap
  have hS : ∀ᶠ x in l, x.2 ∈ cappedUnitDirections :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h)
  have h := moving_anchor_localization hrho hRoot hB.fst_nhds hS hB.snd_nhds
  have hNear := (Metric.tendsto_nhds.mp h.fst_nhds.fst_nhds) eta hEta
  have hNeighborhood : {x : X | x ∈ S → |x.2.1.1-1| < eta} ∈ comap B (𝓝 ref) := by
    have hNear' : ∀ᶠ x in l, |x.2.1.1-1| < eta := by
      simpa only [Real.dist_eq] using hNear
    exact eventually_inf_principal.mp hNear'
  obtain ⟨U,hU,hSub⟩ := mem_comap.mp hNeighborhood
  obtain ⟨delta,hDelta,hBall⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨delta,hDelta,?_⟩
  intro c p hp hc hh
  have hNear : dist (B (c,p)) ref < delta := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hc,hh⟩
  exact hSub (hBall (Metric.mem_ball.mpr hNear)) hp

private theorem fixed_ratio_trial {A b D k : ℝ} (hA : 0 < A) (hb : 0 < b) (hD : 0 < D) (hk : 0 < k)
    {rho c t : ℝ} (hrho : 0 < rho) (hc : rho/2 ≤ c) (ht : 0 < t) :
    let W := (1-rho/c)/t
    let P := sInf (centeredProfile A b D W '' Ioi 0)
    t^2*P ≤ (A*k^2+b/k^3+D*k^2)*t^2+(4*D*k/rho)*t*|c-rho| := by
  intro W P
  obtain ⟨y,hy,_,_⟩ := centered_profile_optimizer hA hb hD
  have hMin : P ≤ centeredProfile A b D W k := by
    change sInf (centeredProfile A b D W '' Ioi 0) ≤ _
    rw [← (hy W).2.2.1]
    have hGap := (hy W).2.2.2.1 k hk
    nlinarith only [hGap,mul_nonneg hA.le (sq_nonneg (k-y W))]
  have hRad : (max 0 (k-W))^2-(max 0 (-W))^2 ≤ k^2+2*k*max 0 (-W) := by
    rcases le_total W 0 with h | h
    · rw [max_eq_right (neg_nonneg.mpr h),max_eq_right (sub_nonneg.mpr (h.trans hk.le))]
      ring_nf
      exact le_rfl
    · rw [max_eq_left (neg_nonpos.mpr h),zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,mul_zero,add_zero]
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le hk.le (sub_le_self _ h)) 2
  have hC : 0 < c := by linarith only [hc,hrho]
  have hW : t*W = 1-rho/c := by dsimp [W]; field_simp [ht.ne']
  have hNear : t*max 0 (-W) ≤ (2/rho)*|c-rho| := by
    rw [mul_max_of_nonneg _ _ ht.le,mul_zero]
    refine max_le (by positivity) ?_
    rw [mul_neg,hW]
    have hCap : rho/c-1 ≤ |c-rho|/c := by
      rw [show rho/c-1 = (rho-c)/c by field_simp [hC.ne']]
      apply div_le_div_of_nonneg_right _ hC.le
      simpa only [neg_sub] using neg_le_abs (c-rho)
    have hDiv : 1/c ≤ 2/rho := by
      apply (div_le_iff₀ hC).2
      rw [show 2/rho*c = (2*c)/rho by ring]
      exact (le_div_iff₀ hrho).2 (by linarith only [hc])
    have h := mul_le_mul_of_nonneg_right hDiv (abs_nonneg (c-rho))
    rw [one_div,mul_comm c⁻¹,← div_eq_mul_inv] at h
    simpa only [neg_sub] using hCap.trans h
  have hRad' := mul_le_mul_of_nonneg_left hRad hD.le
  have hx := mul_le_mul_of_nonneg_left hNear
    (show 0 ≤ 2*D*k*t by positivity)
  have hScale := mul_le_mul_of_nonneg_left hMin (sq_nonneg t)
  have hBound := mul_le_mul_of_nonneg_left hRad' (sq_nonneg t)
  unfold centeredProfile at hScale
  have hx' : t^2*(D*(k^2+2*k*max 0 (-W))) ≤
      D*k^2*t^2+(4*D*k/rho)*t*|c-rho| := by
    calc
      t^2*(D*(k^2+2*k*max 0 (-W))) =
          D*k^2*t^2 + 2*D*k*t*(t*max 0 (-W)) := by ring
      _ ≤ D*k^2*t^2 + 2*D*k*t*((2/rho)*|c-rho|) := add_le_add (le_refl _) hx
      _ = _ := by ring
  have hScaledRad := hBound.trans hx'
  nlinarith only [hScale,hScaledRad]

private theorem radial_displacement {q m : ℝ} (hm : m ≤ 1) :
    (m-min 1 q)^2 ≤ (m-q)^2-(min 1 q-q)^2 := by
  rcases le_total q 1 with h | h
  · rw [min_eq_right h,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  · rw [min_eq_left h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr h)]

private theorem coordinate_bound_of_sq_le {x K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : x^2 ≤ K*L^2) : |x| ≤ (K+1)*L := by
  have hBound : K ≤ (K+1)^2 := by nlinarith only [hK,sq_nonneg K]
  have h' := h.trans (mul_le_mul_of_nonneg_right hBound (sq_nonneg L))
  exact (sq_le_sq₀ (abs_nonneg x) (by positivity)).mp (by rwa [sq_abs,mul_pow])

private theorem depth_deficit_of_energy {A D K B L z m g R G H E : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hK : 0 ≤ K) (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hCap : 1-z ≤ B*L) (hRad : (m-z)^2 ≤ R)
    (hDeficit : E ≤ L+1-z+(z-m)+g)
    (hLower : (A*g^2+D*R+G)/2 ≤ H) (hEnergy : H ≤ K*L^2) :
    E ≤ (B+2*K/D+2*K/A+3)*L := by
  have hR : 0 ≤ R := (sq_nonneg _).trans hRad
  have hControl := hLower.trans hEnergy
  have hg : g^2 ≤ (2*K/A)*L^2 := by
    rw [show 2*K/A*L^2 = 2*K*L^2/A by ring]
    exact (le_div_iff₀ hA).2 (by
      nlinarith only [hControl,mul_nonneg hD.le hR,hG])
  have hm : (m-z)^2 ≤ (2*K/D)*L^2 := by
    apply hRad.trans
    rw [show 2*K/D*L^2 = 2*K*L^2/D by ring]
    exact (le_div_iff₀ hD).2 (by
      nlinarith only [hControl,mul_nonneg hA.le (sq_nonneg g),hG])
  have hgAbs := coordinate_bound_of_sq_le (show 0 ≤ 2*K/A by positivity) hL hg
  have hmAbs := coordinate_bound_of_sq_le (show 0 ≤ 2*K/D by positivity) hL hm
  nlinarith only [hDeficit,hCap,hgAbs,hmAbs,le_abs_self g,neg_le_abs (m-z)]

private theorem low_weighted_window {rho eta : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho = 0) (hEta : 0 < eta) :
    ∃ delta > 0, ∀ {c eps s : ℝ} {p : (ℝ × ℝ) × (ℝ × ℝ)},
      c ∈ Ioo 0 1 → 0 ≤ eps → s ∈ Icc 0 1 → p ∈ cappedUnitDirections →
      |c-rho| < delta →
      lineHessian (normalizeCost 1 (eps*s) (eps*(1-s)) c) p.1 p.2 -
        diagonalCurvature c (min 1 (rho/c)) ≤ delta → |c-rho|+1-p.1.1 < eta := by
  obtain ⟨window,hWindow,hLocal⟩ := pure_anchor_window hrho hRoot (half_pos hEta)
  let base := fun c : ℝ => diagonalCurvature c (min 1 (rho/c))
  have hMin : ContinuousAt (fun c : ℝ => min 1 (rho/c)) rho :=
    continuousAt_const.min (continuousAt_const.div continuousAt_id hrho.1.ne')
  have hZ : min 1 (rho/rho) = 1 := by simp [hrho.1.ne']
  have hCont : ContinuousAt base rho := by
    unfold base diagonalCurvature
    refine ContinuousAt.div ?_ ?_ ?_
    · fun_prop (disch := assumption)
    · fun_prop (disch := assumption)
    · simp [hZ,sub_ne_zero.mpr hrho.2.ne']
  have hBase := (Metric.continuousAt_iff.mp hCont) (window/2) (half_pos hWindow)
  obtain ⟨delta,hDelta,hNear⟩ := hBase
  refine ⟨min delta (min (window/2) (eta/2)),lt_min hDelta (lt_min (half_pos hWindow) (half_pos hEta)),?_⟩
  intro c eps s p hc heps hs hp hcNear hLow
  have hB := hNear (show dist c rho < delta by
    rw [Real.dist_eq]
    exact hcNear.trans_le (min_le_left _ _))
  have hB' : |base c-diagonalCurvature rho 1| < window/2 := by
    simpa [Real.dist_eq,base,hZ] using hB
  obtain ⟨ref,_,hRef,hAnchor,_⟩ := fixed_cap_anchor_global_infimum c hc
  obtain ⟨r,_,_,hUnique,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hEq : ref = rho := (hUnique ref hRef).trans (hUnique rho hRoot).symm
  subst ref
  have hFloor : base c ≤ lineHessian (normalizeCost 1 0 0 c) p.1 p.2 :=
    hAnchor.1 ⟨p.1.1,p.1.2,p.2,hp.1.1,hp.1.2.1,hp.1.2.2,hp.2,rfl⟩
  have hCap : c ∈ Ioc (0 : ℝ) 1 := ⟨hc.1,hc.2.le⟩
  have hInner := fixedCap_inner_hessian_nonneg (β := 1) (by norm_num) hCap hp
  have hOuter := fixedCap_outer_hessian_nonneg (γ := 1) (by norm_num) hCap hp
  rw [hessian_add_weights hCap hp] at hLow
  have hAnchorLow : lineHessian (normalizeCost 1 0 0 c) p.1 p.2-base c ≤ window/2 := by
    have hLow' := hLow.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hLow',mul_nonneg (mul_nonneg heps hs.1) hInner,
      mul_nonneg (mul_nonneg heps (sub_nonneg.mpr hs.2)) hOuter]
  have hAnchorNear : |lineHessian (normalizeCost 1 0 0 c) p.1 p.2-diagonalCurvature rho 1| < window := by
    have hDecomp : lineHessian (normalizeCost 1 0 0 c) p.1 p.2-diagonalCurvature rho 1 =
        (lineHessian (normalizeCost 1 0 0 c) p.1 p.2-base c)+(base c-diagonalCurvature rho 1) := by ring
    rw [hDecomp]
    exact (abs_add_le _ _).trans_lt (by rw [abs_of_nonneg (sub_nonneg.mpr hFloor)]; linarith)
  have hCapWindow : |c-rho| < window :=
    (hcNear.trans_le ((min_le_right _ _).trans (min_le_left _ _))).trans (half_lt_self hWindow)
  have hDepth := hLocal hp hCapWindow hAnchorNear
  have hCapEta := hcNear.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  linarith only [hCapEta,neg_le_abs (p.1.1-1),hDepth]

private theorem cap_projection_deficit {rho c : ℝ} (hrho : 0 < rho) (hc : rho/2 ≤ c) :
    1-min 1 (rho/c) ≤ (2/rho)*|c-rho| := by
  have hc' : 0 < c := (half_pos hrho).trans_le hc
  rcases le_total 1 (rho/c) with h | h
  · rw [min_eq_left h,sub_self]
    positivity
  · rw [min_eq_right h,show 1-rho/c = (c-rho)/c by field_simp [hc'.ne']]
    refine (div_le_div_of_nonneg_right (le_abs_self _) hc'.le).trans ?_
    have hInv : 1/c ≤ 2/rho := (div_le_iff₀ hc').mpr (by
      rw [show 2/rho*c = (2*c)/rho by ring]
      exact (le_div_iff₀ hrho).mpr (by linarith))
    rw [div_eq_mul_one_div,mul_comm (2/rho)]
    exact mul_le_mul_of_nonneg_left hInv (abs_nonneg _)

private theorem centered_profile_pos {A b D w y : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hD : 0 ≤ D) (hy : 0 < y) : 0 < centeredProfile A b D w y := by
  unfold centeredProfile
  exact add_pos_of_pos_of_nonneg (by positivity) (centered_radial_nonnegative hD hy.le)

private theorem low_energy_comparison {rho : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hroot : anchorRadialNumerator rho = 0) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D
    let P w := sInf (F w '' Ioi 0)
    ∃ C ≥ 0, ∃ k > 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t →
      s ∈ Icc 0 1 → |c-rho|+t < eta → ∀ p ∈ cappedUnitDirections,
      let W := (1-rho/c)/t
      let H := lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2 -
        diagonalCurvature c (min 1 (rho/c))
      let m := (p.1.1+p.1.2)/2
      let g := (p.1.2-p.1.1)/2
      let R := (m-rho/c)^2-(min 1 (rho/c)-rho/c)^2
      H ≤ 2*(t^2*P W) →
      1/2 ≤ 1-C*(|c-rho|+t) ∧
        (1-C*(|c-rho|+t))*(A*g^2+D*R+t^5*b/g^3)+k/2*(p.2.1+p.2.2)^2 ≤ H := by
  intro A D b F P
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using
      anchorScaleCoefficient_pos (c := rho) (m := 1) zero_lt_one (by simpa using hrho.2)
  have hD : 0 < D := by
    have hSlope : SubcriticalJointWeakGap.limitSlope rho = 2*D := by
      unfold SubcriticalJointWeakGap.limitSlope
      dsimp [D]
      field_simp [sub_ne_zero.mpr hrho.2.ne']
      ring
    rw [← mul_pos_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num),← hSlope]
    exact SubcriticalJointWeakGap.limitSlope_pos hrho
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  obtain ⟨C,hC,k,hk,localSize,hSize,hLocal⟩ := (finite_scale_weighted_comparison hroot).1
  let localRadius := min localSize (1/(2*(C+1)))
  have hLocalRadius : 0 < localRadius := lt_min hSize (by positivity)
  obtain ⟨delta,hDelta,hWindow⟩ := low_weighted_window hrho hroot hLocalRadius
  let K := 2*(A+b+D+4*D/rho)
  have hK : 0 < K := by dsimp [K]; have := hrho.1; positivity
  let Lc := C*(2/rho+2*K/D+2*K/A+3)
  have hLc : 0 ≤ Lc := by dsimp [Lc]; have := hrho.1; positivity
  let small := min (rho/2) (min 1 (min delta (min (delta/(K+1))
    (min ((k/4)/(K+1)) (1/(2*(Lc+1)))))))
  have hSmall : 0 < small := lt_min (half_pos hrho.1)
    (lt_min zero_lt_one (lt_min hDelta (lt_min (by positivity)
      (lt_min (by positivity) (by positivity)))))
  refine ⟨Lc,hLc,k,hk,small,hSmall,?_⟩
  intro c t s hc ht hs hNear p hp
  let L := |c-rho|+t
  let W := (1-rho/c)/t
  let z := min 1 (rho/c)
  let H := lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2 -
    diagonalCurvature c z
  let value := t^2*P W
  have hLP : 0 < L := add_pos_of_nonneg_of_pos (abs_nonneg _) ht
  have hAbs : |c-rho| ≤ L := le_add_of_nonneg_right ht.le
  have hCNear : |c-rho| < rho/2 := hAbs.trans_lt (hNear.trans_le (min_le_left _ _))
  have hCap : rho/2 ≤ c := by linarith only [(abs_lt.mp hCNear).1]
  intro _ _ _ _ _ hLow
  change H ≤ 2*value at hLow
  have hEnergy : H ≤ K*L^2 := by
    have hTrial := fixed_ratio_trial hA hb hD (k := 1) zero_lt_one hrho.1 hCap ht
    norm_num only [one_pow,mul_one,div_one] at hTrial
    change value ≤ _ at hTrial
    have hTimes : (A+b+D)*t^2+4*D/rho*t*|c-rho| ≤ (A+b+D+4*D/rho)*L^2 := by
      have htL : t ≤ L := le_add_of_nonneg_left (abs_nonneg (c-rho))
      have hSq := pow_le_pow_left₀ ht.le htL 2
      have hMix : t*|c-rho| ≤ L^2 := by
        rw [pow_two]
        exact mul_le_mul htL hAbs (abs_nonneg _) hLP.le
      have hCoef : 0 ≤ 4*D/rho := by have := hrho.1; positivity
      calc
        (A+b+D)*t^2+4*D/rho*t*|c-rho|
            = (A+b+D)*t^2+(4*D/rho)*(t*|c-rho|) := by ring
        _ ≤ (A+b+D)*L^2+(4*D/rho)*L^2 :=
          add_le_add (mul_le_mul_of_nonneg_left hSq (by positivity))
            (mul_le_mul_of_nonneg_left hMix hCoef)
        _ = (A+b+D+4*D/rho)*L^2 := by ring
    have hTwice := hLow.trans (mul_le_mul_of_nonneg_left (hTrial.trans hTimes)
      (by norm_num : (0 : ℝ) ≤ 2))
    simpa only [K,mul_assoc] using hTwice
  have hOne : L ≤ 1 := hNear.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLinear : H ≤ (K+1)*L := by
    have hSq : L^2 ≤ L := by nlinarith only [mul_nonneg hLP.le (sub_nonneg.mpr hOne)]
    nlinarith only [hEnergy,mul_le_mul_of_nonneg_left hSq hK.le,hLP]
  have hReduced := hNear.trans_le (show small ≤ min delta (min (delta/(K+1))
      (min ((k/4)/(K+1)) (1/(2*(Lc+1))))) from
    (min_le_right _ _).trans (min_le_right _ _))
  have hLowDelta : H ≤ delta := hLinear.trans (le_of_lt (by
    have h := (lt_div_iff₀ (show 0 < K+1 by positivity)).mp
      (hReduced.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    simpa only [mul_comm] using h))
  have hLowK : H ≤ k/4 := hLinear.trans (le_of_lt (by
    have h := (lt_div_iff₀ (show 0 < K+1 by positivity)).mp
      (hReduced.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    simpa only [mul_comm] using h))
  have hEnters := hWindow hc (pow_nonneg ht.le 5) hs hp
    (hAbs.trans_lt (hReduced.trans_le (min_le_left _ _))) hLowDelta
  let m := (p.1.1+p.1.2)/2
  let g := (p.1.2-p.1.1)/2
  have hU : m-g = p.1.1 := by dsimp [m,g]; ring
  have hV : m+g = p.1.2 := by dsimp [m,g]; ring
  have hPoint : (m-g,m+g) = p.1 := Prod.ext hU hV
  have hg : 0 < g := div_pos (sub_pos.mpr hp.1.2.1) two_pos
  have hm : g < m := sub_pos.mp (hU ▸ hp.1.1)
  have hmG : m+g ≤ 1 := hV ▸ hp.1.2.2
  have hmCap : m ≤ 1 := by linarith only [hmG,hg]
  let E := |c-rho|+1-(m-g)
  let R := (m-rho/c)^2-(z-rho/c)^2
  let G := t^5*b/g^3
  have hE : E < localRadius := by simpa only [E,hU] using hEnters
  have hCredit : 1/2 ≤ 1-C*E := by
    have h := (lt_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp (hE.trans_le (min_le_right _ _))
    have hE' : 0 ≤ E := by dsimp [E]; linarith only [hmG,hg,abs_nonneg (c-rho)]
    nlinarith only [h,hE']
  have hPointwise := hLocal hc hg hm hmG (pow_nonneg ht.le 5) hs
    (hE.trans_le (min_le_left _ _)) hp.2
  dsimp only at hPointwise
  rw [hPoint] at hPointwise
  have hPointwise' : (1-C*E)*(A*g^2+D*R+G)+k/2*(p.2.1+p.2.2)^2 ≤ H :=
    hPointwise hLowK
  have hCapDeficit : 1-z ≤ (2/rho)*L :=
    (cap_projection_deficit hrho.1 hCap).trans (mul_le_mul_of_nonneg_left hAbs (by
      have := hrho.1; positivity))
  have hDeficit : E ≤ L+1-z+(z-m)+g := by dsimp [E]; linarith only [hAbs]
  have hR := radial_displacement (q := rho/c) hmCap
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hSum : 0 ≤ A*g^2+D*R+G := by
    have : 0 ≤ R := (sq_nonneg _).trans hR
    positivity
  have hLocBound := le_trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity : 0 ≤ k/2) (sq_nonneg (p.2.1+p.2.2)))) hPointwise'
  have hHalfBound : (A*g^2+D*R+G)/2 ≤ H := by
    rw [← one_div_mul_eq_div]
    exact (mul_le_mul_of_nonneg_right hCredit hSum).trans hLocBound
  have hEbound := depth_deficit_of_energy hA hD hK.le hLP.le hG
    hCapDeficit hR hDeficit hHalfBound hEnergy
  have hCoefficient : 1-Lc*L ≤ 1-C*E := by
    dsimp only [Lc]
    nlinarith only [mul_le_mul_of_nonneg_left hEbound hC]
  have hHalf : 1/2 ≤ 1-Lc*L := by
    have h := (lt_div_iff₀ (show 0 < 2*(Lc+1) by positivity)).mp
      (hReduced.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    nlinarith only [h,hLP]
  exact ⟨hHalf,(add_le_add_left (mul_le_mul_of_nonneg_right hCoefficient hSum) _).trans hPointwise'⟩

private theorem radial_loss_lower {q m g t : ℝ} (ht : 0 < t) (hg : 0 ≤ g) (hm : m+g ≤ 1) :
    let W := (1-q)/t
    let proj := min q (1-g)
    let x := |proj-m|/t
    0 ≤ x ∧ t^2*(x^2+2*max 0 (-W)*x) ≤ (m-q)^2-(proj-q)^2 := by
  intro W proj x
  have hx : 0 ≤ x := div_nonneg (abs_nonneg _) ht.le
  have hScale : t*x = |proj-m| := by dsimp [x]; field_simp [ht.ne']
  refine ⟨hx,?_⟩
  rcases le_total q (1-g) with hq | hq
  · have hp : proj = q := min_eq_left hq
    have hq1 : q ≤ 1 := hq.trans (sub_le_self _ hg)
    have hW : 0 ≤ W := div_nonneg (sub_nonneg.mpr hq1) ht.le
    rw [max_eq_left (neg_nonpos.mpr hW),mul_zero,zero_mul,add_zero]
    calc
      t^2*x^2 = (t*x)^2 := by ring
      _ = (m-q)^2-(proj-q)^2 := by rw [hScale,sq_abs,hp]; ring
      _ ≤ _ := le_rfl
  · have hp : proj = 1-g := min_eq_right hq
    have hProj : m ≤ proj := by rw [hp]; linarith only [hm]
    have hGap : 0 ≤ proj-m := sub_nonneg.mpr hProj
    have hWall : t*max 0 (-W) ≤ q-proj := by
      rw [mul_max_of_nonneg _ _ ht.le,mul_zero]
      have hw : -(t*W) = q-1 := by dsimp [W]; field_simp [ht.ne']; ring
      rw [mul_neg,hw,hp]
      exact max_le (sub_nonneg.mpr hq) (sub_le_sub_left (sub_le_self _ hg) _)
    rw [abs_of_nonneg hGap] at hScale
    calc
      t^2*(x^2+2*max 0 (-W)*x) = (proj-m)^2+2*(t*max 0 (-W))*(proj-m) := by
        rw [← hScale]
        ring
      _ ≤ (m-q)^2-(proj-q)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hWall hGap]

private theorem feasible_profile_with_radial_loss {A b D q m g t : ℝ}
    (ht : 0 < t) (hg : 0 < g) :
    let W := (1-q)/t
    t^2*centeredProfile A b D W (g/t)+D*((m-q)^2-(min q (1-g)-q)^2) =
      A*g^2+D*((m-q)^2-(min 1 q-q)^2)+t^5*b/g^3 := by
  intro W
  have h1 : t*max 0 (g/t-W) = max 0 (g-(1-q)) := by
    rw [mul_max_of_nonneg _ _ ht.le,mul_zero]
    congr 1
    dsimp [W]
    field_simp
  have h2 : t*max 0 (-W) = max 0 (q-1) := by
    rw [mul_max_of_nonneg _ _ ht.le,mul_zero,mul_neg]
    congr 1
    dsimp [W]
    field_simp
    ring
  have h3 (v : ℝ) : max 0 (q-v) = q-min v q := by
    rcases le_total q v with h | h
    · rw [max_eq_left (sub_nonpos.mpr h),min_eq_right h,sub_self]
    · rw [max_eq_right (sub_nonneg.mpr h),min_eq_left h]
  rw [show g-(1-q) = q-(1-g) by ring,h3,min_comm (1-g) q] at h1
  rw [h3] at h2
  have hSettings : t^2*(A*(g/t)^2+b/(g/t)^3) = A*g^2+t^5*b/g^3 := by
    field_simp [ht.ne',hg.ne']
  rw [centeredProfile,mul_add,hSettings]
  rw [show t^2*(D*(max 0 (g/t-W)^2-max 0 (-W)^2)) =
      D*((t*max 0 (g/t-W))^2-(t*max 0 (-W))^2) by ring,h1,h2]
  ring

private theorem feasible_profile_energy {A b D q m g t : ℝ} (hD : 0 ≤ D)
    (ht : 0 < t) (hg : 0 < g) (hm : m + g ≤ 1) :
    let W := (1-q)/t
    t^2*centeredProfile A b D W (g/t) ≤
      A*g^2+D*((m-q)^2-(min 1 q-q)^2)+t^5*b/g^3 := by
  intro W
  have hRadial := (radial_loss_lower (q := q) ht hg.le hm).2
  have hNonneg : 0 ≤ t^2*((|min q (1-g)-m|/t)^2 +
      2*max 0 (-W)*(|min q (1-g)-m|/t)) := by positivity
  have hLoss := mul_nonneg hD (hNonneg.trans hRadial)
  rw [← feasible_profile_with_radial_loss ht hg]
  exact le_add_of_nonneg_right hLoss

/-- The full Hessian infimum has a relative error linear in cap distance and scale. -/
private theorem infimum_estimate :
    let readH (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      let (c,t,s,p) := input
      lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let P w := sInf (centeredProfile A b D w '' Ioi 0)
    ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t → s ∈ Icc 0 1 →
      |c-rho|+t < eta →
      let W := (1-rho/c)/t
      let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => readH (c,t,s,p)
      let Q := sInf (f '' cappedUnitDirections)
      0 < P W ∧
        |(Q-diagonalCurvature c (min 1 (rho/c)))/(t^2*P W)-1| ≤ C*(|c-rho|+t) := by
  intro readH rho hroot A D b P
  obtain ⟨_,hInterval,_,hUnique,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hEq := hUnique rho hroot
  have hrho : rho ∈ Ioo 0 1 := hEq ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  obtain ⟨C,hC,k,hk,eta,hEta,hLower⟩ := low_energy_comparison hrho hroot
  obtain ⟨y,hy,C',hC',eta',hEta',hRecovery⟩ := (finite_scale_weighted_comparison hroot).2
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using
      anchorScaleCoefficient_pos (c := rho) (m := 1) zero_lt_one (by simpa using hrho.2)
  have hD : 0 < D := by
    have hSlope : SubcriticalJointWeakGap.limitSlope rho = 2*D := by
      unfold SubcriticalJointWeakGap.limitSlope
      dsimp [D]
      field_simp [sub_ne_zero.mpr hrho.2.ne']
      ring
    rw [← mul_pos_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num),← hSlope]
    exact SubcriticalJointWeakGap.limitSlope_pos hrho
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  let M := max C C'
  refine ⟨M,hC.trans (le_max_left _ _),min eta eta',lt_min hEta hEta',?_⟩
  intro c t s hc ht hs hNear W f Q
  let z := min 1 (rho/c)
  let m := 1-t*max W (y W)
  let g := t*y W
  let d : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))
  let sample := ((m-g,m+g),d)
  let value := t^2 * P W
  let L := |c-rho|+t
  have hL : 0 ≤ L := add_nonneg (abs_nonneg _) ht.le
  have hProfile : 0 < P W := by
    have hEq : centeredProfile A b D W (y W) = P W := (hy W).2
    rw [← hEq]
    exact centered_profile_pos hA hb hD.le (hy W).1
  have hValue : 0 < value := mul_pos (pow_pos ht 2) hProfile
  obtain ⟨hg,hgm,hv,hTrial⟩ := hRecovery hc ht hs (hNear.trans_le (min_le_right _ _))
  have hUnit : euclideanSquare d = 1 := anti_diagonal_unit
  have hSample : sample ∈ cappedUnitDirections :=
    ⟨⟨sub_pos.mpr hgm,by linarith only [hg],hv⟩,hUnit⟩
  obtain ⟨zOpt,hOpt,_,_⟩ := centered_profile_optimizer hA hb hD
  have hPoint (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections) :
      (1-C*L)*value+diagonalCurvature c z ≤ f p := by
    by_cases hLow : f p-diagonalCurvature c z ≤ 2*value
    · obtain ⟨hHalf,h⟩ := hLower hc ht hs (hNear.trans_le (min_le_left _ _)) p hp hLow
      let m := (p.1.1+p.1.2)/2
      let g := (p.1.2-p.1.1)/2
      have hg : 0 < g := div_pos (sub_pos.mpr hp.1.2.1) two_pos
      have hm : m+g ≤ 1 := by dsimp [m,g]; linarith only [hp.1.2.2]
      have hScalar := (hOpt W).2.2.2.1 (g/t) (div_pos hg ht)
      rw [(hOpt W).2.2.1] at hScalar
      have hMin : P W ≤ centeredProfile A b D W (g/t) := by
        linarith only [hScalar,mul_nonneg hA.le (sq_nonneg (g/t-zOpt W))]
      have hScale := (mul_le_mul_of_nonneg_left hMin (sq_nonneg t)).trans
        (feasible_profile_energy hD.le ht hg hm)
      have hMono := mul_le_mul_of_nonneg_left hScale (show 0 ≤ 1-C*L by linarith only [hHalf])
      have hDir : 0 ≤ k/2*(p.2.1+p.2.2)^2 := by positivity
      change (1-C*L)*(A*g^2+D*((m-rho/c)^2-(z-rho/c)^2)+t^5*b/g^3) +
        k/2*(p.2.1+p.2.2)^2 ≤ f p-diagonalCurvature c z at h
      change (1-C*L)*value ≤ _ at hMono
      linarith only [hMono,h,hDir]
    · have hCoef : 1-C*L ≤ 2 := by nlinarith only [mul_nonneg hC hL]
      linarith only [mul_le_mul_of_nonneg_right hCoef hValue.le,lt_of_not_ge hLow]
  have hLB : (1-C*L)*value+diagonalCurvature c z ∈ lowerBounds (f '' cappedUnitDirections) := by
    rintro _ ⟨p,hp,rfl⟩
    exact hPoint p hp
  have hMem : f sample ∈ f '' cappedUnitDirections := ⟨sample,hSample,rfl⟩
  have hQlo := le_csInf ⟨_,hMem⟩ hLB
  have hQhi := csInf_le ⟨_,hLB⟩ hMem
  change f sample-diagonalCurvature c z ≤ (1+C'*L)*t^2*P W at hTrial
  rw [mul_assoc] at hTrial
  refine ⟨hProfile,abs_le.mpr ⟨?_,?_⟩⟩
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hValue).2
    have hMono := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C ≤ M from le_max_left _ _) hL) hValue.le
    change (1-C*L)*value+diagonalCurvature c z ≤ Q at hQlo
    nlinarith only [hQlo,hMono]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hValue).2
    have hMono := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C' ≤ M from le_max_right _ _) hL) hValue.le
    change Q ≤ f sample at hQhi
    nlinarith only [hQhi,hTrial,hMono]

private theorem profile_at_stationary_point {A b D W y : ℝ} (hD : 0 ≤ D) (hy : 0 < y)
    (hstat : 2*y^4*(A*y+D*max 0 (y-W)) = 3*b) :
    centeredProfile A b D W y ≤ (5/3)*(A+D)*y^2+(8/3)*D*max 0 (-W)*y := by
  have hPole : b/y^3 = (2/3)*y*(A*y+D*max 0 (y-W)) := by
    apply (div_eq_iff (pow_ne_zero _ hy.ne')).2
    nlinarith only [hstat]
  unfold centeredProfile
  rw [hPole]
  rcases le_total W 0 with hW | hW
  · rw [max_eq_right (sub_nonneg.mpr (hW.trans hy.le)),max_eq_right (neg_nonneg.mpr hW)]
    ring_nf
    exact le_rfl
  · rw [max_eq_left (neg_nonpos.mpr hW),zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,mul_zero,zero_mul,add_zero]
    have hδ : max 0 (y-W) ≤ y := max_le hy.le (sub_le_self _ hW)
    have hδ₀ : 0 ≤ max 0 (y-W) := le_max_left _ _
    have h1 := mul_le_mul_of_nonneg_left hδ (mul_nonneg hy.le hD)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ₀ hδ 2) hD
    nlinarith only [h1,h2]

private theorem quadratic_linear_budget {x k M ε : ℝ}
    (hx : 0 ≤ x) (hk : 0 ≤ k) (hM : 0 ≤ M) (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (hBudget : x^2+2*k*x ≤ M*ε*(1+k)) :
    x^2 ≤ (2*M+M^2)*ε := by
  have hNonneg := mul_nonneg hM hε.1
  rcases le_total k 1 with h | h
  · have hBound := mul_le_mul_of_nonneg_left
      (show 1+k ≤ 2 by linarith only [h]) hNonneg
    nlinarith only [hBudget,hBound,mul_nonneg hk hx,mul_nonneg (sq_nonneg M) hε.1]
  · have hBound := mul_le_mul_of_nonneg_left
      (show 1+k ≤ 2*k by linarith only [h]) hNonneg
    have hX : x ≤ M*ε := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*k by linarith only [h])
      nlinarith only [hBudget,hBound,sq_nonneg x]
    have hSquare := pow_le_pow_left₀ hx hX 2
    have hE : ε^2 ≤ ε := by nlinarith only [mul_nonneg hε.1 (sub_nonneg.mpr hε.2)]
    nlinarith only [hSquare,mul_le_mul_of_nonneg_left hE (sq_nonneg M), hNonneg]

private theorem retained_energy_budget {scale profile radial direction H a budget : ℝ}
    (hProfile : scale ≤ profile) (hRadial : 0 ≤ radial) (hDirection : 0 ≤ direction)
    (ha : 1/2 ≤ 1-a)
    (hLower : (1-a)*(profile+radial)+direction ≤ H)
    (hUpper : H ≤ (1+budget)*scale) :
    (profile-scale+radial)/2+direction ≤ (budget+a)*scale := by
  have hNonneg : 0 ≤ profile-scale+radial :=
    add_nonneg (sub_nonneg.mpr hProfile) hRadial
  have hRetained := mul_le_mul_of_nonneg_right ha hNonneg
  nlinarith only [hRetained,hLower,hUpper]

private theorem projected_mean {q g t : ℝ} (ht : 0 < t) :
    min q (1-g) = 1-t*max ((1-q)/t) (g/t) := by
  rw [mul_max_of_nonneg _ _ ht.le]
  have hq : t*((1-q)/t) = 1-q := by field_simp
  have hg : t*(g/t) = g := by field_simp
  rw [hq,hg]
  rcases le_total (1-q) g with h | h
  · rw [max_eq_right h,min_eq_right (by linarith only [h])]
  · rw [max_eq_left h,min_eq_left (by linarith only [h])]
    ring

private theorem mean_projection_bound {A b D q m g t y E M : ℝ}
    (hA : 0 < A) (hD : 0 < D) (ht : 0 < t) (hy : 0 < y)
    (hg : 0 ≤ g) (hm : m+g ≤ 1) (hM : 0 ≤ M) (hE : E ∈ Icc (0 : ℝ) 1)
    (hStationary : 2*y^4*(A*y+D*max 0 (y-(1-q)/t)) = 3*b)
    (hRadial : D*((m-q)^2-(min q (1-g)-q)^2) ≤ M*E*(t^2*centeredProfile A b D ((1-q)/t) y)) :
    let J := M*(3*(A+D))/D
    (|m-min q (1-g)|/(t*y))^2 ≤ (2*J+J^2)*E := by
  intro J
  let W := (1-q)/t
  let wall := max 0 (-W)
  let k := wall/y
  let x := |min q (1-g)-m|/(t*y)
  have hk : 0 ≤ k := div_nonneg (le_max_left _ _) hy.le
  have hx : 0 ≤ x := div_nonneg (abs_nonneg _) (mul_pos ht hy).le
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hE' := hE.1
  have hWall : y*k = wall := by dsimp [k]; field_simp
  have hX : y*x = |min q (1-g)-m|/t := by dsimp [x]; field_simp
  have hRad := (radial_loss_lower (q := q) ht hg hm).2
  change t^2*((|min q (1-g)-m|/t)^2+2*wall*(|min q (1-g)-m|/t)) ≤ _ at hRad
  rw [← hX,← hWall] at hRad
  have hP := profile_at_stationary_point hD.le hy hStationary
  change centeredProfile A b D W y ≤ (5/3)*(A+D)*y^2+(8/3)*D*wall*y at hP
  rw [← hWall] at hP
  have hProfile : centeredProfile A b D W y ≤ 3*(A+D)*y^2*(1+k) := by
    have hY := sq_nonneg y
    nlinarith only [hP,mul_nonneg (add_nonneg hA.le hD.le) hY,
      mul_nonneg (mul_nonneg hA.le hk) hY,mul_nonneg (mul_nonneg hD.le hk) hY]
  have hLeft : D*(t^2*y^2)*(x^2+2*k*x) ≤ D*((m-q)^2-(min q (1-g)-q)^2) := by
    convert mul_le_mul_of_nonneg_left hRad hD.le using 1
    ring
  have hRight := mul_le_mul_of_nonneg_left hProfile
    (show 0 ≤ M*E*t^2 by positivity)
  have hBudget : x^2+2*k*x ≤ J*E*(1+k) := by
    apply le_of_mul_le_mul_left _ (show 0 < D*(t^2*y^2) by positivity)
    calc
      D*(t^2*y^2)*(x^2+2*k*x) ≤ M*E*(t^2*centeredProfile A b D W y) := hLeft.trans hRadial
      _ ≤ D*(t^2*y^2)*(J*E*(1+k)) := by
        calc
          _ = M*E*t^2*centeredProfile A b D W y := by ring
          _ ≤ _ := hRight
          _ = _ := by dsimp [J]; field_simp
  rw [abs_sub_comm]
  exact quadratic_linear_budget hx hk hJ hE hBudget

/-- Near-minimizing samples have uniform relative depth bounds at finite scale. -/
theorem finite_scale_weak_gap_localization :
    let readH (input : ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
      let (c,t,s,p) := input
      lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D
    let P w := sInf (F w '' Ioi 0)
    (∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t → s ∈ Icc 0 1 →
        |c-rho|+t < eta →
        let W := (1-rho/c)/t
        let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => readH (c,t,s,p)
        let Q := sInf (f '' cappedUnitDirections)
        0 < P W ∧
          |(Q-diagonalCurvature c (min 1 (rho/c)))/(t^2*P W)-1| ≤ C*(|c-rho|+t)) ∧
    (∃ y : ℝ → ℝ, (∀ w, 0 < y w ∧ 0 < P w ∧ F w (y w) = P w) ∧
        ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t → s ∈ Icc 0 1 →
        ∀ p ∈ cappedUnitDirections,
        let W := (1-rho/c)/t
        let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => readH (c,t,s,p)
        let Q := sInf (f '' cappedUnitDirections)
        let e := (f p-Q)/(t^2*P W)
        let delta := |c-rho|+t+e
        delta < eta →
        let g := (p.1.2-p.1.1)/2
        let m := (p.1.1+p.1.2)/2
        |g/(t*y W)-1|+|m-(1-t*max W (y W))|/(t*y W) ≤ C*Real.sqrt delta ∧
          (p.2.1+p.2.2)^2/(t^2*P W) ≤ C*delta) := by
  intro readH rho hroot A D b F P
  have hInfimum := infimum_estimate hroot
  refine ⟨hInfimum,?_⟩
  obtain ⟨_,hInterval,_,hUnique,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hrho : rho ∈ Ioo 0 1 := hUnique rho hroot ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  have hA : 0 < A := by
    simpa [A,anchorScaleCoefficient] using
      anchorScaleCoefficient_pos (c := rho) (m := 1) zero_lt_one (by simpa using hrho.2)
  have hD : 0 < D := by
    have hSlope : SubcriticalJointWeakGap.limitSlope rho = 2*D := by
      unfold SubcriticalJointWeakGap.limitSlope
      dsimp [D]
      field_simp [sub_ne_zero.mpr hrho.2.ne']
      ring
    rw [← mul_pos_iff_of_pos_left (show (0 : ℝ) < 2 by norm_num),← hSlope]
    exact SubcriticalJointWeakGap.limitSlope_pos hrho
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  obtain ⟨y,hStable,_⟩ := RelativeProfileStability.sharp_relative_profile_stability hA hb hD
  obtain ⟨z,hOpt,_,_⟩ := centered_profile_optimizer hA hb hD
  have hStationary (w : ℝ) : 2*(y w)^4*(A*y w+D*max 0 (y w-w)) = 3*b := by
    have hGap := (hOpt w).2.2.2.1 (y w) (hStable w).1
    change A*(y w-z w)^2 ≤ F w (y w)-F w (z w) at hGap
    have hyMin : F w (y w) = P w := (hStable w).2.2.1
    have hzMin : F w (z w) = P w := (hOpt w).2.2.1
    rw [hyMin,hzMin,sub_self] at hGap
    have hEq : y w = z w := by
      by_contra hNe
      exact (not_lt_of_ge hGap) (mul_pos hA (sq_pos_of_ne_zero (sub_ne_zero.mpr hNe)))
    rw [hEq]
    exact (hOpt w).2.1
  obtain ⟨C,hC,k,hk,eta,hEta,hLower⟩ := low_energy_comparison hrho hroot
  obtain ⟨C',hC',eta',hEta',hUpper⟩ := hInfimum
  let M := C+C'+1
  have hM : 0 < M := by dsimp [M]; positivity
  let J := (2*M)*(3*(A+D))/D
  let B := (16/9)*(2*M)*(1+2*M)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := 2*(B+1)+(2*J+J^2+1)+2*M/k
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨y,fun w => ⟨(hStable w).1,(hStable w).2.1,(hStable w).2.2.1⟩,
    K,hK,min eta (min eta' (min 1 (1/M))),lt_min hEta (lt_min hEta' (lt_min zero_lt_one (by positivity))),?_⟩
  intro c t s hc ht hs p hp W f Q e delta hSmall g m
  let L := |c-rho|+t
  let value := t^2*P W
  let H := f p-diagonalCurvature c (min 1 (rho/c))
  have hValue : 0 < value := mul_pos (pow_pos ht 2) (hStable W).2.1
  have hc' : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  have hBdd : BddBelow (f '' cappedUnitDirections) := by
    refine ⟨capBaseline rho c, ?_⟩
    rintro _ ⟨p',hp',rfl⟩
    have hAnchor := (pure_anchor_glb_image hc hroot).1 ⟨p',hp',rfl⟩
    have hInner := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hc' hp'
    have hOuter := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hc' hp'
    change _ ≤ lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p'.1 p'.2
    rw [hessian_add_weights hc' hp']
    exact hAnchor.trans ((le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (pow_nonneg ht.le _) hs.1) hInner)).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (pow_nonneg ht.le _) (sub_nonneg.mpr hs.2)) hOuter)))
  have he : 0 ≤ e := div_nonneg (sub_nonneg.mpr (csInf_le hBdd ⟨p,hp,rfl⟩)) hValue.le
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLle : L ≤ delta := le_add_of_nonneg_right he
  have hDelta : delta ∈ Icc (0 : ℝ) 1 := ⟨hL.trans hLle,hSmall.le.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hDeltaNonneg := hDelta.1
  have hNear := hLle.trans_lt hSmall
  have hQ := (hUpper hc ht hs (hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).2
  have hQ' := (div_le_iff₀ hValue).mp (sub_le_iff_le_add.mp (le_trans (le_abs_self _) hQ))
  change Q-diagonalCurvature c (min 1 (rho/c)) ≤ (C'*L+1)*value at hQ'
  have hE : e*value = f p-Q := div_mul_cancel₀ _ hValue.ne'
  have hBudget : C'*L+e ≤ M*delta := by
    change C'*L+e ≤ M*(L+e)
    dsimp [M]
    nlinarith only [mul_nonneg hC hL,mul_nonneg hC he,mul_nonneg hC' he,hL]
  have hTight : M*delta ≤ 1 := by
    rw [mul_comm M]
    exact (le_div_iff₀ hM).mp (hSmall.le.trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hH : H ≤ (1+(C'*L+e))*value := by dsimp only [H]; nlinarith only [hQ',hE]
  have hLow : H ≤ 2*value := hH.trans (mul_le_mul_of_nonneg_right (by linarith only [hBudget,hTight]) hValue.le)
  obtain ⟨hHalf,hPoint⟩ := hLower hc ht hs (hNear.trans_le (min_le_left _ _)) p hp hLow
  have hg : 0 < g := div_pos (sub_pos.mpr hp.1.2.1) two_pos
  have hm : m+g ≤ 1 := by dsimp [m,g]; linarith only [hp.1.2.2]
  let profile := t^2*F W (g/t)
  let radial := D*((m-rho/c)^2-(min (rho/c) (1-g)-rho/c)^2)
  let direction := k/2*(p.2.1+p.2.2)^2
  have hDefault := (hOpt W).2.2.2.1 (g/t) (div_pos hg ht)
  change A*(g/t-z W)^2 ≤ F W (g/t)-F W (z W) at hDefault
  have hzMin : F W (z W) = P W := (hOpt W).2.2.1
  rw [hzMin] at hDefault
  have hProfile : P W ≤ F W (g/t) :=
    sub_nonneg.mp ((mul_nonneg hA.le (sq_nonneg _)).trans hDefault)
  have hScaled : value ≤ profile := mul_le_mul_of_nonneg_left hProfile (sq_nonneg t)
  have hRadial : 0 ≤ radial := by
    have h := (radial_loss_lower (q := rho/c) ht hg.le hm).2
    have hNonneg : 0 ≤ t^2*((|min (rho/c) (1-g)-m|/t)^2 +
        2*max 0 (-((1-rho/c)/t))*(|min (rho/c) (1-g)-m|/t)) := by positivity
    exact mul_nonneg hD.le (hNonneg.trans h)
  have hDirection : 0 ≤ direction := by dsimp [direction]; positivity
  have hLocal : (1-C*L)*(profile+radial)+direction ≤ H := by
    dsimp only [profile,radial]
    rw [show t^2*F W (g/t)+D*((m-rho/c)^2-(min (rho/c) (1-g)-rho/c)^2) =
        A*g^2+D*((m-rho/c)^2-(min 1 (rho/c)-rho/c)^2)+t^5*b/g^3
      from feasible_profile_with_radial_loss ht hg]
    exact hPoint
  have hCombined := retained_energy_budget hScaled hRadial hDirection hHalf hLocal hH
  have hFullBudget : (C'*L+e+C*L) ≤ M*delta := by
    change _ ≤ M*(L+e)
    dsimp [M]
    nlinarith only [mul_nonneg hC he,mul_nonneg hC' he,hL]
  have hLoss := hCombined.trans (mul_le_mul_of_nonneg_right hFullBudget hValue.le)
  have hRadBound : radial ≤ (2*M)*delta*value := by
    linarith only [hLoss,hScaled,hDirection]
  have hDirectionBound : (p.2.1+p.2.2)^2/value ≤ (2*M/k)*delta := by
    apply (div_le_iff₀ hValue).2
    apply le_of_mul_le_mul_left _ hk
    have hBound : direction ≤ M*delta*value := by linarith only [hLoss,hScaled,hRadial]
    dsimp [direction] at hBound
    calc
      k*(p.2.1+p.2.2)^2 ≤ 2*(M*delta*value) := by linarith only [hBound]
      _ = k*((2*M/k)*delta*value) := by field_simp
  let excess := (F W (g/t)-P W)/P W
  have hExcess : 0 ≤ excess := div_nonneg (sub_nonneg.mpr hProfile) (hStable W).2.1.le
  have hExcessBound : excess ≤ 2*M*delta := by
    apply (div_le_iff₀ (hStable W).2.1).2
    apply le_of_mul_le_mul_left _ (pow_pos ht 2)
    have hBound : profile-value ≤ (2*M)*delta*value := by linarith only [hLoss,hRadial,hDirection]
    dsimp [profile,value] at hBound
    linarith only [hBound]
  have hGap := ((hStable W).2.2.2 (g/t) (div_pos hg ht)).2
  change ((g/t)/(y W)-1)^2 ≤ (16/9)*excess*(1+excess) at hGap
  have hGapSq : (g/(t*y W)-1)^2 ≤ B*delta := by
    rw [div_div] at hGap
    have hExcessUniform : excess ≤ 2*M := hExcessBound.trans
      (mul_le_of_le_one_right (by positivity) hDelta.2)
    have hProduct := mul_le_mul hExcessBound (add_le_add_right hExcessUniform 1)
      (by positivity : 0 ≤ 1+excess) (by positivity : 0 ≤ 2*M*delta)
    have hScaledProduct := mul_le_mul_of_nonneg_left hProduct (by norm_num : (0 : ℝ) ≤ 16/9)
    exact hGap.trans (by dsimp [B]; nlinarith only [hScaledProduct])
  have hMeanSq := mean_projection_bound hA hD ht (hStable W).1 hg.le hm (show 0 ≤ 2*M by positivity)
    hDelta (hStationary W)
  have hRadial' : radial ≤ (2*M)*delta*(t^2*F W (y W)) := by
    have hyMin : F W (y W) = P W := (hStable W).2.2.1
    rw [hyMin]
    exact hRadBound
  have hMeanSq' : (|m-min (rho/c) (1-g)|/(t*y W))^2 ≤ (2*J+J^2)*delta :=
    hMeanSq hRadial'
  have hSqrtSq := Real.sq_sqrt hDelta.1
  have hGapBound := coordinate_bound_of_sq_le hB (Real.sqrt_nonneg delta)
    (by rwa [hSqrtSq] : (g/(t*y W)-1)^2 ≤ B*(Real.sqrt delta)^2)
  have hMeanBound := coordinate_bound_of_sq_le (show 0 ≤ 2*J+J^2 by positivity)
    (Real.sqrt_nonneg delta) (by rwa [hSqrtSq] :
      (|m-min (rho/c) (1-g)|/(t*y W))^2 ≤ (2*J+J^2)*(Real.sqrt delta)^2)
  have hTY : 0 < t*y W := mul_pos ht (hStable W).1
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hTY.le)] at hMeanBound
  have hTransfer : |min (rho/c) (1-g)-(1-t*max W (y W))|/(t*y W) ≤ |g/(t*y W)-1| := by
    rw [projected_mean ht]
    change |1-t*max W (g/t)-(1-t*max W (y W))|/(t*y W) ≤ _
    rw [show 1-t*max W (g/t)-(1-t*max W (y W)) = t*(max W (y W)-max W (g/t)) by ring,
      abs_mul,abs_of_pos ht]
    have hMax : |max W (y W)-max W (g/t)| ≤ |g/t-y W| := by
      rw [max_comm W (y W),max_comm W (g/t),abs_sub_comm (g/t)]
      exact abs_max_sub_max_le_abs _ _ _
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hMax ht.le) hTY.le |>.trans_eq ?_
    have hAbsScale : t*|g/t-y W| = |t*(g/t-y W)| :=
      by rw [abs_mul,abs_of_pos ht]
    rw [hAbsScale]
    rw [show t*y W = |t*y W| from (abs_of_pos hTY).symm, ← abs_div]
    rw [abs_of_pos hTY]
    congr 1
    field_simp [(hStable W).1.ne']
    <;> ring
  have hTriangle : |m-(1-t*max W (y W))|/(t*y W) ≤
      |m-min (rho/c) (1-g)|/(t*y W)+|min (rho/c) (1-g)-(1-t*max W (y W))|/(t*y W) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hTY.le
    exact abs_sub_le _ _ _
  constructor
  · dsimp only [K]
    nlinarith only [hGapBound,hMeanBound,hTransfer,hTriangle,
      mul_nonneg (by positivity : 0 ≤ 2*M/k) (Real.sqrt_nonneg delta)]
  · change (p.2.1+p.2.2)^2/value ≤ K*delta
    refine hDirectionBound.trans (mul_le_mul_of_nonneg_right ?_ hDelta.1)
    dsimp [K]
    linarith only [hB,hJ,sq_nonneg J]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization
