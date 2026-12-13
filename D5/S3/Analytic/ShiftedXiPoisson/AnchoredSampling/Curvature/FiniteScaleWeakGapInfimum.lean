/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeakGapInfimum
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform relative finite-scale error for the weak-gap Hessian infimum. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Anchor

/-! A relative error bound for the full weak-gap infimum at finite scale. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum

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

/-- The feasible mean is at most the cap minus the half-gap. -/
private theorem feasible_radial_term {q m g t : ℝ} (ht : 0 < t) (hm : m+g ≤ 1) :
    let W := (1-q)/t
    t^2*((max 0 (g/t-W))^2-(max 0 (-W))^2) ≤
      (m-q)^2-(min 1 q-q)^2 := by
  intro W
  have h1 : t*max 0 (g/t-W) = max 0 (g-(1-q)) := by
    rw [mul_max_of_nonneg _ _ ht.le,mul_zero]
    congr 1
    dsimp [W]
    field_simp [ht.ne']
  have h2 : -(t*max 0 (-W)) = min 1 q-q := by
    rw [mul_max_of_nonneg _ _ ht.le,mul_zero,mul_neg]
    have h : t*W = 1-q := by dsimp [W]; field_simp [ht.ne']
    rw [h]
    rcases le_total q 1 with hq | hq
    · rw [max_eq_left (neg_nonpos.mpr (sub_nonneg.mpr hq)),min_eq_right hq,sub_self,neg_zero]
    · rw [max_eq_right (neg_nonneg.mpr (sub_nonpos.mpr hq)),min_eq_left hq,neg_neg]
  have h1le : max 0 (g-(1-q)) ≤ |m-q| := by
    refine max_le (abs_nonneg _) ?_
    linarith only [hm,neg_le_abs (m-q)]
  have hSq := pow_le_pow_left₀ (le_max_left 0 (g-(1-q))) h1le 2
  rw [← h1, sq_abs] at hSq
  rw [← h2]
  nlinarith only [hSq]

private theorem coordinate_bound_of_sq_le {x K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : x^2 ≤ K*L^2) : |x| ≤ (K+1)*L := by
  have hBound : K ≤ (K+1)^2 := by nlinarith only [hK,sq_nonneg K]
  have h' := h.trans (mul_le_mul_of_nonneg_right hBound (sq_nonneg L))
  exact (sq_le_sq₀ (abs_nonneg x) (by positivity)).mp (by rwa [sq_abs,mul_pow])

/-- The pointwise bound forces the depth deficit to be linear in the cap distance and scale. -/
private theorem relative_bound {A D B C K L z m g R G H P E : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hG : 0 ≤ G)
    (hCap : 1-z ≤ B*L) (hRad : (m-z)^2 ≤ R)
    (hDeficit : E ≤ L+1-z+(z-m)+g) (hLocal : 1/2 ≤ 1-C*E)
    (hLower : (1-C*E)*(A*g^2+D*R+G) ≤ H)
    (hEnergy : H ≤ K*L^2) (hP : 0 ≤ P) (hTrial : P ≤ A*g^2+D*R+G) :
    (1-C*(B+2*K/D+2*K/A+3)*L)*P ≤ H := by
  have hR : 0 ≤ R := (sq_nonneg _).trans hRad
  have hSum : 0 ≤ A*g^2+D*R+G := by positivity
  have hControl := (mul_le_mul_of_nonneg_right hLocal hSum).trans (hLower.trans hEnergy)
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
  have hLinear : E ≤ (B+2*K/D+2*K/A+3)*L := by
    nlinarith only [hDeficit,hCap,hgAbs,hmAbs,le_abs_self g,neg_le_abs (m-z)]
  have hCoefficient : 1-C*(B+2*K/D+2*K/A+3)*L ≤ 1-C*E := by
    nlinarith only [mul_le_mul_of_nonneg_left hLinear hC]
  exact (mul_le_mul_of_nonneg_right hCoefficient hP).trans
    ((mul_le_mul_of_nonneg_left hTrial (by linarith only [hLocal])).trans hLower)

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

private theorem uniform_pointwise_lower {rho : ℝ} (hrho : rho ∈ Ioo 0 1)
    (hroot : anchorRadialNumerator rho = 0) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D
    let P w := sInf (F w '' Ioi 0)
    ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t → s ∈ Icc 0 1 →
      |c-rho|+t < eta → ∀ p ∈ cappedUnitDirections,
      (1-C*(|c-rho|+t))*t^2*P ((1-rho/c)/t) ≤
        lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) p.1 p.2 -
          diagonalCurvature c (min 1 (rho/c)) := by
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
  obtain ⟨y,hOpt,_,_⟩ := centered_profile_optimizer hA hb hD
  obtain ⟨C,hC,k,hk,localSize,hSize,hLocal⟩ := (finite_scale_weighted_comparison hroot).1
  let localRadius := min localSize (1/(2*(C+1)))
  have hLocalRadius : 0 < localRadius := lt_min hSize (by positivity)
  obtain ⟨delta,hDelta,hWindow⟩ := low_weighted_window hrho hroot hLocalRadius
  let K := A+b+D+4*D/rho
  have hK : 0 < K := by dsimp [K]; have := hrho.1; positivity
  let small := min (rho/2) (min 1 (min delta (min (delta/(K+1)) ((k/4)/(K+1)))))
  have hSmall : 0 < small := lt_min (half_pos hrho.1)
    (lt_min zero_lt_one (lt_min hDelta (lt_min (by positivity) (by positivity))))
  let Lc := C*(2/rho+2*K/D+2*K/A+3)
  have hLc : 0 ≤ Lc := by dsimp [Lc]; have := hrho.1; positivity
  refine ⟨Lc,hLc,small,hSmall,?_⟩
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
  have hPos : 0 < P W := by
    change 0 < sInf (centeredProfile A b D W '' Ioi 0)
    rw [← (hOpt W).2.2.1]
    exact centered_profile_pos hA hb hD.le (hOpt W).1.1
  have hValue : 0 ≤ value := mul_nonneg (sq_nonneg _) hPos.le
  change (1-Lc*L)*t^2*P W ≤ H
  rw [mul_assoc]
  change (1-Lc*L)*value ≤ H
  by_cases high : value ≤ H
  · exact (mul_le_of_le_one_left hValue (by nlinarith only [mul_nonneg hLc hLP.le])).trans high
  have hEnergy : H ≤ K*L^2 := by
    have hTrial := fixed_ratio_trial hA hb hD (k := 1) zero_lt_one hrho.1 hCap ht
    norm_num only [one_pow,mul_one,div_one] at hTrial
    refine (le_of_not_ge high).trans (hTrial.trans ?_)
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
      _ = K*L^2 := by dsimp [K]; ring
  have hOne : L ≤ 1 := hNear.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLinear : H ≤ (K+1)*L := by
    have hSq : L^2 ≤ L := by nlinarith only [mul_nonneg hLP.le (sub_nonneg.mpr hOne)]
    nlinarith only [hEnergy,mul_le_mul_of_nonneg_left hSq hK.le,hLP]
  have hReduced := hNear.trans_le (show small ≤ min delta (min (delta/(K+1)) ((k/4)/(K+1))) from
    (min_le_right _ _).trans (min_le_right _ _))
  have hLowDelta : H ≤ delta := hLinear.trans (le_of_lt (by
    have h := (lt_div_iff₀ (show 0 < K+1 by positivity)).mp
      (hReduced.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    simpa only [mul_comm] using h))
  have hLowK : H ≤ k/4 := hLinear.trans (le_of_lt (by
    have h := (lt_div_iff₀ (show 0 < K+1 by positivity)).mp
      (hReduced.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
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
  have hLocBound : (1-C*E)*(A*g^2+D*R+G) ≤ H := by
    dsimp only at hPointwise
    rw [hPoint] at hPointwise
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))) (hPointwise hLowK)
  have hScale : value ≤ A*g^2+D*R+G := by
    have hScalar : P W ≤ F W (g/t) := by
      change sInf (centeredProfile A b D W '' Ioi 0) ≤ centeredProfile A b D W (g/t)
      rw [← (hOpt W).2.2.1]
      have h := (hOpt W).2.2.2.1 (g/t) (div_pos hg ht)
      nlinarith only [h,mul_nonneg hA.le (sq_nonneg (g/t-y W))]
    have hRad : t^2*((max 0 (g/t-W))^2-(max 0 (-W))^2) ≤ R :=
      feasible_radial_term ht hmG
    have hGapEq : t^2*(A*(g/t)^2+b/(g/t)^3) = A*g^2+G := by
      dsimp [G]
      field_simp [ht.ne',hg.ne']
    have hFromProfile := mul_le_mul_of_nonneg_left hScalar (sq_nonneg t)
    change value ≤ t^2*centeredProfile A b D W (g/t) at hFromProfile
    calc
      value ≤ t^2*centeredProfile A b D W (g/t) := hFromProfile
      _ = (A*g^2+G)+D*(t^2*((max 0 (g/t-W))^2-(max 0 (-W))^2)) := by
        rw [centeredProfile,mul_add,hGapEq]
        ring
      _ ≤ A*g^2+D*R+G := by linarith only [mul_le_mul_of_nonneg_left hRad hD.le]
  have hCapDeficit : 1-z ≤ (2/rho)*L :=
    (cap_projection_deficit hrho.1 hCap).trans (mul_le_mul_of_nonneg_left hAbs (by
      have := hrho.1; positivity))
  have hDeficit : E ≤ L+1-z+(z-m)+g := by dsimp [E]; linarith only [hAbs]
  have hR := radial_displacement (q := rho/c) hmCap
  have hG : 0 ≤ G := by dsimp [G]; positivity
  exact relative_bound hA hD hC hK.le hLP.le hG hCapDeficit hR hDeficit hCredit
    hLocBound hEnergy hValue hScale

/-- The full Hessian infimum has a relative error linear in cap distance and scale. -/
theorem finite_scale_weak_gap_infimum :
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
  obtain ⟨C,hC,eta,hEta,hLower⟩ := uniform_pointwise_lower hrho hroot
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
  have hPoint (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections) :
      (1-C*L)*value+diagonalCurvature c z ≤ f p := by
    have h := hLower hc ht hs (hNear.trans_le (min_le_left _ _)) p hp
    change (1-C*L)*t^2*P W ≤ f p-diagonalCurvature c z at h
    rw [mul_assoc] at h
    linarith only [h]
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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
