/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchFiniteLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchFiniteLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Finite relative-rate limit of signed-chart disagreement under a moving cap. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchVariableGeometry

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory Topology
open scoped Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap JointDirectionReduction WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap ContactProfile ContactCurve ContactJointDirection ContactRegularity
open ContactSublevelVolume ContactOptimizerInvariantLaw ContactBranchDisagreementVolume
open ContactSignedDensity ContactDeficit ContactSlope
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
open ContactBranchDisagreementCoefficient ContactBranchSmallExcess
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry

open MovingCapWeakGap.ContactMultiplier
open ContactBranchJointLimit ContactBranchVariableGeometry

open private local_depth_budget normalized_depth_radius from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointGeometry

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchFiniteLimit

noncomputable section

private theorem variable_scaled_depth_support
    {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ}
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),d) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),d) = contactInfimum rho (t,w t))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t) :
    ∃ R > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      let d := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      ∀ (v : ℝ × ℝ) (b : ℝ),
        (s t • v+x t,b) ∈ branchDisagreementEvent rho (w t) ((s t)^2) d t → ‖v‖ < R := by
  subst k
  let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
  let F := 𝓝[>] (0:ℝ)
  let H (t : ℝ) := contactHessian rho (t,w t)
  let Q (t : ℝ) := contactInfimum rho (t,w t)
  let A := anchorScaleCoefficient rho 1
  let D := radialCoefficient rho rho 1
  let G := jointSeparation rho (0,k,k)
  let η := min (5*A) (min D G)/2
  obtain ⟨hRho,hA,_,hD,hk,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  have hG : 0 < G := by
    obtain ⟨_,_,hpos,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hpos
  change 0 < A at hA
  change 0 < D at hD
  have hη : 0 < η := half_pos (lt_min (by positivity) (lt_min hD hG))
  have hη₁ : 2*η ≤ 5*A := by dsimp [η]; linarith only [min_le_left (5*A) (min D G)]
  have hη₂ : 2*η ≤ D := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_left D G)]
  have hη₃ : η ≤ G := by
    dsimp [η]
    linarith only [(min_le_right (5*A) (min D G)).trans (min_le_right D G),hG]
  obtain ⟨_,_,α,hα,hModel⟩ := moving_cap_joint_depth_direction_error hRoot η hη
  refine ⟨Real.sqrt (1/η),by positivity,?_⟩
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPath := ht.prodMk_nhds hw
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t in F, (s t)^2 < α := by
    have h := (hs.pow 2).eventually (Iio_mem_nhds (show (0:ℝ)^2<α by simpa using hα))
    exact h
  filter_upwards [hX,hS,hPos,hSmall,hPath.eventually hModel,
    hPath.eventually (moving_cap_contact_observation_independent hRoot)]
    with t hXt hSt htt hSmall hModel hInv
  intro d v b hb
  let z := s t • v+x t
  change (depths (t,x t),d) ∈ cappedUnitDirections ∧
    H t (depths (t,x t),d) = Q t at hXt
  obtain ⟨y,hy,hyQ,hμ,_,_,hNear⟩ := hModel htt
  obtain ⟨hyDepth,_,_⟩ := hInv htt (depths (t,x t),d) hXt.1 hXt.2 y hy hyQ
  have hxEq : scaledDepth t y.1 = x t := by
    rw [show y.1 = depths (t,x t) from hyDepth]
    exact scaled_depth_of_depths htt.ne' (x t)
  have hClose (θ : ℝ) (hGate : (restoredDepth t z,θ) ∈
      contactSamples (H t) d (Q t+(s t)^2*t^2)) : ‖v‖ < Real.sqrt (1/η) := by
    let dir := angleDirection d θ
    let y' := (restoredDepth t z,dir)
    have hy' : y' ∈ cappedUnitDirections := ⟨hGate.1,angleDirection_unit hXt.1.2 θ⟩
    have hPass : H t y' < Q t+(s t)^2*t^2 := hGate.2
    have hThreshold : Q t+(s t)^2*t^2 < Q t+α*t^2 := by
      have h := mul_lt_mul_of_pos_right hSmall (sq_pos_of_pos htt)
      linarith only [h]
    have hClose := hNear y' hy' (hPass.trans hThreshold)
    have hz' : scaledDepth t y'.1 = z := scaledDepth_of_restored htt.ne' z
    have hzOrd : z.1 ≤ z.2 := by rw [← hz']; exact scaledDepth_feasible htt hy'.1
    have ha : (H t y'-Q t)/t^2 < (s t)^2 := (div_lt_iff₀ (sq_pos_of_pos htt)).2 (by linarith only [hPass])
    have hμ' : 0 ≤ (movingGradient rho ((t,w t),x t)).2 := by simpa only [hxEq] using hμ
    have hEst := hClose.2
    change |(H t y'-Q t)/t^2 -
        ((movingGradient rho ((t,w t),scaledDepth t y.1)).2*((scaledDepth t y'.1).2-(scaledDepth t y'.1).1)+
          5*A*((scaledDepth t y'.1).1-(scaledDepth t y.1).1)^2+
          D*((scaledDepth t y'.1).2-(scaledDepth t y.1).2)^2+G*(directionDet y.2 y'.2/t)^2)| ≤
      η*(((scaledDepth t y'.1).1-(scaledDepth t y.1).1)^2+
         ((scaledDepth t y'.1).2-(scaledDepth t y.1).2)^2+(directionDet y.2 y'.2/t)^2) at hEst
    have hX : z.1-(x t).1 = s t*v.1 := by change s t*v.1+(x t).1-(x t).1 = _; ring
    have hY : z.2-(x t).2 = s t*v.2 := by change s t*v.2+(x t).2-(x t).2 = _; ring
    rw [hz',hxEq,hX,hY] at hEst
    exact normalized_depth_radius hη hSt
      (local_depth_budget hη₁ hη₂ hη₃ hμ' (sub_nonneg.mpr hzOrd) hEst ha)
  rcases hb with ⟨h,_⟩ | ⟨h,_⟩
  · exact hClose _ h.2
  · exact hClose _ h.2

private theorem variable_slices_bounded
    {rho k R : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hRho : rho ∈ Ioo 0 1) (hk : 0 < k) (hR : 0 < R)
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    {G : ℝ} (hG : 0 < G) (hGdef : G = jointSeparation rho (0,k,k)) :
    let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
    let E (t : ℝ) := branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t
    (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p b, (s t • p+x t,b) ∈ E t → ‖p‖ < R) →
    ∃ C ≥ 0, ∀ᶠ t in 𝓝[>] (0:ℝ), MeasurableSet (E t) ∧
      ∀ p : ℝ × ℝ, let S := (volume : Measure ℝ) (Prod.mk (s t • p+x t) ⁻¹' E t)
        S < ⊤ ∧ ‖S.toReal/(t*s t)‖ ≤ (Metric.ball 0 R).indicator (fun _ => C) p := by
  intro dir E hSupport
  let K := 2*radialCoefficient rho rho 1*k
  let B := (1+|K|)*R
  let C := 16*B/G
  have hC : 0 ≤ C := by dsimp [C,B]; positivity
  refine ⟨C,hC,?_⟩
  let F := 𝓝[>] (0:ℝ)
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds hw
  obtain ⟨hSep,hG0⟩ := cap_rotation_separation_limit hRho hk
  have hNearSep := hSep.eventually (Ioi_mem_nhds (show G/2 <
      capRotationSeparation rho (0,k,(k,k),(k,k)) by rw [hG0,← hGdef]; exact half_lt_self hG))
  obtain ⟨R₀,hR₀,hSepBox⟩ := Metric.eventually_nhds_iff_ball.mp hNearSep
  obtain ⟨R₁,hR₁,hGeoBox⟩ := Metric.eventually_nhds_iff_ball.mp (variable_depth_geometry hRho hk)
  let δ := min R₀ R₁
  have hδ : 0 < δ := lt_min hR₀ hR₁
  filter_upwards [hPos,hS,hX,hSupport,hPath.eventually (capAt_admissible hRho),
    hw.eventually (Metric.ball_mem_nhds k hδ),
    uniform_centered_depth_neighborhood hx hs hR.le hδ,
    variable_centered_mix_error hRoot hRho hk hR.le hx hw hs hS zero_lt_one] with
    t ht hs hX hSupport hCap hW hBall hMix
  let gate := contactSamples (contactHessian rho (t,w t)) (dir t) (contactInfimum rho (t,w t)+(s t)^2*t^2)
  have hGate : MeasurableSet gate := contactSamples_measurable rho _ (t,w t) (dir t)
    ⟨hCap.1.1.le,hCap.1.2.le⟩
  have hPlus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.arcsin (t*b) by fun_prop) hGate
  have hMinus := measure_branch_gate t
    (show Measurable fun b : ℝ => Real.pi-Real.arcsin (t*b) by fun_prop) hGate
  refine ⟨(hPlus.diff hMinus).union (hMinus.diff hPlus),?_⟩
  intro p S
  let z := s t • p+x t
  let U := Metric.ball (0:ℝ × ℝ) R
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp]
    by_cases hOrd : z.1 ≤ z.2
    · have hp' : ‖p‖ ≤ R := by simpa only [dist_zero_right] using (Metric.mem_ball.mp hp).le
      obtain ⟨hRef,hSample⟩ := hBall p hp'
      have hLift (y : ℝ × ℝ) (h : (t,x t,y) ∈ Metric.ball ((0,(k,k),(k,k)) : MixedParam) δ) :
          (t,w t,x t,y) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) δ := by
        rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff] at h
        rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
        exact max_lt h.1 (max_lt (Metric.mem_ball.mp hW) h.2)
      have hChartBall := hLift z hSample
      have hZGeo (y : ℝ × ℝ) (hy : (t,w t,x t,y) ∈ Metric.ball ((0,k,(k,k),(k,k)) : CapRotation) δ) :
          0 < y.1 ∧ t*(y.1+y.2) < 1 ∧ 0 < capSep rho (t,w t,y) := by
        rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,max_lt_iff] at hy
        apply hGeoBox (t,w t,y)
        rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
        exact (max_lt hy.1 (max_lt hy.2.1 hy.2.2.2)).trans_le (min_le_right _ _)
      have hxg := hZGeo (x t) (hLift _ hRef)
      have hzg := hZGeo z hChartBall
      have hzFeas := depthTriangle_of_scaled ht hzg.1 hOrd hzg.2.1
      have hFormula := raw_slice_matches_quadratic (ε := (s t)^2) hRho hRoot ht
        hCap.1 hCap.2 hxg.1 hzg.1 hX.1.1 hzFeas hxg.2.2 hzg.2.2
      dsimp only at hFormula
      rw [hX.2] at hFormula
      change Prod.mk z ⁻¹' E t = _ at hFormula
      have hSepBound := hSepBox _ (Metric.ball_subset_ball (min_le_left _ _) hChartBall)
      have hMixed := hMix p hp'
      have hMBound : |scaledRotatedMixed rho (w t) (t,x t,z)| ≤ B*s t := by
        have hKey : |scaledRotatedMixed rho (w t) (t,x t,z)/s t| ≤ B := by
          have h := abs_add_le (scaledRotatedMixed rho (w t) (t,x t,z)/s t-K*p.2) (K*p.2)
          rw [sub_add_cancel] at h
          refine h.trans ?_
          rw [abs_mul]
          have hq₂ : |p.2| ≤ ‖p‖ := norm_snd_le p
          have hMixed' : |scaledRotatedMixed rho (w t) (t,x t,z)/s t-K*p.2| ≤ ‖p‖ := by
            simpa only [K,one_mul] using hMixed
          have h := add_le_add hMixed' (mul_le_mul_of_nonneg_left hq₂ (abs_nonneg K))
          exact h.trans (by
            dsimp [B]
            rw [add_mul,one_mul]
            exact add_le_add hp' (mul_le_mul_of_nonneg_left hp' (abs_nonneg _)))
        rw [abs_div,abs_of_pos hs] at hKey
        exact (div_le_iff₀ hs).mp hKey
      change ((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)) < ⊤ ∧
        ‖((volume : Measure ℝ) (Prod.mk z ⁻¹' E t)).toReal/(t*s t)‖ ≤ C
      rw [hFormula]
      obtain ⟨hFin,hBound⟩ := normalized_slice_uniform_bound ht hs hG hSepBound.le hMBound
      refine ⟨hFin,?_⟩
      rwa [Real.norm_eq_abs,abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (mul_nonneg ht.le hs.le))]
    · have hEmpty := infeasible_depth_slice_empty (rho := rho) (k := w t) (d := dir t)
        (ε := (s t)^2) (z := z) ht (fun h => hOrd h.2)
      change Prod.mk z ⁻¹' E t = ∅ at hEmpty
      simp [S,z,hEmpty,hC]
  · rw [indicator_of_notMem hp]
    have hEmpty : Prod.mk z ⁻¹' E t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hp (Metric.mem_ball.mpr (by simpa only [dist_zero_right] using hSupport p b hb))
    simp [S,z,hEmpty]



private theorem finite_contact_geometry {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ} {L : ℝ}, Tendsto w F (𝓝 k) →
        (∀ᶠ t in F, 0 < s t) → Tendsto (fun t => (w t-W t)/s t) F (𝓝 L) →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => (1-(y t).1.2)/(t*s t)) F (𝓝 (max 0 L)) ∧
          Tendsto (fun t => (movingGradient rho ((t,w t),scaledDepth t (y t).1)).2/s t)
            F (𝓝 ((2*H*D/(H+D))*max 0 (-L))) ∧
          (∀ᶠ t in F, let x := scaledDepth t (y t).1
            (movingGradient rho ((t,w t),x)).2*(x.1-x.2) = 0) := by
  intro H D k F
  obtain ⟨W,_,_,hW0,hWD,hContact,hMul⟩ := moving_cap_contact_multiplier hRoot
  obtain ⟨U,hU0,hUD,_,hSetback,_⟩ := moving_cap_contact_deficit hRoot
  have hCut : ∀ᶠ p in 𝓝 (0,k), 0 < p.1 → (p.2 ≤ U p.1 ↔ p.2 ≤ W p.1) := by
    have hHalf : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
    filter_upwards [hContact,hSetback (1/2) hHalf] with p hContact hSetback
    intro ht
    obtain ⟨y,hy,hValue,hChar⟩ := hContact ht
    obtain ⟨hLo,hHi⟩ := hSetback ht y hy hValue
    rw [← (hChar y hy hValue).2]
    constructor
    · intro h
      rw [max_eq_left (sub_nonpos.mpr h),mul_zero] at hHi
      have hCap := hy.1.2.2
      linarith only [hHi,hCap]
    · intro h
      have hPart : max 0 (p.2-U p.1) ≤ 0 := by
        rw [h,sub_self] at hLo
        exact nonpos_of_mul_nonpos_right hLo (mul_pos (by norm_num) ht)
      exact sub_nonpos.mp ((le_max_right _ _).trans hPart)
  change U 0 = k at hU0
  change W 0 = k at hW0
  have hEq := nearby_lower_cuts_eq
    (hU0 ▸ hUD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hW0 ▸ hWD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hCut
  refine ⟨W,hW0,hWD,hContact,?_⟩
  intro w s L hw hs hRate y hy
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds hw
  have part {g : ℝ → ℝ} {a : ℝ} (hg : Tendsto (fun t => g t/s t) F (𝓝 a)) :
      Tendsto (fun t => max 0 (g t)/s t) F (𝓝 (max 0 a)) := by
    apply ((tendsto_const_nhds (x := (0:ℝ))).max hg).congr'
    filter_upwards [hs] with t ht
    simpa only [zero_div] using (max_div_div_right ht.le 0 (g t))
  refine ⟨?_,?_,?_⟩
  · apply tendsto_of_relative_error (part hRate)
    intro ε hε
    filter_upwards [hPos,hs,hy,hEq,hPath.eventually (hSetback ε hε)]
      with t ht hs hy hEq hSetback
    obtain ⟨hLo,hHi⟩ := hSetback ht (y t) hy.1 hy.2
    change U t = W t at hEq
    rw [hEq] at hLo hHi
    have hScale (c r : ℝ) : c*t*r/(t*s t) = c*(r/s t) := by
      field_simp [ht.ne']
    have hLo := div_le_div_of_nonneg_right hLo (mul_nonneg ht.le hs.le)
    have hHi := div_le_div_of_nonneg_right hHi (mul_nonneg ht.le hs.le)
    rw [hScale] at hLo hHi
    exact ⟨hLo,hHi⟩
  · obtain ⟨_,hA,_,hD,_,_⟩ := moving_stationary_branch (k := k) hRoot rfl
    have hH : 0 < H := by dsimp [H]; positivity
    change 0 < D at hD
    let c := 2*H*D/(H+D)
    have hc : 0 < c := by dsimp [c]; positivity
    have hNeg : Tendsto (fun t => (W t-w t)/s t) F (𝓝 (-L)) := by
      simpa only [← neg_div,neg_sub] using hRate.neg
    apply tendsto_of_relative_error ((part hNeg).const_mul c)
    intro ε hε
    filter_upwards [hPos,hs,hy,hPath.eventually (hMul (ε*c) (mul_pos hε.1 hc))]
      with t ht hs hy hMul
    have hErr := (abs_le.mp (hMul ht (y t) hy.1 hy.2).2.2.2.1)
    let r := max 0 (W t-w t)
    let μ := (movingGradient rho ((t,w t),scaledDepth t (y t).1)).2
    change -(ε*c*r) ≤ μ-c*r ∧ μ-c*r ≤ ε*c*r at hErr
    have hLo : (1-ε)*(c*r) ≤ μ := by
      nlinarith only [hErr.1]
    have hHi : μ ≤ (1+ε)*(c*r) := by
      nlinarith only [hErr.2]
    simpa only [mul_div_assoc] using
      And.intro (div_le_div_of_nonneg_right hLo hs.le) (div_le_div_of_nonneg_right hHi hs.le)

  · filter_upwards [hPos,hy,hPath.eventually (hMul 1 zero_lt_one)] with t ht hy hMul
    exact (hMul ht (y t) hy.1 hy.2).2.1

open private centered_order_finite normalized_volume_converges from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchJointLimit

private theorem tilted_energy_level_null {H D m : ℝ} (hD : D ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {p | H*p.1^2+D*p.2^2+m*(p.2-p.1) = 1} = 0 := by
  let level : Set (ℝ × ℝ) := {p | H*p.1^2+D*p.2^2+m*(p.2-p.1) = 1}
  have hLevel : MeasurableSet level := measurableSet_eq_fun (by fun_prop) measurable_const
  change (volume.prod volume) level = 0
  apply Measure.measure_prod_null_of_ae_null hLevel
  exact Eventually.of_forall fun u => by
    let c := m/(2*D)
    let R := (1-H*u^2+m*u)/D+c^2
    have hSub : Prod.mk u ⁻¹' level ⊆ {√R-c, -√R-c} := by
      intro v hv
      change H*u^2+D*v^2+m*(v-u) = 1 at hv
      have hSquare : (v+c)^2 = R := by
        dsimp [R,c]
        field_simp [hD]
        linear_combination 4*D*hv
      have hRoots : (v+c)^2 = (√R)^2 := by
        rw [Real.sq_sqrt (hSquare ▸ sq_nonneg (v+c)),hSquare]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hRoots with h | h
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (Set.mem_singleton_iff.mpr (by linarith only [h]))
    exact measure_mono_null hSub ((Set.finite_singleton _).insert _ |>.measure_zero volume)

private theorem finite_even_margin_limit {s μ energy : ℝ → ℝ} {H D m u v : ℝ}
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hMu : Tendsto (fun t => μ t/s t) (𝓝[>] (0:ℝ)) (𝓝 m))
    (hQuadratic : ∀ η > 0, ∀ᶠ t in 𝓝[>] (0:ℝ),
      |energy t - (H*(s t*u)^2+D*(s t*v)^2+μ t*(s t*(v-u)))| ≤
        η*((s t*u)^2+(s t*v)^2)) :
    Tendsto (fun t => ((s t)^2-energy t)/(s t)^2) (𝓝[>] (0:ℝ))
      (𝓝 (1-(H*u^2+D*v^2+m*(v-u)))) := by
  let F := 𝓝[>] (0:ℝ)
  let model (t : ℝ) := H*u^2+D*v^2+(μ t/s t)*(v-u)
  have hModel : Tendsto model F (𝓝 (H*u^2+D*v^2+m*(v-u))) :=
    tendsto_const_nhds.add (hMu.mul_const (v-u))
  have hErr : Tendsto (fun t => energy t/(s t)^2-model t) F (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let B := 1+u^2+v^2
    have hB : 0 < B := by dsimp [B]; positivity
    let η := δ/B
    have hη : 0 < η := div_pos hδ hB
    filter_upwards [hQuadratic η hη,hS] with t hEst hs
    have heq : energy t/(s t)^2-model t =
        (energy t-(H*(s t*u)^2+D*(s t*v)^2+μ t*(s t*(v-u))))/(s t)^2 := by
      dsimp [model]
      field_simp [hs.ne']
    rw [Real.dist_eq,sub_zero,heq,abs_div,abs_of_pos (sq_pos_of_pos hs)]
    apply (div_lt_iff₀ (sq_pos_of_pos hs)).2
    apply hEst.trans_lt
    calc
      η*((s t*u)^2+(s t*v)^2) = (η*(u^2+v^2))*(s t)^2 := by ring
      _ < (η*B)*(s t)^2 := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (by dsimp [B]; linarith) hη) (sq_pos_of_pos hs)
      _ = δ*(s t)^2 := by rw [div_mul_cancel₀ δ hB.ne']
  have hEnergy := hErr.add hModel
  simp only [sub_add_cancel,zero_add] at hEnergy
  apply (tendsto_const_nhds.sub hEnergy).congr'
  filter_upwards [hS] with t ht
  rw [sub_div,div_self (pow_ne_zero 2 ht.ne')]

private theorem finite_slice_limit {rho k m : ℝ}
    (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹))
    {w : ℝ → ℝ} (hw : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 k))
    {x : ℝ → ℝ × ℝ} (hx : Tendsto x (𝓝[>] (0:ℝ)) (𝓝 (k,k)))
    (hX : ∀ᶠ t in 𝓝[>] (0:ℝ),
      let dir := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
      (depths (t,x t),dir) ∈ cappedUnitDirections ∧
        contactHessian rho (t,w t) (depths (t,x t),dir) = contactInfimum rho (t,w t))
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 0))
    (hS : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < s t)
    (hMu : Tendsto (fun t => (movingGradient rho ((t,w t),x t)).2/s t)
      (𝓝[>] (0:ℝ)) (𝓝 m))
    (hComp : ∀ᶠ t in 𝓝[>] (0:ℝ),
      (movingGradient rho ((t,w t),x t)).2*((x t).1-(x t).2) = 0)
    (p : ℝ × ℝ) (hOrd : ∀ᶠ t in 𝓝[>] (0:ℝ), (s t • p+x t).1 ≤ (s t • p+x t).2) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let G := jointSeparation rho (0,k,k)
    let energy := H*p.1^2+D*p.2^2+m*(p.2-p.1)
    let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
    let E (t : ℝ) := branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t
    energy ≠ 1 →
      Tendsto (fun t => ((volume : Measure ℝ) (Prod.mk (s t • p+x t) ⁻¹' E t)).toReal/(t*s t))
        (𝓝[>] (0:ℝ)) (𝓝 (if energy < 1 then (8*D*k/G)*|p.2| else 0)) := by
  intro H D G energy dir E hLevel
  let F := 𝓝[>] (0:ℝ)
  let z (t : ℝ) := s t • p+x t
  let excess (t : ℝ) := normalizedReferenceExcess rho (w t) (t,x t,z t)
  let margin (t : ℝ) := (s t)^2-excess t
  let sep (t : ℝ) := rotatedSeparation rho (w t) (t,x t,z t)
  let mix (t : ℝ) := scaledRotatedMixed rho (w t) (t,x t,z t)
  let μ (t : ℝ) := (movingGradient rho ((t,w t),x t)).2
  obtain ⟨hRho,_,_,hD,hkPos,_⟩ := moving_stationary_branch (k := k) hRoot hk
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hkPos.ne'
    simpa [G,movingCap] using hP
  have hK : 0 ≤ 2*D*k := by change 0 < D at hD; positivity
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hz : Tendsto z F (𝓝 (k,k)) := by
    simpa only [z,zero_smul,zero_add] using (hs.smul_const p).add hx
  have hPath := ht.prodMk_nhds hw
  have hSlice : ∀ᶠ t in F, Prod.mk (z t) ⁻¹' E t = quadraticSliceDisagreement (margin t) (sep t) (mix t) t := by
    have hXGeo := (ht.prodMk_nhds (hw.prodMk_nhds hx)).eventually (variable_depth_geometry hRho hkPos)
    have hZGeo := (ht.prodMk_nhds (hw.prodMk_nhds hz)).eventually (variable_depth_geometry hRho hkPos)
    filter_upwards [hX,hOrd,hPos,hPath.eventually (capAt_admissible hRho),hXGeo,hZGeo]
      with t hXt hOrd ht hCap hxg hzg
    have hzFeas := depthTriangle_of_scaled ht hzg.1 hOrd hzg.2.1
    have h := raw_slice_matches_quadratic (ε := (s t)^2) hRho hRoot ht hCap.1 hCap.2
      hxg.1 hzg.1 hXt.1.1 hzFeas hxg.2.2 hzg.2.2
    dsimp only at h
    rw [hXt.2] at h
    exact h
  have hMargin : Tendsto (fun t => margin t/(s t)^2) F (𝓝 (1-energy)) := by
    apply finite_even_margin_limit (μ := μ) hS hMu
    intro η hη
    obtain ⟨R,hR,hEst⟩ := variable_even_excess_estimate hRoot hk hx hw hX η hη
    filter_upwards [hEst,hOrd,hComp,hz.eventually (Metric.ball_mem_nhds (k,k) hR)] with t hEst hOrd hComp hZ
    have hh := hEst (z t) hZ hOrd
    have hFirst : (z t).1-(x t).1 = s t*p.1 := by
      change s t*p.1+(x t).1-(x t).1 = _
      ring
    have hSecond : (z t).2-(x t).2 = s t*p.2 := by
      change s t*p.2+(x t).2-(x t).2 = _
      ring
    have hLinear : μ t*((z t).2-(z t).1) = μ t*(s t*(p.2-p.1)) := by
      change μ t*((s t*p.2+(x t).2)-(s t*p.1+(x t).1)) = _
      change μ t*((x t).1-(x t).2) = 0 at hComp
      linarith only [show μ t*((s t*p.2+(x t).2)-(s t*p.1+(x t).1)) =
        μ t*(s t*(p.2-p.1))-μ t*((x t).1-(x t).2) by ring,hComp]
    dsimp only at hh
    change |excess t-(μ t*((z t).2-(z t).1)+H*((z t).1-(x t).1)^2+
      D*((z t).2-(x t).2)^2)| ≤ _ at hh
    rw [hFirst,hSecond,hLinear] at hh
    simpa only [add_assoc,add_comm,add_left_comm] using hh
  have hSep : Tendsto sep F (𝓝 G) := by
    obtain ⟨hCont,hVal⟩ := cap_rotation_separation_limit hRho hkPos
    have hLimit := hCont.tendsto.comp (ht.prodMk_nhds (hw.prodMk_nhds (hx.prodMk_nhds hz)))
    rw [hVal] at hLimit
    exact hLimit
  have hMix : Tendsto (fun t => mix t/s t) F (𝓝 ((2*D*k)*p.2)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let η := ε/(‖p‖+1)
    have hη : 0 < η := div_pos hε (by positivity)
    filter_upwards [variable_centered_mix_error hRoot hRho hkPos (norm_nonneg p) hx hw hs hS hη]
      with t hEst
    rw [Real.dist_eq]
    exact (hEst p le_rfl).trans_lt (calc
      η*‖p‖ < η*(‖p‖+1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
      _ = ε := div_mul_cancel₀ _ (by positivity))
  have h := tendsto_shrinking_disagreement_slice hMargin hSep hMix hs hS (sub_ne_zero.mpr hLevel.symm) hG
  have hValue : (if 0 < 1-energy then 4*|(2*D*k)*p.2|/G else 0) =
      (if energy < 1 then (8*D*k/G)*|p.2| else 0) := by
    simp only [sub_pos,abs_mul,abs_of_nonneg hK]
    split <;> ring
  rw [hValue] at h
  apply h.congr'
  filter_upwards [hSlice] with t hSlice
  rw [hSlice]

/-- Finite relative offsets give a tilted, cut quadratic density in the signed angular chart. -/
theorem finite_relative_branch_limit
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let D := radialCoefficient rho rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ} {L : ℝ}, Tendsto w F (𝓝 k) → Tendsto s F (𝓝 0) →
        (∀ᶠ t in F, 0 < s t) → Tendsto (fun t => (w t-W t)/s t) F (𝓝 L) →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => (volume (branchDisagreementEvent rho (w t) ((s t)^2)
            (y t).2 t)).toReal/(t*(s t)^3)) F
            (𝓝 ((8*D*k/G)*∫ p : ℝ × ℝ, if p.1-p.2 ≤ max 0 L ∧
              H*p.1^2+D*p.2^2+(2*H*D/(H+D))*max 0 (-L)*(p.2-p.1) < 1 then |p.2| else 0)) := by
  intro H D k G F
  obtain ⟨W,hW0,hWD,hContact,hRateGeometry⟩ := finite_contact_geometry hRoot
  refine ⟨W,hW0,hWD,hContact,?_⟩
  intro w s L hw hs hS hRate y hy
  obtain ⟨hRho,_,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < D at hD
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  obtain ⟨x,hx,hX⟩ := variable_chosen_contact_reference (k := k) hRoot rfl hw
  let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
  let sample (t : ℝ) := (depths (t,x t),dir t)
  let E (t : ℝ) := branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t
  let m := (2*H*D/(H+D))*max 0 (-L)
  let energy (p : ℝ × ℝ) := H*p.1^2+D*p.2^2+m*(p.2-p.1)
  let density (p : ℝ × ℝ) := if p.1-p.2 ≤ max 0 L ∧ energy p < 1 then |p.2| else 0
  let C₀ := 8*D*k/G
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨hSetback,hMul,hComplement⟩ := hRateGeometry hw hS hRate (y := sample) hX
  have hCut : Tendsto (fun t => ((x t).2-(x t).1)/s t) F (𝓝 (max 0 L)) := by
    apply hSetback.congr'
    filter_upwards [hPos] with t ht
    dsimp [sample,depths]
    field_simp [ht.ne']
    ring
  have hMu : Tendsto (fun t => (movingGradient rho ((t,w t),x t)).2/s t) F (𝓝 m) := by
    apply hMul.congr'
    filter_upwards [hPos] with t ht
    dsimp only [sample]
    rw [scaled_depth_of_depths ht.ne']
  have hComp : ∀ᶠ t in F, (movingGradient rho ((t,w t),x t)).2*((x t).1-(x t).2) = 0 := by
    filter_upwards [hPos,hComplement] with t ht h
    simpa only [sample,scaled_depth_of_depths ht.ne'] using h
  obtain ⟨R,hR,hSupport⟩ := variable_scaled_depth_support hRoot (k := k) rfl hw hX hs hS
  obtain ⟨C,_,hBound⟩ := variable_slices_bounded hRoot hRho hk hR hw hx hX hs hS hG rfl hSupport
  have hMeas : ∀ᶠ t in F, MeasurableSet (E t) := hBound.mono fun _ h => h.1
  have hFinite : ∀ᶠ t in F, ∀ᵐ z : ℝ × ℝ ∂volume,
      (volume : Measure ℝ) (Prod.mk z ⁻¹' E t) < ⊤ := by
    filter_upwards [hBound,hS] with t hBound hS
    exact Eventually.of_forall fun z => by
      let p := (s t)⁻¹ • (z-x t)
      have h := (hBound.2 p).1
      have hEq : s t • p+x t = z := by
        dsimp only [p]
        rw [smul_smul,mul_inv_cancel₀ hS.ne',one_smul,sub_add_cancel]
      rwa [hEq] at h
  have hLimit : Tendsto (fun t => (volume (E t)).toReal/(t*(s t)^3)) F
      (𝓝 (C₀*∫ p, density p)) := by
    rw [← integral_const_mul]
    apply normalized_volume_converges Metric.isOpen_ball.measurableSet measure_ball_ne_top hMeas hS hFinite
      (hBound.mono fun _ h p => (h.2 p).2)
    have hLevels : ∀ᵐ p : ℝ × ℝ ∂volume, energy p ≠ 1 := by
      rw [ae_iff]
      simpa only [ne_eq,not_not,energy] using tilted_energy_level_null (H := H) (m := m) hD.ne'
    filter_upwards [centered_order_finite hS hCut,hLevels] with p hOrder hEnergy
    by_cases hp : p.1-p.2 ≤ max 0 L
    · have hFeas := hOrder.mono fun _ h => h.mpr hp
      have h := finite_slice_limit hRoot rfl hw hx hX hs hS hMu hComp p hFeas hEnergy
      have hVal : (if energy p<1 then C₀*|p.2| else 0) = C₀*density p := by
        change _ = C₀*(if p.1-p.2 ≤ max 0 L ∧ energy p<1 then |p.2| else 0)
        by_cases he : energy p<1 <;> simp only [hp,he,true_and,ite_true,ite_false,mul_zero]
      change Tendsto _ F (𝓝 (if energy p<1 then C₀*|p.2| else 0)) at h
      rwa [hVal] at h
    · have hVal : C₀*density p = 0 := by
        have hNot : ¬ (p.1-p.2 ≤ max 0 L ∧ energy p < 1) := fun h => hp h.1
        simp only [density,ite_eq_right hNot,mul_zero]
      rw [hVal]
      apply tendsto_const_nhds.congr'
      filter_upwards [hPos,hOrder] with t ht hOrder
      have hEmpty : Prod.mk (s t • p+x t) ⁻¹' E t = ∅ :=
        infeasible_depth_slice_empty ht (fun h => hp (hOrder.mp h.2))
      simp [hEmpty]
  apply hLimit.congr'
  filter_upwards [hPos,hX,hy,(ht.prodMk_nhds hw).eventually
    (moving_cap_contact_observation_independent hRoot)] with t ht hX hy hInv
  obtain ⟨_,hAxis,_⟩ := hInv ht (sample t) hX.1 hX.2 (y t) hy.1 hy.2
  have hEvent : E t = branchDisagreementEvent rho (w t) ((s t)^2) (y t).2 t := by
    change branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t = _
    change (y t).2 = dir t ∨ (y t).2 = -(dir t) at hAxis
    rcases hAxis with h | h
    · rw [h]
    · rw [h]
      have hGate := contactSamples_neg (normalizeCost 1 0 (t^5) (capAt rho (t,w t)))
        (dir t) (contactInfimum rho (t,w t)+(s t)^2*t^2)
      change contactSamples (contactHessian rho (t,w t)) (-(dir t)) _ =
        contactSamples (contactHessian rho (t,w t)) (dir t) _ at hGate
      unfold branchDisagreementEvent
      dsimp only
      rw [hGate]
  rw [hEvent]


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchFiniteLimit
