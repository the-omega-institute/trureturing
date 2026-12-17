/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchInactiveLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactBranchInactiveLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Full elliptical limit of signed-chart disagreement above the moving contact threshold. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchFiniteLimit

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
open ContactBranchJointLimit ContactBranchVariableGeometry ContactBranchFiniteLimit

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchInactiveLimit

noncomputable section

private theorem unbounded_inactive_geometry {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ}, Tendsto w F (𝓝 k) →
        (∀ᶠ t in F, 0 < s t) → Tendsto (fun t => (w t-W t)/s t) F atTop →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => (1-(y t).1.2)/(t*s t)) F atTop ∧
          (∀ᶠ t in F, (movingGradient rho ((t,w t),scaledDepth t (y t).1)).2 = 0) := by
  intro k F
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
  intro w s hw hs hRate y hy
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hPath := ht.prodMk_nhds hw
  have hInactive := hRate.eventually_gt_atTop 0
  constructor
  · apply tendsto_atTop.2
    intro R
    have hHalf : (1/2 : ℝ) ∈ Ioo (0:ℝ) 1 := by norm_num
    filter_upwards [hPos,hs,hy,hEq,hInactive,hRate.eventually_ge_atTop (2*R),
      hPath.eventually (hSetback (1/2) hHalf)] with t ht hs hy hEq hInactive hLarge hSetback
    have hPosDiff := (div_pos_iff_of_pos_right hs).mp hInactive
    obtain ⟨hLo,_⟩ := hSetback ht (y t) hy.1 hy.2
    change U t = W t at hEq
    rw [hEq,max_eq_right hPosDiff.le] at hLo
    have hOver : (1-1/2)*t*(w t-W t)/(t*s t) = (1/2)*((w t-W t)/s t) := by
      field_simp [ht.ne']
      ring
    have h := div_le_div_of_nonneg_right hLo (mul_nonneg ht.le hs.le)
    rw [hOver] at h
    exact (show R ≤ (1/2)*((w t-W t)/s t) by linarith only [hLarge]).trans h
  · filter_upwards [hPos,hs,hy,hInactive,hPath.eventually (hMul 1 zero_lt_one)]
      with t ht hs hy hInactive hMul
    have hPosDiff := (div_pos_iff_of_pos_right hs).mp hInactive
    have h := (hMul ht (y t) hy.1 hy.2).2.2.2.1
    rw [max_eq_left (by linarith only [hPosDiff] : W t-w t ≤ 0), mul_zero,mul_zero,
      sub_zero,abs_nonpos_iff] at h
    exact h


/-- A positive unbounded relative offset gives the full elliptical density in the signed angular chart. -/
theorem unbounded_inactive_branch_limit
    {rho : ℝ} (hRoot : anchorRadialNumerator rho = 0) :
    let H := 5*anchorScaleCoefficient rho 1
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5:ℝ)⁻¹)
    let G := jointSeparation rho (0,k,k)
    let F := 𝓝[>] (0:ℝ)
    ∃ W : ℝ → ℝ, W 0 = k ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ p in 𝓝 (0,k), 0 < p.1 →
        ∃ y ∈ cappedUnitDirections, contactHessian rho p y = contactInfimum rho p ∧
          ∀ z ∈ cappedUnitDirections, contactHessian rho p z = contactInfimum rho p →
            z.1 = y.1 ∧ (z.1.2 = 1 ↔ p.2 ≤ W p.1)) ∧
      ∀ {w s : ℝ → ℝ}, Tendsto w F (𝓝 k) → Tendsto s F (𝓝 0) →
        (∀ᶠ t in F, 0 < s t) → Tendsto (fun t => (w t-W t)/s t) F atTop →
        ∀ {y : ℝ → (ℝ × ℝ) × (ℝ × ℝ)},
          (∀ᶠ t in F, y t ∈ cappedUnitDirections ∧
            contactHessian rho (t,w t) (y t) = contactInfimum rho (t,w t)) →
          Tendsto (fun t => (volume (branchDisagreementEvent rho (w t) ((s t)^2)
            (y t).2 t)).toReal/(t*(s t)^3)) F
            (𝓝 (32*k/(3*G*Real.sqrt H))) := by
  intro H k G F
  let D := radialCoefficient rho rho 1
  obtain ⟨W,hW0,hWD,hContact,hRateGeometry⟩ := unbounded_inactive_geometry hRoot
  refine ⟨W,hW0,hWD,hContact,?_⟩
  intro w s hw hs hS hRate y hy
  obtain ⟨hRho,hA,_,hD,hk,_⟩ := moving_stationary_branch (k := k) hRoot rfl
  change 0 < D at hD
  have hG : 0 < G := by
    obtain ⟨_,_,hP,_⟩ := moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hP
  obtain ⟨x,hx,hX⟩ := variable_chosen_contact_reference (k := k) hRoot rfl hw
  let dir (t : ℝ) := movingJointDirection rho (capAt rho (t,w t)) (w t) (t,x t)
  let sample (t : ℝ) := (depths (t,x t),dir t)
  let E (t : ℝ) := branchDisagreementEvent rho (w t) ((s t)^2) (dir t) t
  let energy (p : ℝ × ℝ) := H*p.1^2+D*p.2^2
  let density (p : ℝ × ℝ) := if energy p < 1 then |p.2| else 0
  let C₀ := 8*D*k/G
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) F (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨hSetback,hMuZero⟩ := hRateGeometry hw hS hRate (y := sample) hX
  have hCut : Tendsto (fun t => ((x t).2-(x t).1)/s t) F atTop := by
    apply hSetback.congr'
    filter_upwards [hPos] with t ht
    dsimp [sample,depths]
    field_simp [ht.ne']
    ring
  have hMuZero : ∀ᶠ t in F, (movingGradient rho ((t,w t),x t)).2 = 0 := by
    filter_upwards [hPos,hMuZero] with t ht h
    simpa only [sample,scaled_depth_of_depths ht.ne'] using h
  have hMu : Tendsto (fun t => (movingGradient rho ((t,w t),x t)).2/s t) F (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hMuZero] with t h
    rw [h,zero_div]
  have hComp : ∀ᶠ t in F, (movingGradient rho ((t,w t),x t)).2*((x t).1-(x t).2) = 0 := by
    filter_upwards [hMuZero] with t h
    rw [h,zero_mul]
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
      simpa only [ne_eq,not_not,energy] using ellipse_boundary_null (H := H) hD
    filter_upwards [centered_order_unbounded hS hCut,hLevels] with p hOrder hEnergy
    have hFeas := hOrder.mono fun _ h => h.mpr (mem_univ p)
    have hEl : H*p.1^2+D*p.2^2+(0:ℝ)*(p.2-p.1) ≠ 1 := by
      simpa only [zero_mul, add_zero] using hEnergy
    have h := finite_slice_limit hRoot rfl hw hx hX hs hS hMu hComp p hFeas hEl
    have hVal : (if energy p < 1 then C₀*|p.2| else 0) = C₀*density p := by
      by_cases he : energy p < 1 <;> simp only [density,he,ite_true,ite_false,mul_zero]
    simp only [zero_mul,add_zero] at h
    change Tendsto _ F (𝓝 (if energy p<1 then C₀*|p.2| else 0)) at h
    rwa [hVal] at h
  have hH : 0 < H := by dsimp [H]; positivity
  have hMass : (∫ p, density p) = 4/(3*D*Real.sqrt H) :=
    (weighted_ellipse_integral hH hD).2
  have hValue : C₀*(4/(3*D*Real.sqrt H)) = 32*k/(3*G*Real.sqrt H) := by
    dsimp only [C₀]
    field_simp [hG.ne',hD.ne',(Real.sqrt_pos.2 hH).ne']
    norm_num
  rw [hMass,hValue] at hLimit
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

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchInactiveLimit
