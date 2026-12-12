import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Pointwise
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source registrations for the moving-cap Hessian estimates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Pointwise

open Set Filter Topology LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit FixedCapWeakGap MovingCapWeakGap
open PureAnchorCurvatureLimit

private abbrev hessianSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ × ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) (fun _ => ℝ)

private noncomputable def actualHessian : Realization hessianSignature :=
  realize hessianSignature (fun _ _ input =>
    lineHessian (normalizeCost 1 input.1 input.2.1 input.2.2.1) input.2.2.2.1 input.2.2.2.2)
    (fun e => nomatch e)

private noncomputable def subbaselineHessian : Realization hessianSignature :=
  realize hessianSignature (fun _ _ input => diagonalCurvature input.2.2.1 1 - 1)
    (fun e => nomatch e)

private noncomputable def hessianArena : Arena where
  signature := hessianSignature
  Law model :=
    let hessian := model.readout () ()
    ∀ {rho clippedOffset : ℝ}, rho ∈ Ioo 0 1 → anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    Tendsto (fun t : ℝ => max 0 (-((1-rho/cap t)/t))) (𝓝[>] 0) (𝓝 clippedOffset) →
    ∀ {p : ℝ → (ℝ × ℝ) × (ℝ × ℝ)}, (∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections) →
    Tendsto (fun t => ((p t).1,(p t).2.1+(p t).2.2)) (𝓝[>] 0) (𝓝 (((1 : ℝ), 1),0)) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    let A := anchorScaleCoefficient rho 1
    let b := leadingGap rho 1
    let D := radialScaleCoefficient rho 1
    let W (t : ℝ) := (1-rho/cap t)/t
    let y (t : ℝ) := capGap (p t)/t
    let r (t : ℝ) := (1-capMean (p t))/t
    ∃ B D' C : ℝ → ℝ,
      Tendsto B (𝓝[>] 0) (𝓝 b) ∧ Tendsto D' (𝓝[>] 0) (𝓝 D) ∧
      Tendsto C (𝓝[>] 0) (𝓝 (D*clippedOffset^2)) ∧
      (∀ᶠ t in 𝓝[>] 0, 0 < y t ∧ y t ≤ r t) ∧
      ∀ K < A, ∀ᶠ t in 𝓝[>] 0,
        K*(y t)^2+B t/(y t)^3+D' t*(r t-W t)^2-C t ≤
          (hessian (t^5*share t,t^5*(1-share t),cap t,p t) - capBaseline rho (cap t))/t^2

private theorem subbaseline_rejected : ¬ hessianArena.Law subbaselineHessian := by
  intro law
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  let d : ℝ := Real.sqrt 2 / 2
  let p (t : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) := ((1-2*t,1),(d,-d))
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDepth : Tendsto (fun t : ℝ => 1-2*t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (hT.const_mul 2).const_sub 1
  have hPos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hp : ∀ᶠ t in 𝓝[>] 0, p t ∈ cappedUnitDirections := by
    filter_upwards [hPos,hDepth.eventually (Ioi_mem_nhds zero_lt_one)] with t ht hu
    refine ⟨⟨hu,by change 1-2*t < 1; linarith only [show 0 < t from ht],le_rfl⟩,?_⟩
    change d^2 + (-d)^2 = 1
    have hSq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [d]
    nlinarith only [hSq]
  have hLoc : Tendsto (fun t => ((p t).1,(p t).2.1+(p t).2.2))
      (𝓝[>] 0) (𝓝 (((1 : ℝ),1),0)) := by
    simpa [p] using
      (hDepth.prodMk_nhds tendsto_const_nhds).prodMk_nhds (tendsto_const_nhds (x := (0 : ℝ)))
  have hClipped : Tendsto (fun t : ℝ => max 0 (-((1-rho/rho)/t))) (𝓝[>] 0) (𝓝 0) := by
    simp [hr.1.ne']
  obtain ⟨B,R,C,hB,hR,hC,_,hLower⟩ := law hr hRoot (cap := fun _ => rho) tendsto_const_nhds
    hClipped hp hLoc (share := fun _ => 0) (.of_forall fun _ => ⟨le_rfl,zero_le_one⟩)
  have hb := leadingGap_pos zero_lt_one (by simpa using hr.2)
  have hD : 0 < radialScaleCoefficient rho 1 := by
    have hn : 0 < 76-106*rho+72*rho^2 := by nlinarith only [sq_nonneg (rho-53/72)]
    simpa [radialScaleCoefficient] using
      (div_pos (mul_pos hr.1 hn) (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hr.2) 2)))
  have hSum : Tendsto (fun t => B t+R t-C t) (𝓝[>] 0)
      (𝓝 (leadingGap rho 1+radialScaleCoefficient rho 1)) := by
    simpa using (hB.add hR).sub hC
  have hPositive := hSum.eventually (Ioi_mem_nhds (add_pos hb hD))
  have hA := anchorScaleCoefficient_pos zero_lt_one (by simpa using hr.2)
  have impossible : ∀ᶠ _ : ℝ in 𝓝[>] 0, False := by
    filter_upwards [hPos,hPositive,hLower 0 hA] with t ht hSumPos hLe
    have ht' : 0 < t := ht
    have hy : capGap (p t)/t = 1 := by
      rw [show capGap (p t) = t by unfold capGap halfGap p; ring, div_self ht'.ne']
    have hrad : (1-capMean (p t))/t = 1 := by
      rw [show 1-capMean (p t) = t by unfold capMean p; ring, div_self ht'.ne']
    have hBase : capBaseline rho rho = diagonalCurvature rho 1 := by simp [capBaseline, hr.1.ne']
    have hBound : B t+R t-C t ≤ -1/t^2 := by
      simpa [subbaselineHessian, realize, hy, hrad, hBase, hr.1.ne'] using hLe
    exact (not_le_of_gt hSumPos)
      (hBound.trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg t)))
  exact (inferInstance : NeBot (𝓝[>] (0 : ℝ))).ne (eventually_false_iff_eq_bot.mp impossible)

private theorem hessian_dependence : ObservationalDependence hessianSignature actualHessian := by
  intro i
  cases i
  refine ⟨(), (0,0,0,((1/4,1),(1,0))), (0,0,0,((1/2,1),(1,0))), ?_⟩
  have h₁ : ((1/4,1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  have h₂ : ((1/2,1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  change lineHessian (normalizeCost 1 0 0 0) (1/4,1) (1,0) ≠
    lineHessian (normalizeCost 1 0 0 0) (1/2,1) (1,0)
  rw [← limitingHessian_eq h₁, ← limitingHessian_eq h₂,
    anchorHessian_formula (by norm_num) (by norm_num),
    anchorHessian_formula (by norm_num) (by norm_num)]
  norm_num [anchorRayleigh]

noncomputable def hessianFamily :
    Registration hessianArena (type_of% @pointwise_lower_of_clipped_offset_limit) where
  actual := actualHessian
  bridge := Iff.rfl
  variation := ⟨@pointwise_lower_of_clipped_offset_limit, subbaselineHessian, subbaseline_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity hessianArena.Law
    actualHessian subbaselineHessian subbaseline_rejected
  dependence := hessian_dependence

set_option linter.style.longLine false in
noncomputable def hessianAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pointwise_lower_of_clipped_offset_limit) (Realization hessianSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.pointwise_lower_of_clipped_offset_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Pointwise.hessianFamily
  realizationSource := none
  generated := false
  arena := .source ⟨hessianArena⟩
  objectArena := .source ⟨hessianArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hessianArena ⟨hessianFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hessianSignature actualHessian.readout actualHessian.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Pointwise
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

universe u

private noncomputable def subcriticalBoundsArena : Arena where
  signature := hessianSignature
  Law model :=
    let hessian := model.readout () ()
    ∀ {ι : Type u} {l : Filter ι} {rho : ℝ}, rho ∈ Ioo 0 1 →
    anchorRadialNumerator rho = 0 →
    ∀ {cap eps share : ι → ℝ}, Tendsto cap l (𝓝 rho) →
    (∀ᶠ i in l, cap i ∈ Ioo 0 rho) → (∀ᶠ i in l, 0 ≤ eps i) →
    (∀ᶠ i in l, share i ∈ Icc 0 1) →
    Tendsto (fun i => diagonalCurvature (cap i) 1) l (𝓝 (diagonalCurvature rho 1)) ∧
    (∀ᶠ i in l, ∀ p ∈ cappedUnitDirections,
      diagonalCurvature (cap i) 1 ≤ hessian (0,0,cap i,p) ∧
      hessian (0,0,cap i,p) ≤ hessian (eps i*share i,eps i*(1-share i),cap i,p))

private theorem subcritical_bounds_rejected : ¬ subcriticalBoundsArena.{u}.Law subbaselineHessian := by
  intro law
  obtain ⟨rho, hBracket, hRoot, _, _, _⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 :=
    ⟨(by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1, hBracket.2.trans (by norm_num)⟩
  let cap (t : ℝ) := rho-t
  have hT : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto cap (𝓝[>] 0) (𝓝 rho) := by simpa [cap] using hT.const_sub rho
  have hCap : ∀ᶠ t in 𝓝[>] (0 : ℝ), cap t ∈ Ioo 0 rho := by
    filter_upwards [hc.eventually (Ioi_mem_nhds hr.1), self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
      with t hPos ht
    exact ⟨hPos, sub_lt_self _ ht⟩
  let l : Filter (ULift.{u} ℝ) := Filter.map ULift.up (𝓝[>] 0)
  have hc' : Tendsto (fun t : ULift.{u} ℝ => cap t.down) l (𝓝 rho) :=
    tendsto_map'_iff.2 hc
  have hCap' : ∀ᶠ t in l, cap t.down ∈ Ioo 0 rho := eventually_map.2 hCap
  have hBounds := (law hr hRoot hc' hCap' (eps := fun _ => 0) (share := fun _ => 0)
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => ⟨le_rfl, zero_le_one⟩)).2
  let p : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(1,0))
  have hp : p ∈ cappedUnitDirections := by
    norm_num [p, cappedUnitDirections, depthTriangle, euclideanSquare]
  have impossible : ∀ᶠ _t : ℝ in 𝓝[>] 0, False := (eventually_map.1 hBounds).mono fun t ht => by
    have h := (ht p hp).1
    change diagonalCurvature (cap t) 1 ≤ diagonalCurvature (cap t) 1 - 1 at h
    linarith only [h]
  exact (inferInstance : NeBot (𝓝[>] (0 : ℝ))).ne (eventually_false_iff_eq_bot.mp impossible)

noncomputable def subcriticalBoundsFamily :
    Registration subcriticalBoundsArena (type_of% @subcritical_baseline_and_hessian_bounds) where
  actual := actualHessian
  bridge := Iff.rfl
  variation :=
    ⟨@subcritical_baseline_and_hessian_bounds, subbaselineHessian, subcritical_bounds_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity subcriticalBoundsArena.Law
    actualHessian subbaselineHessian subcritical_bounds_rejected
  dependence := hessian_dependence

set_option linter.style.longLine false in
noncomputable def subcriticalBoundsAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subcritical_baseline_and_hessian_bounds) (Realization hessianSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.subcritical_baseline_and_hessian_bounds.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Pointwise.subcriticalBoundsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨subcriticalBoundsArena⟩
  objectArena := .source ⟨subcriticalBoundsArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source subcriticalBoundsArena ⟨subcriticalBoundsFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hessianSignature actualHessian.readout actualHessian.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Pointwise
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.Pointwise
