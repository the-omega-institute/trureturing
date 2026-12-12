import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

/-! Readouts for the subcritical scale, Hessian bound, and optimal curvature. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap SubcriticalJointWeakGap WeightedCappedLimit
open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

open private signature actual zeroReadout dependence from
  Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readModulus := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
      (∀ᶠ e in 𝓝[>] 0, cap e < rho) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ e in 𝓝[>] 0, share e ∈ Icc 0 1) →
    let delta (e : ℝ) := rho/cap e-1
    Tendsto (fun e => e/(delta e)^5) (𝓝[>] 0) (𝓝 0) →
    let A := rho*(76-106*rho+72*rho^2)/(2*(1-rho)^2)
    let k := (3*leadingGap rho 1/A) ^ ((4 : ℝ)⁻¹)
    Tendsto (fun e => (readModulus (e*share e,e*(1-share e),cap e) -
      diagonalCurvature (cap e) 1)/((delta e)^(3/4 : ℝ)*e^(1/4 : ℝ)))
      (𝓝[>] 0) (𝓝 ((4/3)*A*k))

private noncomputable def witnessOffset (e : ℝ) := e ^ (1/6 : ℝ)
private noncomputable def witnessCap (rho e : ℝ) := rho/(1+witnessOffset e)

private theorem witness_cap_conditions {rho : ℝ} (hr : 0 < rho) :
    Tendsto (witnessCap rho) (𝓝[>] 0) (𝓝 rho) ∧
    (∀ᶠ e in 𝓝[>] (0 : ℝ), witnessCap rho e < rho) ∧
    Tendsto (fun e => e/(rho/witnessCap rho e-1)^5) (𝓝[>] 0) (𝓝 0) := by
  have ht : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin (s := Ioi (0 : ℝ))
  have hOffset : Tendsto witnessOffset (𝓝[>] 0) (𝓝 0) := by
    have h := Real.continuousAt_rpow_const 0 (1/6) (Or.inr (by norm_num))
    have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Real.zero_rpow (by norm_num : (1/6 : ℝ) ≠ 0)] at h'
    exact h'
  have hDen : Tendsto (fun e => 1+witnessOffset e) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hOffset
  constructor
  · have h := (tendsto_const_nhds (x := rho)).div hDen one_ne_zero
    rw [div_one] at h
    exact h
  constructor
  · filter_upwards [ht] with e he
    have hp := Real.rpow_pos_of_pos he (1/6)
    exact (div_lt_iff₀ (by unfold witnessOffset; positivity)).2 (by
      unfold witnessOffset
      nlinarith only [mul_pos hr hp])
  · refine hOffset.congr' ?_
    filter_upwards [ht] with e he
    have hp := Real.rpow_pos_of_pos he (1/6)
    have hδ : rho/witnessCap rho e-1 = witnessOffset e := by
      rw [witnessCap,div_div_cancel₀ hr.ne',add_sub_cancel_left]
    rw [hδ,witnessOffset,← Real.rpow_mul_natCast he.le]
    nth_rw 2 [← Real.rpow_one e]
    rw [← Real.rpow_sub he]
    norm_num

private theorem witness_scale_limit {rho : ℝ} (hr : 0 < rho) :
    Tendsto (fun e : ℝ => (rho/witnessCap rho e-1)^(3/4 : ℝ)*e^(1/4 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  have hCap := (witness_cap_conditions hr).1
  have hDelta : Tendsto (fun e => rho/witnessCap rho e-1) (𝓝[>] 0) (𝓝 0) := by
    simpa [hr.ne'] using ((tendsto_const_nhds (x := rho)).div hCap hr.ne').sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hEps : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun x : ℝ => x^(3/4 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (3/4 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (3/4) (Or.inr (by norm_num))).tendsto
  have hq : Tendsto (fun x : ℝ => x^(1/4 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1/4 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))).tendsto
  simpa only [Function.comp_def,mul_zero] using (hp.comp hDelta).mul (hq.comp hEps)


private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  obtain ⟨hCap,hSub,hRatio⟩ := witness_cap_conditions hr.1
  have hShare : ∀ᶠ _e in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall (fun _ => by norm_num)
  have hT := h (rho := rho) hRoot (cap := witnessCap rho) hCap hSub (share := fun _ => 0)
    hShare hRatio
  have hProd := hT.mul (witness_scale_limit hr.1)
  rw [mul_zero] at hProd
  have hDiff : Tendsto (fun e => -diagonalCurvature (witnessCap rho e) 1) (𝓝[>] 0) (𝓝 0) := by
    refine hProd.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
    have he' : 0 < e := he
    have hδ : rho/witnessCap rho e-1 = witnessOffset e := by
      rw [witnessCap,div_div_cancel₀ hr.1.ne',add_sub_cancel_left]
    have hd : 0 < rho/witnessCap rho e-1 := hδ ▸ Real.rpow_pos_of_pos he' (1/6)
    have hDen : (rho/witnessCap rho e-1)^(3/4 : ℝ)*e^(1/4 : ℝ) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos he' _)).ne'
    simpa only [arena, zeroReadout, realize, zero_sub] using
      div_mul_cancel₀ (-diagonalCurvature (witnessCap rho e) 1) hDen
  have hC : ContinuousAt (fun c : ℝ => diagonalCurvature c 1) rho := by
    simp only [diagonalCurvature,mul_one,one_pow]
    fun_prop (disch := first | positivity | simp [(sub_pos.mpr hr.2).ne'])
  have hConst := hC.tendsto.comp hCap
  have hEqual := tendsto_nhds_unique hDiff hConst.neg
  have hPos : 0 < diagonalCurvature rho 1 := by
    have hn : 0 < 8-7*rho+6*rho^2 := by nlinarith only [sq_nonneg (rho-7/12)]
    have hd := sub_pos.mpr hr.2
    simp only [diagonalCurvature,mul_one,one_pow]
    positivity
  linarith only [hEqual,hPos]

noncomputable def subcriticalJointWeakGapFamily :
    Registration arena (type_of% @subcritical_joint_weak_gap_asymptotic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@subcritical_joint_weak_gap_asymptotic, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def subcriticalJointWeakGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subcritical_joint_weak_gap_asymptotic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.subcritical_joint_weak_gap_asymptotic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.subcriticalJointWeakGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨subcriticalJointWeakGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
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

namespace Scalar
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

universe u

private abbrev scalarSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private noncomputable def rootActual : Realization scalarSignature :=
  realize scalarSignature (fun _ _ => quarterRoot) (fun e => nomatch e)

private noncomputable def slopeActual : Realization scalarSignature :=
  realize scalarSignature (fun _ _ => limitSlope) (fun e => nomatch e)

private def zero : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def one : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem root_dependence : ObservationalDependence scalarSignature rootActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change quarterRoot 0 ≠ quarterRoot 1
  norm_num [quarterRoot, Real.zero_rpow]

private theorem slope_dependence : ObservationalDependence scalarSignature slopeActual := by
  intro role
  cases role
  refine ⟨(), 0, 1/2, ?_⟩
  change limitSlope 0 ≠ limitSlope (1/2)
  norm_num [limitSlope]

private def rootArena : Arena where
  signature := scalarSignature
  Law model := ∀ {x : ℝ}, 0 ≤ x → (model.readout () () x)^4 = x

private theorem root_rejected : ¬ rootArena.Law zero := by
  intro law
  have h : (0 : ℝ)^4 = 1 := law (x := 1) zero_le_one
  norm_num at h

noncomputable def rootFamily : Registration rootArena (type_of% @quarter_root_pow_four) where
  actual := rootActual
  bridge := Iff.rfl
  variation := ⟨@quarter_root_pow_four, zero, root_rejected⟩
  sensitivity := sensitivity rootArena.Law rootActual zero root_rejected
  dependence := root_dependence

private noncomputable def exactArena : Arena where
  signature := scalarSignature
  Law model :=
    ∀ {eps delta : ℝ}, 0 < eps → 0 < delta →
    let ell := model.readout () () (eps/delta)
    eps = delta*ell^4 ∧ ell/delta = quarterRoot (eps/delta^5) ∧
      delta*ell = delta^(3/4 : ℝ)*eps^(1/4 : ℝ)

private theorem exact_rejected : ¬ exactArena.Law zero := by
  intro law
  have h : (1 : ℝ) = 1*0^4 := (law zero_lt_one zero_lt_one).1
  norm_num at h

noncomputable def exactFamily : Registration exactArena (type_of% @subcritical_scale_exact) where
  actual := rootActual
  bridge := Iff.rfl
  variation := ⟨@subcritical_scale_exact, zero, exact_rejected⟩
  sensitivity := sensitivity exactArena.Law rootActual zero exact_rejected
  dependence := root_dependence

private noncomputable def limitsArena : Arena where
  signature := scalarSignature
  Law model :=
    ∀ {ι : Type u} {l : Filter ι} {eps delta : ι → ℝ},
    (∀ᶠ i in l, 0 < eps i ∧ 0 < delta i) →
    Tendsto delta l (𝓝 0) →
    Tendsto (fun i => eps i/(delta i)^5) l (𝓝 0) →
    let ell (i : ι) := model.readout () () (eps i/delta i)
    Tendsto (fun i => ell i/delta i) l (𝓝 0) ∧ Tendsto ell l (𝓝 0) ∧
      Tendsto (fun i => delta i*ell i) l (𝓝 0)

-- Along eps = delta^6 the smallness premise holds, but a constant one scale cannot tend to zero.
private theorem limits_rejected : ¬ limitsArena.{u}.Law one := by
  intro law
  let l := Filter.map (ULift.up : ℝ → ULift.{u} ℝ) (𝓝[>] 0)
  have hPos : ∀ᶠ i in l, 0 < i.down^6 ∧ 0 < i.down := by
    apply eventually_map.2
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact ⟨pow_pos ht _, ht⟩
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDelta : Tendsto (fun i : ULift.{u} ℝ => i.down) l (𝓝 0) :=
    tendsto_map' hId
  have hSmall : Tendsto (fun i : ULift.{u} ℝ => i.down^6/i.down^5) l (𝓝 0) := by
    apply tendsto_map'
    refine hId.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    change t = t^6/t^5
    rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero _ (ne_of_gt ht))]
  have h : Tendsto (fun _ : ULift.{u} ℝ => (1 : ℝ)) l (𝓝 0) := (law hPos hDelta hSmall).2.1
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h)

noncomputable def limitsFamily :
    Registration limitsArena.{u} (type_of% @subcritical_scale_limits.{u}) where
  actual := rootActual
  bridge := Iff.rfl
  variation := ⟨@subcritical_scale_limits.{u}, one, limits_rejected⟩
  sensitivity := sensitivity limitsArena.Law rootActual one limits_rejected
  dependence := root_dependence

private def slopeArena : Arena where
  signature := scalarSignature
  Law model := ∀ {rho : ℝ}, rho ∈ Ioo 0 1 → 0 < model.readout () () rho

private theorem slope_rejected : ¬ slopeArena.Law zero := by
  intro law
  exact (lt_irrefl (0 : ℝ)) (law (rho := 1/2) (by norm_num))

noncomputable def slopeFamily : Registration slopeArena (type_of% @limitSlope_pos) where
  actual := slopeActual
  bridge := Iff.rfl
  variation := ⟨@limitSlope_pos, zero, slope_rejected⟩
  sensitivity := sensitivity slopeArena.Law slopeActual zero slope_rejected
  dependence := slope_dependence

set_option linter.style.longLine false in
noncomputable def rootAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quarter_root_pow_four) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.quarter_root_pow_four.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.Scalar.rootFamily
  realizationSource := none
  generated := false
  arena := .source ⟨rootArena⟩
  objectArena := .source ⟨rootArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source rootArena ⟨rootFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature rootActual.readout rootActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
noncomputable def exactAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subcritical_scale_exact) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.subcritical_scale_exact.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.Scalar.exactFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactArena ⟨exactFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature rootActual.readout rootActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
noncomputable def limitsAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subcritical_scale_limits.{u}) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.subcritical_scale_limits.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.Scalar.limitsFamily
  realizationSource := none
  generated := false
  arena := .source ⟨limitsArena.{u}⟩
  objectArena := .source ⟨limitsArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source limitsArena.{u} ⟨limitsFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature rootActual.readout rootActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.style.longLine false in
noncomputable def slopeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@limitSlope_pos) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.limitSlope_pos.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.Scalar.slopeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨slopeArena⟩
  objectArena := .source ⟨slopeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source slopeArena ⟨slopeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature slopeActual.readout slopeActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Scalar

namespace Pointwise

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
open private weakGapTrial weakGapTrial_geometry weakGapTrial_loc from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

universe u

-- Observe the Hessian of an objective as a function of the base point and direction.
private abbrev hessianSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => (ℝ × ℝ) → ℝ) (fun _ => (ℝ × ℝ) → (ℝ × ℝ) → ℝ)

private noncomputable def hessian : Realization hessianSignature :=
  realize hessianSignature (fun _ _ => lineHessian) (fun e => nomatch e)

private def zeroHessian : Realization hessianSignature :=
  realize hessianSignature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private noncomputable def pointwiseArena : Arena where
  signature := hessianSignature
  Law model :=
    ∀ {ι : Type u} {l : Filter ι} {rho η : ℝ},
    rho ∈ Ioo 0 1 → anchorRadialNumerator rho = 0 →
    η ∈ Ioo 0 1 →
    ∀ {cap share eps : ι → ℝ}, Tendsto cap l (𝓝 rho) →
    (∀ᶠ i in l, cap i ∈ Ioo 0 rho) → (∀ᶠ i in l, share i ∈ Icc 0 1) →
    (∀ᶠ i in l, 0 < eps i) → ∀ {p : ι → (ℝ × ℝ) × (ℝ × ℝ)},
    (∀ᶠ i in l, p i ∈ cappedUnitDirections) →
    Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0)) →
    let delta (i : ι) := rho/cap i-1
    let ell (i : ι) := quarterRoot (eps i/delta i)
    ∀ᶠ i in l,
      (1-η)*(limitSlope rho*((1-capMean (p i))/ell i)
        +leadingGap rho 1/(capGap (p i)/ell i)^3) ≤
      (model.readout () () (normalizeCost 1 (eps i*share i) (eps i*(1-share i)) (cap i))
        (p i).1 (p i).2 - diagonalCurvature (cap i) 1)/(delta i*ell i)

private theorem hessian_dependence : ObservationalDependence hessianSignature hessian := by
  intro role
  cases role
  refine ⟨(), (fun _ => 0), normalizeCost 1 0 0 0, ?_⟩
  intro h
  have he := congrFun (congrFun h ((1/2,1) : ℝ × ℝ)) ((1,0) : ℝ × ℝ)
  change lineHessian (fun _ => 0) (1/2,1) (1,0) =
    lineHessian (normalizeCost 1 0 0 0) (1/2,1) (1,0) at he
  have hd : ((1/2,1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  rw [← limitingHessian_eq hd, anchorHessian_formula (by norm_num) (by norm_num)] at he
  norm_num [lineHessian, iteratedDeriv_const, anchorRayleigh] at he

-- The zero Hessian violates the lower bound along an admissible path to the anchor.
private theorem pointwise_rejected : ¬ pointwiseArena.{u}.Law zeroHessian := by
  intro law
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  let l := Filter.map (ULift.up : ℝ → ULift.{u} ℝ) (𝓝[>] 0)
  let cap (i : ULift.{u} ℝ) := witnessCap rho i.down
  let p (i : ULift.{u} ℝ) := weakGapTrial 1 1 1 i.down
  have hc : Tendsto cap l (𝓝 rho) := tendsto_map' (witness_cap_conditions hr.1).1
  have hCap : ∀ᶠ i in l, cap i ∈ Ioo 0 rho := by
    apply eventually_map.2
    filter_upwards [(witness_cap_conditions hr.1).2.1, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
      with t ht htPos
    refine ⟨?_,ht⟩
    change 0 < rho/(1+witnessOffset t)
    exact div_pos hr.1 (add_pos_of_pos_of_nonneg zero_lt_one
      (Real.rpow_nonneg htPos.le _))
  have hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections :=
    eventually_map.2 ((weakGapTrial_geometry (m := 1) (drift := 1) (k := 1)
      ⟨zero_lt_one, le_rfl⟩ zero_lt_one (Or.inr le_rfl)).mono fun _ h => h.1)
  have hLoc : Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 (((1 : ℝ),1),0)) :=
    tendsto_map' weakGapTrial_loc
  have hBad := law hr hRoot (η := 1/2) (by norm_num) hc hCap
    (share := fun _ => 0) (.of_forall fun _ => by norm_num)
    (eps := fun _ => 1) (.of_forall fun _ => zero_lt_one) hp hLoc
  suffices hFalse : ∀ᶠ _ in l, False by
    obtain ⟨_, h⟩ := hFalse.exists
    exact h
  filter_upwards [hBad, hCap, hp] with i hi hci hpi
  let delta := rho/cap i-1
  let ell := quarterRoot (1/delta)
  have hDelta : 0 < delta := sub_pos.mpr ((one_lt_div hci.1).2 hci.2)
  have hEll : 0 < ell := Real.rpow_pos_of_pos (div_pos zero_lt_one hDelta) _
  have hDiag : 0 < diagonalCurvature (cap i) 1 := by
    have hn : 0 < 8-7*cap i+6*(cap i)^2 := by nlinarith only [sq_nonneg (cap i-7/12)]
    have hd := sub_pos.mpr (hci.2.trans hr.2)
    simp only [diagonalCurvature, mul_one, one_pow]
    positivity
  have hMean : 0 ≤ 1-capMean (p i) := by
    have huv := hpi.1.2.1
    have hv := hpi.1.2.2
    dsimp [capMean]
    linarith
  have hGap : 0 < capGap (p i) := by
    have huv := hpi.1.2.1
    dsimp [capGap, halfGap]
    linarith
  change (1-1/2)*(limitSlope rho*((1-capMean (p i))/ell) +
    leadingGap rho 1/(capGap (p i)/ell)^3) ≤
    (0-diagonalCurvature (cap i) 1)/(delta*ell) at hi
  have hNonneg : 0 ≤ (1-1/2)*(limitSlope rho*((1-capMean (p i))/ell) +
      leadingGap rho 1/(capGap (p i)/ell)^3) := by
    have hSlope := limitSlope_pos hr
    have hLead := leadingGap_pos (c := rho) zero_lt_one (by simpa using hr.2)
    positivity
  exact (not_lt_of_ge (hNonneg.trans hi))
    (div_neg_of_neg_of_pos (sub_neg.mpr hDiag) (mul_pos hDelta hEll))

noncomputable def pointwiseFamily :
    Registration pointwiseArena.{u} (type_of% @subcritical_joint_pointwise.{u}) where
  actual := hessian
  bridge := Iff.rfl
  variation := ⟨@subcritical_joint_pointwise.{u}, zeroHessian, pointwise_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    pointwiseArena.Law hessian zeroHessian pointwise_rejected
  dependence := hessian_dependence

set_option linter.style.longLine false in
noncomputable def pointwiseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@subcritical_joint_pointwise.{u}) (Realization hessianSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.subcritical_joint_pointwise.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap.Pointwise.pointwiseFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pointwiseArena.{u}⟩
  objectArena := .source ⟨pointwiseArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pointwiseArena.{u} ⟨pointwiseFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hessianSignature hessian.readout hessian.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "arg", "fn", "arg", "fn", "arg", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pointwise

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap
