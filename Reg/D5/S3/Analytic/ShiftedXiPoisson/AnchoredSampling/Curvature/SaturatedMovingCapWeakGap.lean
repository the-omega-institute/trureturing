import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

/-! The normalized optimal curvature as a readout of the cap and gap weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap SaturatedMovingCapWeakGap WeightedCappedLimit
open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap

open private signature actual zeroReadout dependence from
  Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readModulus := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ}, Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let b := leadingGap rho 1
    let k := (3*b/(2*A)) ^ ((5 : ℝ)⁻¹)
    (∀ r < k, ∀ᶠ t in 𝓝[>] 0, r < (1-rho/cap t)/t) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
    let Q (t : ℝ) := readModulus (t^5*share t,t^5*(1-share t),cap t)
    Tendsto (fun t => (Q t - diagonalCurvature (cap t) (rho/cap t))/t^2)
      (𝓝[>] 0) (𝓝 ((5/3)*A*k^2))

private noncomputable def witnessCap (rho k t : ℝ) := rho/(1-t*k)

private theorem witness_cap_conditions {rho : ℝ} (hr : 0 < rho) (k : ℝ) :
    Tendsto (witnessCap rho k) (𝓝[>] 0) (𝓝 rho) ∧
    (∀ r < k, ∀ᶠ t in 𝓝[>] 0, r < (1-rho/witnessCap rho k t)/t) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hDen : Tendsto (fun t : ℝ => 1-t*k) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht.mul_const k)
  constructor
  · have h := (tendsto_const_nhds (x := rho)).div hDen one_ne_zero
    rw [div_one] at h
    exact h
  · intro r hrk
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    rw [witnessCap,div_div_cancel₀ hr.ne',sub_sub_cancel, mul_div_cancel_left₀ _ ht'.ne']
    exact hrk

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨rho,hBracket,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hBracket.1,
    hBracket.2.trans (by norm_num)⟩
  let A := (30*rho^2-33*rho+36)/(1-rho)
  let k := (3*leadingGap rho 1/(2*A)) ^ ((5 : ℝ)⁻¹)
  obtain ⟨hCap, hSlack⟩ := witness_cap_conditions hr.1 k
  have hShare : ∀ᶠ _t in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall (fun _ => by norm_num)
  have hT := h (rho := rho) hRoot (cap := witnessCap rho k) hCap hSlack
    (share := fun _ => 0) hShare
  have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hScale : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hId.pow 2
  have hProd := hT.mul hScale
  rw [mul_zero] at hProd
  have hDiff : Tendsto (fun t => -diagonalCurvature (witnessCap rho k t)
    (rho/witnessCap rho k t)) (𝓝[>] 0) (𝓝 0) := by
    refine hProd.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    simpa only [arena, zeroReadout, realize, zero_sub] using
      div_mul_cancel₀ (-diagonalCurvature (witnessCap rho k t)
        (rho/witnessCap rho k t)) (pow_ne_zero 2 ht'.ne')
  have hC : ContinuousAt (fun c : ℝ => diagonalCurvature c (rho/c)) rho := by
    have hR : rho ≠ 0 := hr.1.ne'
    have hOne : 1-rho ≠ 0 := (sub_pos.mpr hr.2).ne'
    unfold diagonalCurvature
    fun_prop (disch := first | positivity | simp [hR,hOne])
  have hConst := hC.tendsto.comp hCap
  rw [div_self hr.1.ne'] at hConst
  have hEqual := tendsto_nhds_unique hDiff hConst.neg
  have hPos : 0 < diagonalCurvature rho 1 := by
    have hn : 0 < 8-7*rho+6*rho^2 := by nlinarith only [sq_nonneg (rho-7/12)]
    have hd := sub_pos.mpr hr.2
    simp only [diagonalCurvature,mul_one,one_pow]
    positivity
  linarith only [hEqual,hPos]

noncomputable def saturatedMovingCapWeakGapFamily :
    Registration arena (type_of% @saturated_moving_cap_weak_gap_asymptotic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@saturated_moving_cap_weak_gap_asymptotic, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def saturatedMovingCapWeakGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@saturated_moving_cap_weak_gap_asymptotic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap.saturated_moving_cap_weak_gap_asymptotic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap.saturatedMovingCapWeakGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨saturatedMovingCapWeakGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap
