import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

/-! The normalized optimal curvature as a readout of the cap and gap weights. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap MovingCapWeakGap WeightedCappedLimit
open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap

open private signature actual zeroReadout dependence from
  Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readModulus := model.readout () ()
    ∀ {rho w : ℝ}, anchorRadialNumerator rho = 0 →
    ∀ {cap : ℝ → ℝ},
    Tendsto (fun t : ℝ => (1-rho/cap t)/t) (𝓝[>] 0) (𝓝 w) →
    ∀ {share : ℝ → ℝ}, (∀ᶠ t in 𝓝[>] 0, share t ∈ Icc 0 1) →
      let Q (t : ℝ) := readModulus (t^5*share t,t^5*(1-share t),cap t)
      let A := (30*rho^2-33*rho+36)/(1-rho)
      let b := leadingGap rho 1
      let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
      Tendsto (fun t => (Q t-diagonalCurvature (cap t) (min 1 (rho/cap t)))/t^2)
        (𝓝[>] 0) (𝓝 (sInf ((fun y => A*y^2+b/y^3+D*((max 0 (y-w))^2-(max 0 (-w))^2))
          '' Ioi 0)))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨rho,hRho,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hr : rho ∈ Ioo 0 1 := ⟨
    (by norm_num : (0 : ℝ) < 82224/100000).trans hRho.1,
    hRho.2.trans (by norm_num)⟩
  have hW : Tendsto (fun t : ℝ => (1-rho/rho)/t) (𝓝[>] 0) (𝓝 0) := by
    simp [hr.1.ne', tendsto_const_nhds]
  have hShare : ∀ᶠ _t in 𝓝[>] (0 : ℝ), (0 : ℝ) ∈ Icc 0 1 :=
    Eventually.of_forall (fun _ => by norm_num)
  have hT := h (rho := rho) (w := 0) hRoot (cap := fun _ => rho)
    hW (share := fun _ => 0) hShare
  have hPow : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hId.pow 2
  have hProd := (hT.mul hPow)
  rw [mul_zero] at hProd
  have hConstant : Tendsto (fun _ : ℝ => -diagonalCurvature rho 1) (𝓝[>] 0) (𝓝 0) := by
    refine hProd.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have ht' : 0 < t := ht
    simpa [arena,zeroReadout,realize,hr.1.ne'] using
      div_mul_cancel₀ (-diagonalCurvature rho 1) (pow_ne_zero 2 ht'.ne')
  have hEqual := tendsto_nhds_unique hConstant tendsto_const_nhds
  have hPos : 0 < diagonalCurvature rho 1 := by
    have hn : 0 < 8-7*rho+6*rho^2 := by nlinarith only [sq_nonneg (rho-7/12)]
    have hd := sub_pos.mpr hr.2
    simp only [diagonalCurvature,mul_one,one_pow]
    positivity
  linarith only [hEqual,hPos]

noncomputable def movingCapWeakGapFamily :
    Registration arena (type_of% @moving_cap_weak_gap_asymptotic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moving_cap_weak_gap_asymptotic, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def movingCapWeakGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_cap_weak_gap_asymptotic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.moving_cap_weak_gap_asymptotic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.movingCapWeakGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨movingCapWeakGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap
