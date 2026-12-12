import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source audit of the normalized anchor Hessian in the finite-scale comparison. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FiniteScaleAnchorComparison WeightedCappedLimit
open private antiDirection anchor_trial_exact from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap.Anchor
open private anchor_radial_root from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ × ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ sample =>
    let (c,m,g,d) := sample
    lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readAnchor := model.readout () ()
    ∀ {rho : ℝ}, rho ∈ Ioo 0 1 → anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    ∃ C ≥ 0, ∃ kappa > 0, ∃ eta > 0,
      ∀ {c m g : ℝ}, c ∈ Ioo 0 1 → 0 ≤ g → g < m → m+g ≤ 1 →
        |c-rho|+1-m < eta →
        (∀ d : ℝ × ℝ, euclideanSquare d = 1 →
          diagonalCurvature c m + (A-C*(|c-rho|+1-m))*g^2 + kappa*(d.1+d.2)^2 ≤
            readAnchor (c,m,g,d)) ∧
        readAnchor (c,m,g,(Real.sqrt 2/2,-(Real.sqrt 2/2))) ≤
          diagonalCurvature c m + (A+C*(|c-rho|+1-m))*g^2

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,⟨hInterval,hRoot⟩,_⟩ := anchor_radial_root
  have hRho : rho ∈ Ioo 0 1 := ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
    hInterval.2.trans (by norm_num)⟩
  obtain ⟨C,hC,kappa,hK,eta,hEta,hEstimate⟩ := law hRho hRoot
  have hNear : |rho-rho|+1-1 < eta := by
    simpa only [sub_self, abs_zero, zero_add] using hEta
  have hLower := (hEstimate (c := rho) (m := 1) (g := 0) hRho
    (by norm_num) (by norm_num) (by norm_num) hNear).1 (1,0) (by norm_num [euclideanSquare])
  change diagonalCurvature rho 1 + _ * 0^2 + kappa * ((1 : ℝ)+0)^2 ≤ 0 at hLower
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero, one_pow, mul_one] at hLower
  have hNum : 0 < 8-7*rho+6*rho^2 := by nlinarith [hRho.2, sq_nonneg rho]
  have hBase : 0 < diagonalCurvature rho 1 := by
    unfold diagonalCurvature
    simp only [mul_one, one_pow]
    exact div_pos hNum (mul_pos (by norm_num) (sub_pos.mpr hRho.2))
  linarith only [hLower,hBase,hK]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(),(0,1,0,antiDirection),(0,1,0,(0,0)),?_⟩
  change lineHessian (normalizeCost 1 0 0 0) (1-0,1+0) antiDirection ≠
    lineHessian (normalizeCost 1 0 0 0) (1-0,1+0) (0,0)
  rw [anchor_trial_exact (by norm_num) (by norm_num) (by norm_num)]
  have hDir : (fun r : ℝ => normalizeCost 1 0 0 0 (r • ((0,0) : ℝ × ℝ) + (1-0,1+0))) =
      fun _ => normalizeCost 1 0 0 0 (1,1) := by
    simp
  unfold lineHessian
  rw [hDir]
  norm_num [diagonalCurvature, iteratedDeriv_succ, iteratedDeriv_one, deriv_const']

noncomputable def anchorComparisonFamily :
    Registration arena (type_of% @finite_scale_anchor_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_scale_anchor_comparison, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def anchorComparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_scale_anchor_comparison) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison.finite_scale_anchor_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison.anchorComparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨anchorComparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison
