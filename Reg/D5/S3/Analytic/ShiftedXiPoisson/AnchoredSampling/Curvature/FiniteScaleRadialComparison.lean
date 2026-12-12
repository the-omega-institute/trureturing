import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source audit of the diagonal curvature readout in the radial comparison. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FiniteScaleRadialComparison
open private anchor_radial_root from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input => diagonalCurvature input.1 input.2) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readCurvature := model.readout () ()
    ∀ {rho : ℝ}, rho ∈ Ioo 0 1 → anchorRadialNumerator rho = 0 →
    ∃ C ≥ 0, ∃ eta > 0, ∀ {c m : ℝ}, c ∈ Ioo 0 1 → m ∈ Ioc 0 1 →
      |c-rho|+1-m < eta →
      let z := min 1 (rho/c)
      let R := (m-rho/c)^2-(z-rho/c)^2
      let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
      0 ≤ R ∧ |readCurvature (c,m)-readCurvature (c,z)-D*R| ≤ C*(|c-rho|+1-m)*R

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨rho,⟨hInterval,hRoot⟩,_⟩ := anchor_radial_root
  have hRho : rho ∈ Ioo 0 1 := ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
    hInterval.2.trans (by norm_num)⟩
  obtain ⟨C,hC,eta,hEta,hEstimate⟩ := law hRho hRoot
  let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  have hPolynomial : 0 < 76-106*rho+72*rho^2 := by
    nlinarith only [sq_nonneg (rho-3/4),hRho.1]
  have hD : 0 < D := div_pos (mul_pos hRho.1 hPolynomial)
    (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hRho.2) 2))
  let s := min (1/2) (min (eta/2) (D/(2*(C+1))))
  have hs : 0 < s := lt_min (by norm_num) (lt_min (half_pos hEta)
    (div_pos hD (mul_pos (by norm_num) (by linarith))))
  have hs₁ : s ≤ 1/2 := min_le_left _ _
  have hsη : s ≤ eta/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsD : s ≤ D/(2*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hm : 1-s ∈ Ioc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hSmall : |rho-rho|+1-(1-s) < eta := by
    rw [sub_self,abs_zero]
    linarith
  have hBound := (hEstimate hRho hm hSmall).2
  change |(0:ℝ) - 0 - D*((1-s-rho/rho)^2-(min 1 (rho/rho)-rho/rho)^2)| ≤
    C*(|rho-rho|+1-(1-s))*((1-s-rho/rho)^2-(min 1 (rho/rho)-rho/rho)^2) at hBound
  simp only [div_self hRho.1.ne', min_self, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero, abs_zero, zero_add] at hBound
  rw [show 1-s-1 = -s by ring, neg_sq, show 1-(1-s)=s by ring,
    zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hD.le (sq_nonneg s))] at hBound
  have hForce : D ≤ C*s := le_of_mul_le_mul_right hBound (by positivity : 0 < s^2)
  have hUpper := (le_div_iff₀ (show 0 < 2*(C+1) by linarith)).mp hsD
  nlinarith only [hForce,hUpper,hs,hD]

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(),(0,1),(0,1/2),?_⟩
  change diagonalCurvature 0 1 ≠ diagonalCurvature 0 (1/2)
  norm_num [diagonalCurvature]

noncomputable def radialComparisonFamily :
    Registration arena (type_of% @finite_scale_radial_comparison) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_scale_radial_comparison, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def radialComparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_scale_radial_comparison) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison.finite_scale_radial_comparison.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison.radialComparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨radialComparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison
