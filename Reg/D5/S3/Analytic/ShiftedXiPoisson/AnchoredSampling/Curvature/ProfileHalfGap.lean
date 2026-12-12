import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The centered curvature profile as a readout of its coefficients, offset and half-gap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap (centeredProfile)

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ × ℝ × ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ p =>
    let (A,b,D,w,y) := p
    centeredProfile A b D w y) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readProfile := model.readout () ()
    ∀ {A b D : ℝ}, 0 < A → 0 < b → 0 < D →
      let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
      let F (w y : ℝ) := readProfile (A,b,D,w,y)
      ∃ z : ℝ → ℝ,
        (∀ w, z w ∈ Ioc 0 k ∧
          2*(z w)^4*(A*z w+D*max 0 (z w-w)) = 3*b ∧
          F w (z w) = sInf (F w '' Ioi 0) ∧
          (∀ y > 0, A*(y-z w)^2 ≤ F w y - F w (z w)) ∧
          (∀ y ∈ Ioc 0 k, 5*A*(y-z w)^2 ≤ F w y - F w (z w)) ∧
          (k ≤ w → z w = k) ∧
          (w < k → max 0 w < z w ∧ z w < k)) ∧
        (∀ w₁ w₂, w₁ ≤ w₂ → 0 ≤ z w₂-z w₁ ∧ z w₂-z w₁ ≤ D*(w₂-w₁)/(5*A+D)) ∧
        (∀ L : ℝ, (∀ w₁ w₂, w₁ ≤ w₂ → z w₂-z w₁ ≤ L*(w₂-w₁)) → D/(5*A+D) ≤ L)

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  obtain ⟨z,hz,_,_⟩ := h (A := 1) (b := 1) (D := 1) (by norm_num) (by norm_num) (by norm_num)
  have hPos : 0 < z 0 := (hz 0).1.1
  have hGap := (hz 0).2.2.2.1 (z 0 + 1) (by positivity)
  change 1 * (z 0 + 1 - z 0)^2 ≤ 0 - 0 at hGap
  rw [add_sub_cancel_left, one_pow, mul_one, sub_self] at hGap
  exact (not_le_of_gt zero_lt_one) hGap

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (1, 1, 1, 2, 1), (1, 1, 1, 2, 2), ?_⟩
  norm_num [actual, realize, centeredProfile]

noncomputable def profileHalfGapFamily :
    Registration arena (type_of% @centered_profile_optimizer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@centered_profile_optimizer, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def profileHalfGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@centered_profile_optimizer) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap.centered_profile_optimizer.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap.profileHalfGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨profileHalfGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
