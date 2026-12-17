import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction
import Mathlib.Tactic.NormNum

/-! Faithful readout registrations for signed reset moment separation. -/

noncomputable section

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction
open _root_.Reg.Support

/-- The five fixed reset and marginal parameters; the state is the remaining
control `mu`. -/
abbrev signature : Signature :=
  SingleDependentReadout.signature
    (Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

namespace LowerMoments

def actual : Realization signature :=
  realize signature
    (fun _ p mu => moment p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 mu 2)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b d second delta mu : ℝ), 0 < b → b < a → a < d →
    ((R.readout () ⟨a, b, d, second, delta⟩ mu = 0 ∧
      moment a b d second delta mu 4 = 0) ↔
      (delta = -(second*d*(a^2-b^2))/(a*(d^2-b^2)) ∧
        mu = -(second*b)/a - delta*b/d))

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law 2 1 5 (1/2) (-(5/32)) (-(7/32))
    (by norm_num) (by norm_num) (by norm_num)
  have hm := h.mpr (by norm_num)
  have hbad := hm.1
  norm_num [erased, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 1, 5, 1/2, 0⟩, 0, 1, ?_⟩
  norm_num [actual, realize, moment]

def evidence : Registration arena (type_of% (@lower_moments_iff_unique_controls)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@lower_moments_iff_unique_controls, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@lower_moments_iff_unique_controls) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction.lower_moments_iff_unique_controls.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction.LowerMoments.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p mu => moment p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 mu 2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LowerMoments

namespace SixthMoment

def actual : Realization signature :=
  realize signature
    (fun _ p mu => moment p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 mu 6)
    (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b d second delta mu : ℝ), 0 < b → b < a → a < d → 0 < second →
    moment a b d second delta mu 2 = 0 →
    moment a b d second delta mu 4 = 0 →
    R.readout () ⟨a, b, d, second, delta⟩ mu =
      32*second*b*d*(a^2-b^2)*(d^2-a^2) ∧
      0 < moment a b d second delta mu 6

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := law 2 1 5 (1/2) (-(5/32)) (-(7/32))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [moment]) (by norm_num [moment])
  have hbad := h.1
  norm_num [erased, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨2, 1, 5, 1/2, 0⟩, 0, 1, ?_⟩
  norm_num [actual, realize, moment]

def evidence : Registration arena (type_of% (@sixth_gap_of_equal_lower_moments)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sixth_gap_of_equal_lower_moments, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sixth_gap_of_equal_lower_moments) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction.sixth_gap_of_equal_lower_moments.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction.SixthMoment.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p mu => moment p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 mu 6)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SixthMoment

end Reg.D5.S3.Geometry.UnitQuaternions.SignedResetMomentObstruction
