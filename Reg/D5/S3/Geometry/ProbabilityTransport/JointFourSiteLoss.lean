import D5.S3.Geometry.ProbabilityTransport.JointFourSiteLoss
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! A feasible four-site pairing detects a change in the budget of the claimed maximum. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointFourSiteLoss

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.CostTransport.JointFourSiteLoss

noncomputable section

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ r => r) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (a b c d A D ρ : ℝ)
    (_hab : a < b) (_hbc : b < c) (_hcd : c < d) (_hA : 0 ≤ A) (_hD : 0 ≤ D) (_hρ : 0 ≤ ρ),
    IsGreatest {loss : ℝ | ∃ ua ub uc ud : ℝ,
      0 ≤ A+ua ∧ 0 ≤ ub ∧ 0 ≤ uc ∧ 0 ≤ D+ud ∧
      ua+ub+uc+ud = 0 ∧ a*ua+b*ub+c*uc+d*ud = 0 ∧
      |ua|+|ub|+|uc|+|ud| ≤ ρ ∧ loss = -ua+ub+uc-ud}
      (2 * maxMass a b c d A D (O.readout () () ρ))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have greatest := law 1 3 4 5 (9/10) (1/10) 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) zero_le_one
  have hm : (2/5 : ℝ) ∈ {loss : ℝ | ∃ ua ub uc ud : ℝ,
      0 ≤ 9/10+ua ∧ 0 ≤ ub ∧ 0 ≤ uc ∧ 0 ≤ 1/10+ud ∧
      ua+ub+uc+ud = 0 ∧ 1*ua+3*ub+4*uc+5*ud = 0 ∧
      |ua|+|ub|+|uc|+|ud| ≤ 1 ∧ loss = -ua+ub+uc-ud} := by
    refine ⟨-1/10,1/5,0,-1/10,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> norm_num
  have bad : (2/5 : ℝ) ≤ 2 * maxMass 1 3 4 5 (9/10) (1/10) 0 := greatest.2 hm
  norm_num [maxMass] at bad

def family : Registration arena (type_of% @exists_greatest_four_site_loss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_greatest_four_site_loss, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_greatest_four_site_loss) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointFourSiteLoss.exists_greatest_four_site_loss.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointFourSiteLoss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize RadiusSignature (fun _ _ d => d) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.JointFourSiteLoss
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.JointFourSiteLoss
