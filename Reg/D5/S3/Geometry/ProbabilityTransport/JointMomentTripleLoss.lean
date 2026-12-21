import D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum

/-! A three-site signed error attains positive loss at positive budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open _root_.CostTransport.JointMomentTripleLoss
open scoped BigOperators

private abbrev RadiusSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ r => r) (fun a => nomatch a)

private def rejected : Realization RadiusSignature :=
  realize RadiusSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := RadiusSignature
  Law O := ∀ (F : ℝ → ℝ) (S : Finset ℝ) {ρ : ℝ} (_hρ : 0 ≤ ρ),
    IsGreatest
      {L : ℝ | ∃ u : ℝ → ℝ, (∑ x ∈ S, u x) = 0 ∧ (∑ x ∈ S, x*u x) = 0 ∧
        (∑ x ∈ S, |u x|) ≤ ρ ∧ L = ∑ x ∈ S, u x*F x}
      (O.readout () () ρ * maxTripleDefect F S)

private theorem rejected_law : ¬ arena.Law rejected := by
  classical
  intro law
  let F (x : ℝ) : ℝ := if x = 2 then -1 else 0
  let u (x : ℝ) : ℝ := if x = 2 then -1/2 else 1/4
  let S : Finset ℝ := {1,2,3}
  have greatest := law F S (ρ := 1) zero_le_one
  have hm : (1/2 : ℝ) ∈
      {L : ℝ | ∃ v : ℝ → ℝ, (∑ x ∈ S, v x) = 0 ∧ (∑ x ∈ S, x*v x) = 0 ∧
        (∑ x ∈ S, |v x|) ≤ 1 ∧ L = ∑ x ∈ S, v x*F x} := by
    refine ⟨u,?_,?_,?_,?_⟩ <;> norm_num [S,u,F,Finset.sum_insert]
  have bad : (1/2 : ℝ) ≤ 0 * maxTripleDefect F S := greatest.2 hm
  norm_num at bad

def family : Registration arena (type_of% @exact_two_moment_loss) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_two_moment_loss, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_two_moment_loss) (Realization RadiusSignature) Unit Unit where
  unitName := `CostTransport.JointMomentTripleLoss.exact_two_moment_loss.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss
