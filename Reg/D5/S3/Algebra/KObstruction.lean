import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Algebra.KObstruction

namespace Reg.D5.S3.Algebra.KObstruction

open _root_.D5.S3.Algebra.KObstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u

abbrev Parameters := Σ α : Type u, Σ _ : α → α → α, Σ _ : α, α

abbrev signature : Signature where
  Params := Parameters.{u}
  State := fun p => p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ p => p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p y => p.2.1 (p.2.1 p.2.2.1 p.2.2.2) y) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => p.2.2.2) (fun e => nomatch e)

private abbrev Counterexample := ULift.{u} Bool

private def rightProjection (_ y : Counterexample.{u}) := y

private theorem unequal (h : (ULift.up false : Counterexample.{u}) = ULift.up true) : False :=
  Bool.false_ne_true (congrArg ULift.down h)

private theorem actual_depends : ObservationalDependence signature.{u} actual := by
  intro i
  refine ⟨⟨Counterexample.{u}, rightProjection, ULift.up false, ULift.up false⟩,
    ULift.up false, ULift.up true, ?_⟩
  exact unequal

namespace Associative

def arena : Arena where
  signature := signature.{u}
  Law := fun r => ∀ {α : Type u} (app : α → α → α)
      (_ : ∀ x y z, app (app x y) z = app x (app y z)),
    (∃ k, ∀ x y, r.readout () ⟨α, app, k, x⟩ y = x) ↔ Nonempty α ∧ Subsingleton α

abbrev sourceScope := type_of% (@associative_k_iff.{u})

theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, sub⟩ := (h rightProjection (fun _ _ _ => rfl)).mp
    ⟨ULift.up false, fun _ _ => rfl⟩
  exact unequal (sub.elim _ _)

def family : Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro α app ha
    simpa only [arena, actual, realize] using associative_k_iff app ha,
    rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
      (@associative_k_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Algebra.KObstruction.associative_k_iff.__information_unit
  realizationName := `Reg.D5.S3.Algebra.KObstruction.Associative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p y => p.2.1 (p.2.1 p.2.2.1 p.2.2.2) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.KObstruction
    definition := none
    coordinates := #[0, 1, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Associative

namespace Finite

def arena : Arena where
  signature := signature.{u}
  Law := fun r => ∀ {α : Type u} [Finite α] (app : α → α → α),
    (∃ k, ∀ x y, r.readout () ⟨α, app, k, x⟩ y = x) ↔ Nonempty α ∧ Subsingleton α

abbrev sourceScope := type_of% (@finite_k_iff.{u})

theorem rejected_fails : ¬ arena.{u}.Law rejected := by
  intro h
  obtain ⟨_, sub⟩ := (h rightProjection).mp ⟨ULift.up false, fun _ _ => rfl⟩
  exact unequal (sub.elim _ _)

def family : Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := by unfold sourceScope arena actual realize; rfl
  variation := ⟨by
    intro α finite app
    simpa only [arena, actual, realize] using finite_k_iff app,
    rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit inferInstance j i)).elim
    · intro e
      exact nomatch e
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
      (@finite_k_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Algebra.KObstruction.finite_k_iff.__information_unit
  realizationName := `Reg.D5.S3.Algebra.KObstruction.Finite.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p y => p.2.1 (p.2.1 p.2.2.1 p.2.2.2) y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.KObstruction
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Finite

end Reg.D5.S3.Algebra.KObstruction
