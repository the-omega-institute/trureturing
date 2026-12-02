import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts

/-! Source-bound audit of compatible paired choices. -/

namespace Reg.D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts
open Finset

noncomputable section
universe u

abbrev signature : Signature where
  Params := Σ α : Type u, Σ _ : DecidableEq α, Finset α
  State p := Finset p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (Finset p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p B => @compatible p.1 p.2.1 p.2.2 B) (fun e => nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {α : Type u} [d : DecidableEq α] {A B S : Finset α},
    S ∈ R.readout () ⟨α, d, A⟩ B ↔ ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ ({a,b} : Finset α) = S

private def a : ULift.{u} Bool := ⟨false⟩
private def b : ULift.{u} Bool := ⟨true⟩

private theorem hab : a.{u} ≠ b.{u} := by
  intro h
  exact Bool.false_ne_true (congrArg ULift.down h)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  apply notMem_empty ({a,b} : Finset (ULift.{u} Bool))
  exact (h (A := {a}) (B := {b}) (S := {a,b})).mpr
    ⟨a, mem_singleton_self _, b, mem_singleton_self _, hab, rfl⟩

def source_registration : Registration arena.{u} (type_of% @mem_compatible.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_compatible.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    refine ⟨⟨ULift.{u} Bool, inferInstance, {a}⟩, {b}, ∅, ?_⟩
    intro h
    have hp : ({a,b} : Finset (ULift.{u} Bool)) ∈ compatible {a} {b} :=
      mem_compatible.mpr ⟨a, mem_singleton_self _, b, mem_singleton_self _, hab, rfl⟩
    change compatible {a} {b} = compatible {a} ∅ at h
    have hz : ({a,b} : Finset (ULift.{u} Bool)) ∈ compatible {a} ∅ :=
      h ▸ hp
    obtain ⟨_, _, y, hy, _, _⟩ := mem_compatible.mp hz
    exact notMem_empty y hy

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_compatible.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts.compatibleUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p B => @compatible p.1 p.2.1 p.2.2 B)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Reliability.TwoEdgeCuts
