import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.CopsAndRobbers.CopExtension

open LeanInformationAudit SimpleGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.CopsAndRobbers.CopExtension

open _root_.CopExtension

universe u

abbrev signature : Signature where
  Params := Type u
  State V := SimpleGraph V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ V := SimpleGraph V
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ _ G => G) (fun a => nomatch a)

def disconnected : Realization signature.{u} :=
  realize signature (fun _ _ _ => ⊥) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} (G : SimpleGraph V) {k : ℕ} {part : V → Fin k},
    0 < k → Function.Surjective part → CliqueClasses G part →
    EscapeInUnoccupiedClass G part →
    (R.readout () V G).Connected ∧ ∀ m, m < k → ¬ CanForceCapture G m

private theorem rejects_disconnected : ¬ arena.{u}.Law disconnected.{u} := by
  let V := ULift.{u} (Fin 2)
  let : Nontrivial V := ⟨⟨⟨0⟩, ⟨1⟩, fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)⟩⟩
  let G : SimpleGraph V := ⊤
  let part : V → Fin 1 := fun _ => 0
  have hpart : Function.Surjective part := fun i => ⟨⟨0⟩, Subsingleton.elim _ i⟩
  have hclique : CliqueClasses G part := by
    classical
    intro u v _
    exact (em (u = v)).elim Or.inl fun hne => Or.inr hne
  have hext : EscapeInUnoccupiedClass G part := by
    intro m hm cops r target _ _
    have hm0 : m = 0 := by omega
    subst m
    exact ⟨r, Subsingleton.elim _ _, Or.inl rfl, fun i => i.elim0⟩
  intro h
  exact not_connected_bot (h G (by decide : 0 < 1) hpart hclique hext).1

private theorem actual_depends : ObservationalDependence signature.{u} actual.{u} := by
  rintro ⟨⟩
  let V := ULift.{u} (Fin 2)
  let : Nonempty V := ⟨⟨0⟩⟩
  let : Nontrivial V := ⟨⟨⟨0⟩, ⟨1⟩, fun h => (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)⟩⟩
  refine ⟨V, ⊤, ⊥, ?_⟩
  intro h
  change (⊤ : SimpleGraph V) = ⊥ at h
  apply (not_connected_bot (V := V))
  rw [← h]
  exact connected_top

def source_registration : Registration arena.{u} (type_of% (@connected_and_no_small_capture.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@connected_and_no_small_capture.{u}, disconnected, rejects_disconnected⟩
  sensitivity := by
    refine ⟨fun i => ⟨disconnected, ?_, rfl, rejects_disconnected⟩, fun a => nomatch a⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  dependence := actual_depends

def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@connected_and_no_small_capture.{u}) (Realization signature.{u}) Unit Unit where
  unitName := Lean.Name.str ``connected_and_no_small_capture "__information_unit"
  realizationName := ``source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u} (fun _ _ G => G) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CopsAndRobbers.CopExtension
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.CopsAndRobbers.CopExtension
