import D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observation of the set of broken edges in the exponent of the leading term, for the count with a
prescribed label at node `0` and for the total count. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges

open _root_.D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset
open LeanInformationAudit

noncomputable section

universe u

private abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun n => Finset (Fin n)) (fun n => Finset (Fin n))

private def actual : Realization signature :=
  realize signature (fun _ _ B => B) (fun e => nomatch e)

private def constant : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, ∅, {0}, ?_⟩
  change (∅ : Finset (Fin 1)) ≠ {0}
  decide

private abbrev initialArena : Arena where
  signature := signature
  Law R := ∀ {F : Type u} [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (σ : Fin n → Equiv.Perm F) (B : Finset (Fin n)) (a : F),
    (Fintype.card F : ℤ) * #{f : Fin n → F | f 0 = a ∧ ∀ i, f (i + 1) ≠ σ i (f i) ↔ i ∈ B} =
      ((Fintype.card F : ℤ) - 1) ^ #(R.readout () n B) +
        (-1) ^ #B * (if Fin.foldl n (fun x i => σ i x) a = a then (Fintype.card F : ℤ) - 1 else -1)

private theorem initial_rejected : ¬ initialArena.{u}.Law constant := by
  intro law
  have h := law (F := ULift.{u} (Fin 3)) (n := 1) 1 {0} ⟨0⟩
  rw [card_labellings_broken_exactly_of_initial] at h
  have h' : ((Fintype.card (ULift.{u} (Fin 3)) : ℤ) - 1) ^ #({0} : Finset (Fin 1)) =
      ((Fintype.card (ULift.{u} (Fin 3)) : ℤ) - 1) ^ #(∅ : Finset (Fin 1)) :=
    add_right_cancel h
  norm_num at h'

def initialFamily : Registration initialArena.{u}
    (type_of% @card_labellings_broken_exactly_of_initial.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_labellings_broken_exactly_of_initial, constant, initial_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ initial_rejected
  dependence := depends

def initialRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_labellings_broken_exactly_of_initial.{u}) (Realization signature) Unit Unit where
  unitName := .str ``card_labellings_broken_exactly_of_initial "audit"
  realizationName := ``initialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨initialArena⟩
  objectArena := .source ⟨initialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source initialArena ⟨initialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn",
        "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev countArena : Arena where
  signature := signature
  Law R := ∀ {F : Type u} [Fintype F] [DecidableEq F] {n : ℕ} [NeZero n]
    (σ : Fin n → F → F) (B : Finset (Fin n)),
    (#{f : Fin n → F | ∀ i, f (i + 1) ≠ σ i (f i) ↔ i ∈ B} : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ #(R.readout () n B) +
        (-1) ^ #B * ((#{x : F | Fin.foldl n (fun x i => σ i x) x = x} : ℤ) - 1)

private theorem count_rejected : ¬ countArena.{u}.Law constant := by
  intro law
  have h := law (F := ULift.{u} (Fin 3)) (n := 1) (fun _ => id) {0}
  rw [card_labellings_broken_exactly] at h
  have h' : ((Fintype.card (ULift.{u} (Fin 3)) : ℤ) - 1) ^ #({0} : Finset (Fin 1)) =
      ((Fintype.card (ULift.{u} (Fin 3)) : ℤ) - 1) ^ #(∅ : Finset (Fin 1)) :=
    add_right_cancel h
  norm_num at h'

def countFamily : Registration countArena.{u}
    (type_of% @card_labellings_broken_exactly.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_labellings_broken_exactly, constant, count_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ count_rejected
  dependence := depends

def countRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_labellings_broken_exactly.{u}) (Realization signature) Unit Unit where
  unitName := .str ``card_labellings_broken_exactly "audit"
  realizationName := ``countFamily
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg",
        "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.PermutationRingBrokenEdges
