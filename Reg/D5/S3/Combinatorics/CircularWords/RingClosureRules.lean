import D5.S3.Combinatorics.CircularWords.RingClosureRules
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observations of the set of positions in the hypothesis that it is nonempty. -/

namespace Reg.D5.S3.Combinatorics.CircularWords.RingClosureRules

open _root_.D5.S3.Combinatorics.CircularWords.RingClosureRules
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun n => Set (ZMod n)) (fun n => Set (ZMod n))

private def actual : Realization signature :=
  realize signature (fun _ _ Y => Y) (fun e => nomatch e)

private def whole : Realization signature :=
  realize signature (fun _ _ _ => Set.univ) (fun e => nomatch e)

private theorem depends : ObservationalDependence signature actual := by
  intro _
  exact ⟨1, ∅, Set.univ, Set.empty_ne_univ⟩

private abbrev ringArena : Arena where
  signature := signature
  Law obs := ∀ (n : ℕ) [NeZero n] (Y : Set (ZMod n)) (_ : (obs.readout () n Y).Nonempty)
    (_ : ∀ i, i ∈ Y → i + 1 ∈ Y ∨ i + 2 ∈ Y)
    (_ : ∀ i, i ∈ Y → i + 2 ∈ Y → i + 1 ∈ Y ∨ i + 3 ∈ Y),
    List.TFAE [
      Y = Set.univ,
      ∀ i, i ∈ Y → i + 1 ∈ Y → i + 2 ∈ Y,
      ∀ i, i ∈ Y → i + 3 ∈ Y → i + 1 ∈ Y,
      ∀ i, i ∈ Y → i + 1 ∈ Y → i + 3 ∈ Y → i + 4 ∈ Y → i + 2 ∈ Y]

/-- The empty set obeys all the rules, so nonemptiness must be read from the set itself. -/
private theorem whole_rejected : ¬ ringArena.Law whole := by
  intro law
  have h := (law 1 ∅ Set.univ_nonempty (fun _ hi => absurd hi (Set.notMem_empty _))
    (fun _ hi => absurd hi (Set.notMem_empty _))).out 1 2
  exact Set.empty_ne_univ (h.2 fun _ hi => absurd hi (Set.notMem_empty _))

def ringSource : Registration ringArena (type_of% @ring_closure_tfae) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ring_closure_tfae, whole, whole_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ whole_rejected
  dependence := depends

private abbrev classificationArena : Arena where
  signature := signature
  Law obs := ∀ (n : ℕ) [NeZero n] (Y : Set (ZMod n)) (_ : (obs.readout () n Y).Nonempty),
    ((∀ i, i ∈ Y → i + 1 ∈ Y ∨ i + 2 ∈ Y) ∧ (∀ i, i ∈ Y → i + 2 ∈ Y → i + 3 ∈ Y)) ↔
      Y = Set.univ ∨ ∃ (h : 3 ∣ n) (c : ZMod 3), Y = {i | ZMod.castHom h (ZMod 3) i ≠ c}

/-- The empty set has both properties and is neither the whole ring nor, for one position, the
complement of a residue class modulo three. -/
private theorem classification_rejected : ¬ classificationArena.Law whole := by
  intro law
  rcases (law 1 ∅ Set.univ_nonempty).1 ⟨fun _ hi => absurd hi (Set.notMem_empty _),
    fun _ hi => absurd hi (Set.notMem_empty _)⟩ with h | ⟨h, _⟩
  · exact Set.empty_ne_univ h
  · exact absurd h (by decide)

def classificationSource :
    Registration classificationArena (type_of% @ring_closure_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ring_closure_classification, whole, classification_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ classification_rejected
  dependence := depends

def ringAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ring_closure_tfae) (Realization signature) Unit Unit where
  unitName := .str ``ring_closure_tfae "audit"
  realizationName := ``ringSource
  realizationSource := none
  generated := false
  arena := .source ⟨ringArena⟩
  objectArena := .source ⟨ringArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source ringArena ⟨ringSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ Y => Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.CircularWords.RingClosureRules
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def classificationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ring_closure_classification) (Realization signature) Unit Unit where
  unitName := .str ``ring_closure_classification "audit"
  realizationName := ``classificationSource
  realizationSource := none
  generated := false
  arena := .source ⟨classificationArena⟩
  objectArena := .source ⟨classificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classificationArena ⟨classificationSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ Y => Y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.CircularWords.RingClosureRules
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.CircularWords.RingClosureRules
