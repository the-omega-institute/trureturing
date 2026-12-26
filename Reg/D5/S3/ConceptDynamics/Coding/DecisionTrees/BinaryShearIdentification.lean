import D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open _root_.D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification

universe u
noncomputable section

private abbrev Test := ULift.{u} (Fin 3)

private theorem enough : 3 ≤ Fintype.card Test.{u} := by simp [Test]

private def zeroPoint {I : Type u} : State I := fun _ => false
private def onePoint {I : Type u} : State I := fun _ => true

namespace Value
private abbrev sig := signature (Type u) State State

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => zeroPoint) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [Fintype I] (_hI : 3 ≤ Fintype.card I)
    (S : Set (State I)) (a q : State I) (_ha : a ∈ S),
    (∃ recover : (S → State I) → State I,
      (fun f : Model I => f.val q) = recover ∘ Observations S) ↔
      (∀ i, (∀ x ∈ S, x i = a i) → R.readout () I q i = a i) ∧
      (∀ i j, (∀ x ∈ S, (x i ^^ x j) = (a i ^^ a j)) →
        (q i ^^ q j) = (a i ^^ a j))

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro H
  let a : State Test.{u} := zeroPoint
  let q : State Test.{u} := onePoint
  have hs : a ∈ ({a} : Set (State Test.{u})) := rfl
  have hbad := (H enough.{u} {a} a q hs).mpr ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h := ((fixed_output_iff enough.{u} {a} a q hs).mp hbad).1 ⟨0⟩
    (fun x hx => congrFun (Set.mem_singleton_iff.mp hx) ⟨0⟩)
  exact Bool.noConfusion h

def source : Registration arena.{u} (type_of% @fixed_output_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_output_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨Test.{u}, zeroPoint, onePoint, ?_⟩
    intro h
    exact Bool.noConfusion (congrFun h ⟨0⟩)

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fixed_output_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``fixed_output_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "body", "body", "fn", "arg", "fn"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Value

namespace Map
private abbrev sig := signature (Type u) (fun I => Set (State I)) (fun I => Set (State I))

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ S => S) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => Set.univ) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [Fintype I] (_hI : 3 ≤ Fintype.card I)
    (S : Set (State I)) (a : State I) (_ha : a ∈ S),
    Function.Injective (Observations (R.readout () I S)) ↔
      (∀ i, ∃ x ∈ S, x i ≠ a i) ∧
      (∀ i j, i ≠ j → ∃ x ∈ S, (x i ^^ x j) ≠ (a i ^^ a j))

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro H
  let a : State Test.{u} := zeroPoint
  have injective : Function.Injective (Observations (Set.univ : Set (State Test.{u}))) := by
    intro f g h
    apply Subtype.ext
    funext x
    exact congrFun h ⟨x,trivial⟩
  have h := (H enough.{u} {a} a rfl).mp injective
  obtain ⟨x,hx,hne⟩ := h.1 ⟨0⟩
  exact hne (congrFun (Set.mem_singleton_iff.mp hx) ⟨0⟩)

def source : Registration arena.{u} (type_of% @fixed_identifiability_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_identifiability_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    refine ⟨Test.{u}, ∅, Set.univ, ?_⟩
    intro h
    have hm : (zeroPoint : State Test.{u}) ∈ (Set.univ : Set (State Test.{u})) := trivial
    change (∅ : Set (State Test.{u})) = Set.univ at h
    rw [← h] at hm
    exact hm

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fixed_identifiability_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``fixed_identifiability_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Map

namespace Budget
private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ n => n) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] (_hI : 3 ≤ Fintype.card I) (m : ℕ),
    ((∃ P : Protocol I, (∀ f : Model I, (transcript P f).length ≤ m) ∧
      Function.Injective (transcript P)) ↔ Fintype.card I < 2 ^ (R.readout () () m - 1)) ∧
    ((∃ xs : List (State I), xs.length ≤ m ∧ Function.Injective (transcript (fixed xs))) ↔
      Fintype.card I < 2 ^ (m - 1))

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro H
  have hc : Fintype.card Test.{u} < 2 ^ (3 - 1) := by simp [Test]
  have hp := (sharp_budget enough.{u} 3).1.mpr hc
  have h := (H enough.{u} 3).1.mp hp
  change Fintype.card Test.{u} < 2 ^ (0 - 1) at h
  simp [Test] at h

def source : Registration arena.{u} (type_of% @sharp_budget.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_budget, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(),0,1,Nat.zero_ne_one⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_budget.{u}) (Realization sig) Unit Unit where
  unitName := .str ``sharp_budget "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Budget

end

end Reg.D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification
