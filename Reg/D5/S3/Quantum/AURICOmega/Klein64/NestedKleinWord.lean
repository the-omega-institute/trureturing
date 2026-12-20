import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord

open _root_.NestedKleinWord
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Word := BitVec 64

abbrev signature (P : Type) : Signature where
  Params := P
  State _ := Word
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Word
  Anchor := Empty
  finiteAnchor := inferInstance

namespace Ten

def actual : Realization (signature Unit) :=
  realize _ (fun _ _ w => zoom^[10] w) (fun e => nomatch e)

def erased : Realization (signature Unit) :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature Unit
  Law r := ∀ w : Word, r.readout () () w = w &&& mask60

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : (0 : Word) ≠ 1) (h 1)

private theorem actual_depends : ObservationalDependence (signature Unit) actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change zoom^[10] (0 : Word) ≠ zoom^[10] (1 : Word)
  rw [zoom_ten, zoom_ten]
  decide

def family : Registration arena (type_of% @zoom_ten) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zoom_ten, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@zoom_ten) (Realization (signature Unit)) Unit Unit where
  unitName := `NestedKleinWord.zoom_ten.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord.Ten.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit) (fun _ _ w => zoom^[10] w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ten

namespace Fixed

def actual : Realization (signature Unit) :=
  realize _ (fun _ _ w => zoom w) (fun e => nomatch e)

def erased : Realization (signature Unit) :=
  realize _ (fun _ _ w => w) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature Unit
  Law r := ∀ w : Word, r.readout () () w = w ↔ ∃ seed : BitVec 6, w = alternating seed

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have zeroFixed := (fixed_word_iff 0).mpr ((h 0).mp rfl)
  exact (by decide : zoom 0 ≠ 0) zeroFixed

private theorem actual_depends : ObservationalDependence (signature Unit) actual := by
  intro role
  cases role
  exact ⟨(), 0, 1, by decide⟩

def family : Registration arena (type_of% @fixed_word_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_word_iff, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@fixed_word_iff) (Realization (signature Unit)) Unit Unit where
  unitName := `NestedKleinWord.fixed_word_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord.Fixed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Unit) (fun _ _ w => zoom w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Fixed

namespace Iterates

def actual : Realization (signature Nat) :=
  realize _ (fun _ k w => zoom^[k] w) (fun e => nomatch e)

def erased : Realization (signature Nat) :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature Nat
  Law r := ∀ (k : Nat) (s : BitVec 6), r.readout () k (alternating s) = alternating s

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : (0 : Word) ≠ alternating 21) (h 0 21)

private theorem actual_depends : ObservationalDependence (signature Nat) actual := by
  intro role
  cases role
  exact ⟨0, 0, 1, by decide⟩

def family : Registration arena (type_of% @all_iterations_fixed) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨all_iterations_fixed, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@all_iterations_fixed) (Realization (signature Nat)) Unit Unit where
  unitName := `NestedKleinWord.all_iterations_fixed.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord.Iterates.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (signature Nat) (fun _ k w => zoom^[k] w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Iterates

namespace Rejoin

abbrev cutSignature : Signature where
  Params := Nat
  State _ := Word × Word
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Word
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization (cutSignature) :=
  realize _ (fun _ n parts => rejoin n parts) (fun e => nomatch e)

def erased : Realization (cutSignature) :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := cutSignature
  Law r := ∀ (w : Word) (n : Nat), n ≤ 10 → r.readout () n (split w n) = w &&& mask60

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (by decide : (0 : Word) ≠ 1) (h 1 10 (by decide))

private theorem actual_depends : ObservationalDependence (cutSignature) actual := by
  intro role
  cases role
  exact ⟨10, (0,0), (1,0), by decide⟩

def family : Registration arena (type_of% @rejoin_split) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rejoin_split, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@rejoin_split) (Realization (cutSignature)) Unit Unit where
  unitName := `NestedKleinWord.rejoin_split.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord.Rejoin.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (cutSignature) (fun _ n parts => rejoin n parts) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Rejoin

namespace Distinct

private abbrev Cut := {n : Nat // n ≤ 10}

abbrev cutSignature : Signature where
  Params := Word
  State _ := Cut
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Word × Word
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization (cutSignature) :=
  realize _ (fun _ w n => split w n) (fun e => nomatch e)

def erased : Realization (cutSignature) :=
  realize _ (fun _ _ _ => (0, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := cutSignature
  Law r := ∀ w : Word, w.getLsbD 59 = true → Function.Injective (fun n => r.readout () w n)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hCut := h (alternating 21) (by decide) (a₁ := ⟨0, by decide⟩)
    (a₂ := ⟨1, by decide⟩) rfl
  exact (by decide : (0 : Nat) ≠ 1) (congrArg Subtype.val hCut)

private theorem actual_depends : ObservationalDependence (cutSignature) actual := by
  intro role
  cases role
  exact ⟨alternating 21, ⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩

def family : Registration arena (type_of% @split_injective_of_top_bit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨split_injective_of_top_bit, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@split_injective_of_top_bit) (Realization (cutSignature)) Unit Unit where
  unitName := `NestedKleinWord.split_injective_of_top_bit.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord.Distinct.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (cutSignature) (fun _ w n => split w n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Distinct

end Reg.D5.S3.Quantum.AURICOmega.Klein64.NestedKleinWord
