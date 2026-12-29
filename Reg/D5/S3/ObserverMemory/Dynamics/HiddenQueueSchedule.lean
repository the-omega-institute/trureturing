import D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift

namespace Reg.D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule

open _root_.D5.S3.ObserverMemory.Dynamics.HiddenQueue
open _root_.D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v

private theorem one_ne_zero_lifted : (1 : ULift.{v} (ZMod 2)) ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg ULift.down h)

namespace Compatibility

set_option linter.checkUnivs false in
private abbrev Params := Σ _I : Type u, Type v
private abbrev Tables (P : Params.{u,v}) := P.1 → P.2

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v} Tables Tables

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig.{u,v} :=
  realize sig (fun _ _ x => Classical.choice ⟨x⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] (l : List I)
    (truth other rows : I → A) (frames : A × A) (q q' : List A)
    (_ : l.length ≤ q.length) (_ : l.length ≤ q'.length),
    run truth l ⟨rows, frames, q⟩ = run other l ⟨rows, frames, q'⟩ ↔
      q'.take l.length = l.zipWith (fun i a => a + truth i - other i) q ∧
      q'.drop l.length = q.drop l.length ∧
      paritySums (l.map truth) = paritySums (l.map (R.readout () ⟨I,A⟩ other))

private theorem bad : ¬ arena.{u,v}.Law erased.{u,v} := by
  intro h
  let I := ULift.{u} Unit
  let A := ULift.{v} (ZMod 2)
  let t : I → A := fun _ => 1
  have hz := (h [⟨()⟩] (0 : I → A) 0 0 0 [0] [0] (by decide) (by decide)).mp rfl
  have ho := (h [⟨()⟩] t t 0 0 [0] [0] (by decide) (by decide)).mp rfl
  have hz' := congrArg Prod.fst hz.2.2
  have ho' := congrArg Prod.fst ho.2.2
  simp only [List.map_cons, List.map_nil, paritySums, add_zero] at hz' ho'
  change (0 : A) = erased.{u,v}.readout () ⟨I,A⟩ 0 ⟨()⟩ at hz'
  change (1 : A) = erased.{u,v}.readout () ⟨I,A⟩ t ⟨()⟩ at ho'
  exact one_ne_zero_lifted (ho'.trans hz'.symm)

def source : Registration arena.{u,v} (type_of% @schedule_compatible_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schedule_compatible_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    let P : Params.{u,v} := ⟨ULift.{u} Unit, ULift.{v} (ZMod 2)⟩
    refine ⟨P, (fun _ => 1), (fun _ => 0), ?_⟩
    intro h
    exact one_ne_zero_lifted (congrFun h ⟨()⟩)

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schedule_compatible_iff.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``schedule_compatible_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Compatibility

namespace Sparse

private abbrev sig := signature (Type u) Set Set

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ S => S) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} (l : List I) (rows : I → ZMod 2) (frames : ZMod 2 × ZMod 2)
    (L b : ℕ) (_ : l.length ≤ L) (S : Set I),
    Recovers l rows frames L b S ↔
      ∀ d : I → ZMod 2, paritySums (l.map d) = 0 →
        (∃ i ∈ R.readout () I S, d i ≠ 0) → 2 * b < (l.map d).count 1

private theorem bad : ¬ arena.{u}.Law erased.{u} := by
  intro h
  let I := ULift.{u} Unit
  have hr := (h (I := I) [] 0 0 0 0 (by decide) Set.univ).mpr
    (fun _ _ ⟨_, hi, _⟩ => hi.elim)
  have hh := hr (fun _ => 1) 0 [] [] rfl rfl (by decide) (by decide) rfl ⟨()⟩ trivial
  exact one_ne_zero hh

def source : Registration arena.{u} (type_of% @sparse_recovery_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sparse_recovery_iff.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    exact ⟨ULift.{u} Unit, ∅, Set.univ, Set.empty_ne_univ⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sparse_recovery_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``sparse_recovery_iff "audit"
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
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "body", "domain", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sparse

namespace Row

private abbrev sig := signature (Type u) id id

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ i => i) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ i => Classical.choice ⟨i⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [Finite I] [DecidableEq I] (l : List I)
    (truth rows : I → ZMod 2) (frames : ZMod 2 × ZMod 2) (q : List (ZMod 2))
    (_ : l.length ≤ q.length) (i : I),
    (∀ other q', l.length ≤ q'.length →
      run truth l ⟨rows, frames, q⟩ = run other l ⟨rows, frames, q'⟩ → truth i = other i) ↔
      Pi.single (R.readout () I i) 1 ∈ Submodule.span (ZMod 2)
        ({(visitParityVectors l).1, (visitParityVectors l).2} : Set (I → ZMod 2))

private theorem bad : ¬ arena.{u}.Law erased.{u} := by
  intro h
  let I := ULift.{u} Bool
  let _ : DecidableEq I := inferInstanceAs (DecidableEq (ULift.{u} Bool))
  let j : I := Classical.choice ⟨⟨false⟩⟩
  let i : I := ⟨!j.down⟩
  have hij : i ≠ j := by
    intro he
    have hh : (!j.down) = j.down := congrArg ULift.down he
    cases j.down <;> simp at hh
  have herase : erased.{u}.readout () I i = j := rfl
  let d : I → ZMod 2 := Pi.single i 1
  have hd : d j = 0 := Pi.single_eq_of_ne hij.symm 1
  have hv : (visitParityVectors [j]).1 = (Pi.single j 1 : I → ZMod 2) := by
    funext k
    change (paritySums ([j].map (Pi.single k 1 : I → ZMod 2))).1 = _
    simp only [List.map_cons, List.map_nil, paritySums, add_zero]
    by_cases hkj : k = j
    · subst k; rfl
    · simp [Pi.single_eq_of_ne (Ne.symm hkj), Pi.single_eq_of_ne hkj]
  have hmem : Pi.single (erased.{u}.readout () I i) 1 ∈ Submodule.span (ZMod 2)
      ({(visitParityVectors [j]).1, (visitParityVectors [j]).2} : Set (I → ZMod 2)) := by
    rw [herase, ← hv]
    exact Submodule.subset_span (by simp)
  have hr := (h [j] (0 : I → ZMod 2) 0 0 [0] (by decide) i).mpr hmem
  have he := (schedule_compatible_iff [j] (0 : I → ZMod 2) d 0 0 [0] [0]
    (by decide) (by decide)).mpr (by simp [hd, paritySums])
  have hh := hr d [0] (by decide) he
  simp [d] at hh

def source : Registration arena.{u} (type_of% @recoverable_row_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@recoverable_row_iff.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨ULift.{u} Bool, ⟨false⟩, ⟨true⟩, ?_⟩
    change (ULift.up false : ULift.{u} Bool) ≠ ULift.up true
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recoverable_row_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``recoverable_row_iff "audit"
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
  readout := some (realize sig (fun _ _ B => B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Row

end

end Reg.D5.S3.ObserverMemory.Dynamics.HiddenQueueSchedule
