import D5.S3.ObserverMemory.Dynamics.ScheduledQueue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic

/-! Readout audits for the inclusive zero window, first-pass schedule, and exact count. -/

open _root_.D5.S3.ObserverMemory.Dynamics.ScheduledQueue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.ObserverMemory.Dynamics.ScheduledQueue

universe u v
noncomputable section

namespace Window

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ I : Type u, Σ A : Type v, Σ _ : AddCommGroup A,
    Σ n : ℕ, Σ _ : Bool, Σ _ : ℕ → I, Σ _ : State I A n, ℕ

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v} (fun _ => ℕ) (fun P => P.1 → P.2.1)

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ ⟨I,A,G,n,d,addr,s,t⟩ k =>
    (@evolve I A G n d addr (t+k) s).1) (fun e => nomatch e)

private def rejected : Realization sig.{u,v} :=
  realize sig (fun _ ⟨_,_,G,_,_,_,_,_⟩ _ => letI := G; 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {I : Type u} {A : Type v} [G : AddCommGroup A] {n : ℕ} (d : Bool)
    (addr : ℕ → I) (s : State I A n) (t h : ℕ) (hh : h ≤ n + 1),
    (∀ k ≤ h, R.readout () ⟨I,A,G,n,d,addr,s,t⟩ k = 0) ↔
      observation d addr t h hh s = 0

private abbrev Label := ULift.{u} Unit
private abbrev Value := ULift.{v} (ZMod 2)
private def addr : ℕ → Label := fun _ => ⟨()⟩
private def testState : State Label Value 0 := (fun _ => 1, 0)

private theorem lifted_one_ne_zero : (1 : Value) ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg ULift.down h)

private theorem bad : ¬ arena.{u,v}.Law rejected.{u,v} := by
  intro H
  have he := (H false addr.{u} testState.{u,v} 0 0 (by decide)).mp (fun _ _ => rfl)
  exact lifted_one_ne_zero (congrFun (congrArg Prod.fst he) ⟨()⟩)

def source : Registration arena.{u,v} (type_of% @zero_window_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zero_window_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    refine ⟨⟨Label,Value,inferInstance,0,false,addr,testState,0⟩,0,1,?_⟩
    intro he
    have h := congrFun he ⟨()⟩
    change (1 : Value) = (step false (addr.{u} 0) testState.{u,v}).1 ⟨()⟩ at h
    simp [step, addr, testState] at h

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@zero_window_iff.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``zero_window_iff "audit"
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
  readout := some (realize sig (fun _ ⟨I,A,G,n,d,addr,s,t⟩ k =>
    (@evolve I A G n d addr (t+k) s).1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.ScheduledQueue
    definition := none
    coordinates := #[0,1,3,4,5,6,7]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "fn","arg","body","body","fn","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Window

namespace FirstPass

private abbrev Params := Σ I : Type u, ℕ → I
private abbrev sig := signature Params.{u} (fun _ => ℕ) (fun P => P.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ P k => P.2 k) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ P _ => P.2 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] {n : ℕ} [Nontrivial A]
    (d : Bool) (addr : ℕ → I) (t h : ℕ), t + h ≤ n + 1 → (
    (∃ q : Fin (n + 1) → A, Good d addr t h q) ↔
      ∀ j : I, ∃ k < t, R.readout () ⟨I,addr⟩ k = j)

private abbrev Label := ULift.{u} (Fin 2)
private abbrev Value := ULift.{v} (ZMod 2)
private def addr (k : ℕ) : Label := ⟨Fin.ofNat 2 k⟩

private theorem covers : ∀ j : Label.{u}, ∃ k < 2, addr k = j := by
  rintro ⟨j⟩
  refine ⟨j.val,j.isLt,?_⟩
  apply ULift.ext
  exact Fin.ofNat_val_eq_self j

private theorem bad : ¬ arena.{u,v}.Law rejected.{u} := by
  intro H
  have hex := (@exists_good_before_return_iff Label Value _ 1 _ false addr 2 0
    (by decide)).mpr covers
  obtain ⟨k,_,hk⟩ := (H (A := Value) (n := 1) false addr 2 0 (by decide)).mp hex ⟨1⟩
  have hn : addr.{u} 0 ≠ ⟨1⟩ := by decide
  exact hn hk

def source : Registration arena.{u,v} (type_of% @exists_good_before_return_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_good_before_return_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    refine ⟨⟨Label,addr⟩,0,1,?_⟩
    change addr 0 ≠ addr 1
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exists_good_before_return_iff.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``exists_good_before_return_iff "audit"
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
  readout := some (realize sig (fun _ P k => P.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.ScheduledQueue
    definition := none
    coordinates := #[0,6]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "arg","body","arg","body","arg","fn","arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FirstPass

namespace Count

private abbrev Params := Σ _ : Type u, ℕ
private abbrev sig := signature Params.{u} (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ P h => P.2 + 1 - Nat.card P.1 - h) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] {n : ℕ} [Finite I] [Finite A]
    [Nontrivial A] (d : Bool) (addr : ℕ → I) (t h : ℕ), h ≤ n + 1 →
    ((∃ q : Fin (n + 1) → A, Good d addr t h q) ↔ Good (A := A) (n := n) d addr t h 0) ∧
    (Good (A := A) (n := n) d addr t h 0 → Nat.card I + h ≤ n + 1 ∧
      Nat.card {q : Fin (n + 1) → A // Good d addr t h q} =
        Nat.card A ^ R.readout () ⟨I,n⟩ h) ∧
    (¬ Good (A := A) (n := n) d addr t h 0 →
      Nat.card {q : Fin (n + 1) → A // Good d addr t h q} = 0)

private abbrev Label := ULift.{u} Unit
private abbrev Value := ULift.{v} (ZMod 2)
private def addr : ℕ → Label := fun _ => ⟨()⟩

private theorem bad : ¬ arena.{u,v}.Law rejected.{u} := by
  intro H
  have ht := (@card_good Label Value _ 1 _ _ _ false addr 1 0 (by decide))
  have he := (@exists_good_before_return_iff Label Value _ 1 _ false addr 1 0
    (by decide)).mpr (fun j => ⟨0, by decide, Subsingleton.elim _ _⟩)
  have hz := ht.1.mp he
  have actualCard := (ht.2.1 hz).2
  have wrong := ((H (A := Value) (n := 1) false addr 1 0 (by decide)).2.1 hz).2
  rw [actualCard] at wrong
  change Nat.card Value ^ (1 + 1 - Nat.card Label - 0) = 1 at wrong
  simp at wrong

def source : Registration arena.{u,v} (type_of% @card_good.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_good, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    refine ⟨⟨Label,1⟩,0,1,?_⟩
    change 1 + 1 - Nat.card Label - 0 ≠ 1 + 1 - Nat.card Label - 1
    simp

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_good.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``card_good "audit"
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
  readout := some (realize sig (fun _ P h => P.2 + 1 - Nat.card P.1 - h) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.ScheduledQueue
    definition := none
    coordinates := #[0,3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body",
        "body","body","arg","fn","arg","body","arg","arg","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

end
end Reg.D5.S3.ObserverMemory.Dynamics.ScheduledQueue
