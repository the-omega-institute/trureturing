import D5.S3.ObserverMemory.Dynamics.HiddenQueue
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Group.ULift
import Mathlib.Data.ZMod.Basic

/-! Source audits for compatibility, the finite count, and a single-row value. -/

open _root_.D5.S3.ObserverMemory.Dynamics.HiddenQueue
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.ObserverMemory.Dynamics.HiddenQueue

universe u v
noncomputable section

private abbrev Label (m : ℕ) := ULift.{u} (Fin m)
private abbrev Value := ULift.{v} (ZMod 2)
private def visit (m : ℕ) : Fin m ≃ Label.{u} m := Equiv.ulift.symm
private def ones {m : ℕ} : Label.{u} m → Value.{v} := fun _ => 1
private theorem one_ne_zero_lifted : (1 : Value.{v}) ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (congrArg ULift.down h)

namespace Compatibility

set_option linter.checkUnivs false in
private abbrev Params :=
  Σ I : Type u, Σ A : Type v, Σ _ : AddCommGroup A, Σ m : ℕ, Fin m ≃ I

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v} (fun P => P.1 → P.2.1) (fun P => P.2.1 × P.2.1)

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ ⟨_,A,G,_,order⟩ other =>
    @paritySums A G (List.ofFn (other ∘ order))) (fun e => nomatch e)

private def rejected : Realization sig.{u,v} :=
  realize sig (fun _ ⟨_,_,G,_,_⟩ _ => letI := G; 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {I : Type u} {A : Type v} [G : AddCommGroup A] {m : ℕ} (order : Fin m ≃ I)
    (truth other rows : I → A) (frames : A × A) (incoming : I → A) (rest : List A)
    (q : (I → A) × List A),
    finalState order other rows frames q.1 q.2 = finalState order truth rows frames incoming rest ↔
    q = ((fun i => truth i + incoming i - other i), rest) ∧
      R.readout () ⟨I,A,G,m,order⟩ other = paritySums (List.ofFn (truth ∘ order))

private theorem bad : ¬ arena.{u,v}.Law rejected.{u,v} := by
  intro H
  have he := (H (visit.{u} 1) ones.{u,v} ones 0 0 0 [] (0,[])).mp rfl
  have he' := congrArg Prod.fst he.2
  change (0 : Value.{v}) = (paritySums (List.ofFn (ones.{u,v} ∘ visit.{u} 1))).1 at he'
  apply one_ne_zero_lifted.{v}
  simpa [List.ofFn_succ, paritySums, ones] using he'.symm

def source : Registration arena.{u,v} (type_of% @compatible_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compatible_iff,rejected,bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    refine ⟨⟨Label 1, Value, inferInstance, 1, visit 1⟩,0,ones,?_⟩
    intro he
    have h := congrArg Prod.fst he
    change (paritySums (List.ofFn ((0 : Label.{u} 1 → Value.{v}) ∘ visit 1))).1 =
      (paritySums (List.ofFn (ones.{u,v} ∘ visit 1))).1 at h
    apply one_ne_zero_lifted.{v}
    simpa [List.ofFn_succ, paritySums, ones] using h.symm

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@compatible_iff.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``compatible_iff "audit"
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
  readout := some (realize sig (fun _ ⟨_,A,G,_,order⟩ other =>
    @paritySums A G (List.ofFn (other ∘ order))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueue
    definition := none
    coordinates := #[0,1,3,4]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body",
        "arg","arg","fn","arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Compatibility

namespace Count

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ m => m - 2) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] {m : ℕ} (order : Fin m ≃ I)
    (truth rows : I → A) (frames : A × A) (incoming : I → A) (rest : List A),
    Nat.card {other // Fits order truth rows frames incoming rest other} =
      Nat.card A ^ R.readout () () m

private theorem bad : ¬ arena.{u,v}.Law rejected := by
  intro H
  have hb := H (visit.{u} 3) ones.{u,v} 0 0 0 []
  have hc := card_fits (visit.{u} 3) ones.{u,v} 0 0 0 []
  rw [hc] at hb
  change Nat.card Value.{v} ^ (3 - 2) = Nat.card Value.{v} ^ 0 at hb
  simp at hb

def source : Registration arena.{u,v} (type_of% @card_fits.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_fits,rejected,bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    refine ⟨(),0,3,?_⟩
    change (0 : ℕ) - 2 ≠ 3 - 2
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_fits.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``card_fits "audit"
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
  readout := some (realize sig (fun _ _ m => m - 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueue
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","arg","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

namespace Value

private abbrev sig := signature ℕ Fin (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ j => j.val % 2) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] {m : ℕ} (order : Fin m ≃ I)
    (truth rows : I → A) (frames : A × A) (incoming : I → A) (rest : List A) (j : Fin m) (a : A),
    (∃ other, Fits order truth rows frames incoming rest other ∧ other (order j) = a) ↔
      a = truth (order j) ∨ ∃ k : Fin m, k ≠ j ∧ k.val % 2 = R.readout () m j

private theorem bad : ¬ arena.{u,v}.Law rejected := by
  intro H
  have hd := (H (A := Value.{v}) (visit.{u} 3) 0 0 0 0 [] 1 1).mpr
    (Or.inr ⟨0,by decide,rfl⟩)
  have he := (fits_value_iff (A := Value.{v}) (visit.{u} 3) 0 0 0 0 [] 1 1).mp hd
  rcases he with ht | ⟨k,hk,hp⟩
  · exact one_ne_zero_lifted ht
  · have contra : ∀ k : Fin 3, k.val % 2 = (1 : Fin 3).val % 2 → k = 1 := by decide
    exact hk (contra k hp)

def source : Registration arena.{u,v} (type_of% @fits_value_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fits_value_iff,rejected,bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    refine ⟨2,0,1,?_⟩
    change (0 : ℕ) % 2 ≠ 1 % 2
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@fits_value_iff.{u,v}) (Realization sig) Unit Unit where
  unitName := .str ``fits_value_iff "audit"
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
  readout := some (realize sig (fun _ _ j => j.val % 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueue
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body","body",
        "arg","arg","arg","body","arg","arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Value

end
end Reg.D5.S3.ObserverMemory.Dynamics.HiddenQueue
