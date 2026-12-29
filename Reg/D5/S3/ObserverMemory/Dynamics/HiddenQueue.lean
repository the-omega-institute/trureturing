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

namespace Visibility

namespace Step

private abbrev sig := signature (Type v) id id

private def actual : Realization sig.{v} :=
  realize sig (fun _ _ q => q) (fun e => nomatch e)

private def erased : Realization sig.{v} :=
  realize sig (fun _ _ q => Classical.choice ⟨q⟩) (fun e => nomatch e)

attribute [local instance] Classical.propDecidable

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] (truth rows : I → A) (i : I)
    (f : A × A) (q : A) (qs : List A),
    step truth i ⟨rows, f, q :: qs⟩ =
      ⟨Function.update rows i (truth i + (show A from R.readout () A q)), (f.2, f.1 + (truth i - rows i)),
        qs ++ [q + (truth i - rows i)]⟩

private theorem bad : ¬ arena.{u,v}.Law erased.{v} := by
  intro h
  let I := ULift.{u} Unit
  let A := Value.{v}
  let i : I := ⟨()⟩
  have compare (a : A) : a = erased.{v}.readout () A a := by
    have hm := (step_cons (0 : I → A) 0 i 0 a []).symm.trans
      (h (0 : I → A) 0 i 0 a [])
    have hr := congrArg (fun s : State I A => s.rows i) hm
    simpa using hr
  exact one_ne_zero_lifted.{v} ((compare 1).trans (compare 0).symm)

def source : Registration arena.{u,v} (type_of% @step_cons.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@step_cons.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨Value.{v}, (1 : Value.{v}), (0 : Value.{v}), one_ne_zero_lifted⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@step_cons.{u,v}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``step_cons "audit"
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
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueue
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "fn", "arg", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Step

set_option linter.checkUnivs false in
private abbrev Params := Σ _I : Type u, Type v
private abbrev Tables (P : Params.{u,v}) := P.1 → P.2

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v} Tables Tables

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig.{u,v} :=
  realize sig (fun _ _ x => Classical.choice ⟨x⟩) (fun e => nomatch e)

private theorem depends (r : Unit) :
    ∃ (P : Params.{u,v}) (x y : Tables P), actual.readout r P x ≠ actual.readout r P y := by
  let P : Params.{u,v} := ⟨ULift.{u} Unit, Value.{v}⟩
  exact ⟨P, fun _ => 1, fun _ => 0, fun h => one_ne_zero_lifted (congrFun h ⟨()⟩)⟩

namespace Parity

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] (l : List I) (x y : I → A),
    paritySums (l.map fun i => x i - y i) =
      paritySums (l.map x) - paritySums (l.map (R.readout () ⟨I,A⟩ y))

private theorem bad : ¬ arena.{u,v}.Law erased.{u,v} := by
  intro h
  let I := ULift.{u} Unit
  let A := Value.{v}
  let i : I := ⟨()⟩
  have compare (t : I → A) : t i = erased.{u,v}.readout () ⟨I,A⟩ t i := by
    have hz := congrArg Prod.fst (h [i] t t)
    simp only [List.map_cons, List.map_nil, paritySums, add_zero, Prod.fst_sub, sub_self] at hz
    exact sub_eq_zero.mp hz.symm
  have hOne := compare (fun _ => 1)
  have hZero := compare (fun _ => 0)
  exact one_ne_zero_lifted.{v} (hOne.trans hZero.symm)

def source : Registration arena.{u,v} (type_of% @paritySums_sub_map.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@paritySums_sub_map.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paritySums_sub_map.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``paritySums_sub_map "audit"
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
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueue
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Parity

namespace Frames

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {I : Type u} {A : Type v} [AddCommGroup A] (l : List I) (x y rows : I → A)
    (f : A × A),
    frameRun (l.map fun i => x i - rows i) f = frameRun (l.map fun i => y i - rows i) f ↔
      paritySums (l.map x) = paritySums (l.map (R.readout () ⟨I,A⟩ y))

private theorem bad : ¬ arena.{u,v}.Law erased.{u,v} := by
  intro h
  let I := ULift.{u} Unit
  let A := Value.{v}
  let i : I := ⟨()⟩
  have compare (t : I → A) : t i = erased.{u,v}.readout () ⟨I,A⟩ t i := by
    have hz := congrArg Prod.fst ((h [i] t t 0 0).mp rfl)
    simpa only [List.map_cons, List.map_nil, paritySums, add_zero] using hz
  have hOne := compare (fun _ => 1)
  have hZero := compare (fun _ => 0)
  exact one_ne_zero_lifted.{v} (hOne.trans hZero.symm)

def source : Registration arena.{u,v} (type_of% @frameRun_eq_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@frameRun_eq_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frameRun_eq_iff.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := .str ``frameRun_eq_iff "audit"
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
    owner := `D5.S3.ObserverMemory.Dynamics.HiddenQueue
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Frames

end Visibility

end
end Reg.D5.S3.ObserverMemory.Dynamics.HiddenQueue
