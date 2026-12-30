import D5.S3.ObserverMemory.Dynamics.SwapQueueReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ZMod

/-! Exact-source registrations for the swap queue trace, retained readout and unknown gates. -/

namespace Reg.D5.S3.ObserverMemory.Dynamics.SwapQueueReadout

open _root_.D5.S3.ObserverMemory.Dynamics.SwapQueueReadout
open _root_.D5.S3.ObserverMemory.Dynamics.HiddenQueue (State frameRun)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false
universe u v
noncomputable section

namespace Trace

private abbrev sig := signature (Type v) List List

private def actual : Realization sig.{v} := realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig.{v} := realize sig (fun _ _ _ => []) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {A : Type v} [DecidableEq I] [AddCommGroup A]
    (truth : I → A) (l : List I) (gates : I → A) (frames : A × A)
    (incoming : Fin l.length → A) (rest : List A),
    let result := trace truth l gates incoming
    run truth l ⟨gates, frames, List.ofFn incoming ++ R.readout () A rest⟩ =
      ⟨result.2, frameRun (List.ofFn result.1) frames, rest ++ List.ofFn result.1⟩

private theorem bad : ¬ arena.{u,v}.Law erased.{v} := by
  intro h
  let I := ULift.{u} Unit
  let A := ULift.{v} (ZMod 2)
  have hh := h (0 : I → A) [] 0 (0, 0) 0 [0]
  have e := congrArg (State.queue : State I A → List A) hh
  change ([] : List A) = [0] ++ List.ofFn (Fin.elim0 : Fin 0 → A) at e
  simp only [List.ofFn_zero, List.append_nil] at e
  have hlen := congrArg List.length e
  exact (by decide : (0 : ℕ) ≠ 1) hlen

def source : Registration arena.{u,v} (type_of% @run_trace.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@run_trace.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨PUnit.{v+1}, [], [PUnit.unit], (by simp [actual, realize])⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@run_trace.{u,v}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``run_trace "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.SwapQueueReadout
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Trace

namespace Recovery

private abbrev Params := Σ I : Type u, List I

private abbrev targets (p : Params.{u}) := Set (Visited p.2)

private abbrev sig := signature Params.{u} targets targets

private def actual : Realization sig.{u} := realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig.{u} := realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} {A : Type v} [DecidableEq I] [AddCommGroup A] [Nontrivial A]
    (l : List I) (gates : I → A) (frames : A × A) {r : ℕ}
    (mask : Retained I l.length r) (S : Set (Visited l)),
    (∃ decode : Readout mask A → (S → A),
      ∀ w : World l r A, ∀ i : S, decode (observe mask (finalState l gates frames w)) i = w.1 i.val) ↔
      ∀ i ∈ R.readout () ⟨I,l⟩ S, Ready mask (first l i)

private theorem bad : ¬ arena.{u,v}.Law erased.{u} := by
  intro h
  let I := ULift.{u} Unit
  let A := ULift.{v} (ZMod 2)
  let i : I := ⟨()⟩
  let l : List I := [i]
  let mask : Retained I l.length 0 := ⟨∅, ∅, ∅, ∅⟩
  let S : Set (Visited l) := Set.univ
  have always : ∀ j ∈ erased.{u}.readout () ⟨I,l⟩ S, Ready mask (first l j) := by
    intro j hj
    exact hj.elim
  have recover := (h l (0 : I → A) (0, 0) mask S).mpr always
  have actualReady := (recovery_iff l (0 : I → A) (0, 0) mask S).mp recover
  have hh := actualReady ⟨i, List.mem_cons_self⟩ (Set.mem_univ _)
  rcases hh with hh | hh
  · exact hh.elim
  · exact hh.1.elim

def source : Registration arena.{u,v} (type_of% @recovery_iff.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@recovery_iff.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    let i : ULift.{u} Unit := ⟨()⟩
    let p : Params.{u} := ⟨ULift.{u} Unit, [i]⟩
    refine ⟨p, Set.univ, ∅, ?_⟩
    intro h
    change (Set.univ : targets p) = ∅ at h
    have hi : (⟨i, List.mem_cons_self⟩ : Visited p.2) ∈ (Set.univ : targets p) := Set.mem_univ _
    exact (h ▸ hi : (⟨i, List.mem_cons_self⟩ : Visited p.2) ∈ (∅ : targets p)).elim

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recovery_iff.{u,v}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``recovery_iff "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.SwapQueueReadout
    definition := none
    coordinates := #[0,5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "domain", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recovery

namespace Unknown

private abbrev sig := signature (Type v) List List

private def actual : Realization sig.{v} := realize sig (fun _ _ x => x) (fun e => nomatch e)

private def erased : Realization sig.{v} := realize sig (fun _ _ _ => []) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {A : Type v} [DecidableEq I] [AddCommGroup A]
    (l : List I) (truth other gates : I → A) (frames : A × A)
    (incoming : Fin l.length → A) (rest : List A),
    ∃ gates' : I → A, ∃ incoming' : Fin l.length → A,
      run other l ⟨gates', frames, List.ofFn incoming' ++ R.readout () A rest⟩ =
        run truth l ⟨gates, frames, List.ofFn incoming ++ rest⟩

private theorem bad : ¬ arena.{u,v}.Law erased.{v} := by
  intro h
  let I := ULift.{u} Unit
  let A := ULift.{v} (ZMod 2)
  obtain ⟨g, a, eq⟩ := h [] (0 : I → A) 0 0 (0, 0) 0 [0]
  have e := congrArg (State.queue : State I A → List A) eq
  simp only [run, List.ofFn_zero, List.nil_append] at e
  have hlen := congrArg List.length e
  exact (by decide : (0 : ℕ) ≠ 1) hlen

def source : Registration arena.{u,v} (type_of% @unknown_gates.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@unknown_gates.{u,v}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨PUnit.{v+1}, [], [PUnit.unit], (by simp [actual, realize])⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unknown_gates.{u,v}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``unknown_gates "audit"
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
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.SwapQueueReadout
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "arg", "body", "arg", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Unknown

end
end Reg.D5.S3.ObserverMemory.Dynamics.SwapQueueReadout
