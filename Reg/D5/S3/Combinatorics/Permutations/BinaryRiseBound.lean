import D5.S3.Combinatorics.Permutations.BinaryRiseBound
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source audits for realizable rising edges and their sharp count. -/

open Equiv
open _root_.D5.S3.Combinatorics.Permutations.BinaryRiseBound
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutations.BinaryRiseBound

universe u
noncomputable section

namespace Feasibility

private abbrev Inputs := Σ I : Type u, Perm I
private abbrev sig := signature Inputs.{u} (fun P => Finset P.1) (fun P => Finset P.1)

private def actual : Realization sig.{u} :=
  realize sig (fun _ P T => T.map P.2.toEmbedding) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [DecidableEq I] (p : Perm I) (S T : Finset I),
    T ⊆ S → ((∃ b, successes p S b = T) ↔ Disjoint T (R.readout () ⟨I,p⟩ T))

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro hf
  let I := ULift.{u} (Fin 1)
  let x : I := ⟨0⟩
  obtain ⟨b,hb⟩ := (hf (1 : Perm I) {x} {x} le_rfl).mpr (by
    change Disjoint ({x} : Finset I) ∅
    simp)
  have hr := (Finset.mem_filter.mp (hb.symm ▸ Finset.mem_singleton_self x : x ∈ successes (1 : Perm I) {x} b)).2
  exact Bool.false_ne_true (hr.1.symm.trans hr.2)

def source : Registration arena.{u} (type_of% @feasible_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨feasible_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    let I := ULift.{u} (Fin 1)
    refine ⟨⟨I,1⟩,∅,{⟨0⟩},?_⟩
    change (∅ : Finset I).map (Equiv.toEmbedding (1 : Perm I)) ≠
      ({⟨0⟩} : Finset I).map (Equiv.toEmbedding (1 : Perm I))
    simp

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@feasible_iff.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``feasible_iff "audit"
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
  readout := some (realize sig (fun _ P T => T.map P.2.toEmbedding) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.BinaryRiseBound
    definition := none
    coordinates := #[0,2]
    readouts := #[{
      path := #["body","body","body","body","body","body","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Feasibility

namespace Sharp

private abbrev Inputs := Σ I : Type u, Σ _ : DecidableEq I, Σ _ : Fintype I, Perm I
private abbrev sig := signature Inputs.{u} (fun P => Finset P.1) (fun _ => ℕ)

private def actual : Realization sig.{u} :=
  realize sig (fun _ P S => @capacity P.1 P.2.1 P.2.2.1 P.2.2.2 S) (fun e => nomatch e)

private def rejected : Realization sig.{u} :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [D : DecidableEq I] [F : Fintype I] (p : Perm I) (S : Finset I),
    (∀ b, (successes p S b).card ≤ capacity p S) ∧
    (∃ b, (successes p S b).card = R.readout () ⟨I,D,F,p⟩ S)

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  obtain ⟨b,hb⟩ := (h (1 : Perm (ULift.{u} (Fin 1))) ∅).2
  change (successes (1 : Perm (ULift.{u} (Fin 1))) ∅ b).card = 1 at hb
  simp [successes] at hb

def source : Registration arena.{u} (type_of% @sharp_successes.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_successes, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro r
    let I := ULift.{u} (Fin 2)
    let x : I := ⟨0⟩
    let y : I := ⟨1⟩
    let p := swap x y
    refine ⟨⟨I,inferInstance,inferInstance,p⟩,∅,{x},?_⟩
    change capacity p ∅ ≠ capacity p {x}
    obtain ⟨b,hb⟩ := (sharp_successes p ∅).2
    have hzero : capacity p ∅ = 0 := by simpa [successes] using hb.symm
    let b : I → Bool := fun z => decide (z = y)
    have hr : Rising p b x := by
      change decide (x = y) = false ∧ decide (p x = y) = true
      have hne : x ≠ y := by decide
      simp [p, hne]
    have hpos := (sharp_successes p {x}).1 b
    rw [hzero]
    have ht : successes p {x} b = {x} := by ext z; by_cases hz : z=x <;> simp [successes,hz,hr]
    rw [ht,Finset.card_singleton] at hpos
    omega

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_successes.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``sharp_successes "audit"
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
  readout := some (realize sig (fun _ P S => @capacity P.1 P.2.1 P.2.2.1 P.2.2.2 S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.BinaryRiseBound
    definition := none
    coordinates := #[0,3]
    readouts := #[{
      path := #["body","body","body","body","body","arg","arg","body","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sharp

end
end Reg.D5.S3.Combinatorics.Permutations.BinaryRiseBound
