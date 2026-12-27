import D5.S3.Combinatorics.PermutationArrays.PairCoverGridErrors
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source audit for the report budget in the low-error classification. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.PermutationArrays.PairCoverGridErrors

open _root_.D5.S3.Combinatorics.PermutationArrays.PairCoverGridErrors
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Finset
open scoped BigOperators symmDiff

universe r c b
noncomputable section

private abbrev sig := _root_.Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law A := ∀ {R : Type r} {C : Type c} {B : Type b} [DecidableEq (R × C)] [Fintype B]
    (S : Finset (R × C)) (G : B → Finset (R × C)) (budget : ℕ), budget ≤ 1 →
    (∀ i, ∀ x ∈ S ∩ G i, ∀ y ∈ S ∩ G i, x ≠ y → Apart x y) →
    (∀ x ∈ S, ∀ y ∈ S, Apart x y → ∃ i, x ∈ G i ∧ y ∈ G i) →
    (HasReport S G (A.readout () () budget) ↔
      OneLine S ∨ (budget = 1 ∧ S.card ≤ 3 ∧ Exceptional S G))

private theorem rejected_not_law : ¬ arena.{r,c,b}.Law rejected := by
  intro h
  let x : ULift.{r} Bool × ULift.{c} Bool := (⟨false⟩,⟨false⟩)
  let y : ULift.{r} Bool × ULift.{c} Bool := (⟨true⟩,⟨true⟩)
  let S : Finset (ULift.{r} Bool × ULift.{c} Bool) := {x,y}
  let G : ULift.{b} Unit → Finset (ULift.{r} Bool × ULift.{c} Bool) := fun _ => S
  have sep : Apart x y := ⟨by decide, by decide⟩
  have rev : Apart y x := ⟨sep.1.symm,sep.2.symm⟩
  have matching (i : ULift.{b} Unit) (p : ULift.{r} Bool × ULift.{c} Bool)
      (hp : p ∈ S ∩ G i) (q : ULift.{r} Bool × ULift.{c} Bool)
      (hq : q ∈ S ∩ G i) (hne : p ≠ q) : Apart p q := by
    have hp' : p = x ∨ p = y := by simpa [S] using (mem_inter.mp hp).1
    have hq' : q = x ∨ q = y := by simpa [S] using (mem_inter.mp hq).1
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
    · exact (hne rfl).elim
    · exact sep
    · exact rev
    · exact (hne rfl).elim
  have responds : HasReport S G 1 := by
    refine ⟨fun _ => {x}, fun _ => ⟨singleton_subset_iff.mpr (by simp [G,S]), by simp⟩, ?_⟩
    have he : (⟨()⟩ : ULift.{b} Unit) ∈ (univ : Finset (ULift.{b} Unit)) := mem_univ _
    rw [sum_eq_single ⟨()⟩ (fun i _ hi => (hi (Subsingleton.elim _ _)).elim)
      (fun hn => (hn he).elim)]
    change ((S ∩ S) ∆ ({x} : Finset _)).card ≤ 1
    rw [inter_self]
    have hd : S ∆ {x} = {y} := by
      ext p
      have hxy : x ≠ y := by decide
      simp [S, symmDiff_def, hxy]
      grind
    simp [hd]
  have noLine : ¬ OneLine S := by
    intro hc
    have hx : x ∈ S := by simp [S]
    have hy : y ∈ S := by simp [S]
    exact hc.elim (fun hline => sep.1 (hline x hx y hy)) (fun hline => sep.2 (hline x hx y hy))
  have bad := (h S G 0 (by decide) matching (fun p hp q hq _ => ⟨⟨()⟩, hp, hq⟩)).mp responds
  simp [noLine] at bad

def source : Registration arena.{r,c,b} (type_of% @low_error_iff.{r,c,b}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@low_error_iff.{r,c,b}, rejected, rejected_not_law.{r,c,b}⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_not_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@low_error_iff.{r,c,b}) (Realization sig) Unit Unit where
  unitName := .str ``low_error_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{r,c,b}⟩
  objectArena := .source ⟨arena.{r,c,b}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{r,c,b} ⟨source.{r,c,b}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.PermutationArrays.PairCoverGridErrors
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","body","body","body","body",
        "fn","arg","arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.PermutationArrays.PairCoverGridErrors
