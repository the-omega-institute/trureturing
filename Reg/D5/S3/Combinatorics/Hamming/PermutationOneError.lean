import D5.S3.Combinatorics.Hamming.PermutationOneError
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source audit for the matching budget in the minimum report count. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Hamming.PermutationOneError

open _root_.D5.S3.Combinatorics.Hamming.PermutationOneError
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Finset Equiv

universe u
noncomputable section

private abbrev sig := _root_.Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig :=
  realize sig (fun _ _ k => k) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] [DecidableEq I] (S : Finset (Perm I)),
    ∃ k : ℕ,
      IsGreatest {m | ∃ M : (distanceTwo S).Subgraph, M.IsMatching ∧ Nat.card M.edgeSet = m} k ∧
      IsLeast {r | ∃ f : S → I → I, IsReport S f ∧ (univ.image f).card = r}
        (S.card - R.readout () () k) ∧
      (distanceTwo S).indepNum = S.card - k

private theorem rejected_not_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  let s : Finset (Perm (ULift.{u} Unit)) := {1}
  obtain ⟨_, _, hleast, _⟩ := h s
  obtain ⟨f, _, hf⟩ := hleast.1
  have hzero : (univ.image f).card = 0 := by
    change (univ.image f).card = s.card - 1 at hf
    rw [hf]
    simp [s]
  have hpos : 0 < (univ.image f).card :=
    card_pos.mpr ⟨f ⟨1, by simp [s]⟩, mem_image_of_mem _ (mem_univ _)⟩
  exact hpos.ne' hzero

def source : Registration arena.{u} (type_of% @sharp_report_count.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_report_count.{u}, rejected, rejected_not_law.{u}⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_not_law
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (0 : ℕ) ≠ 1
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_report_count.{u}) (Realization sig) Unit Unit where
  unitName := .str ``sharp_report_count "audit"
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
  readout := some (realize sig (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.PermutationOneError
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","arg","body","arg","fn","arg","arg","arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Hamming.PermutationOneError
