import D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The inversion-count observation on the full permutation family. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals

open _root_.Rossi
open _root_.Rossi.BottomIntervals
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit

open Finset

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Equiv.Perm (Fin n)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (p : Equiv.Perm (Fin n)),
    R.readout () n p =
      (univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2 ∧ p ij.2 < p ij.1).card

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have bad := law (Equiv.refl (Fin 1))
  exact (by decide : (1 : ℕ) ≠
    (univ.filter fun ij : Fin 1 × Fin 1 => ij.1 < ij.2 ∧ ij.2 < ij.1).card) bad

noncomputable def evidence : Registration arena (type_of% (@Rossi.BottomIntervals.inversionCount_eq_card_positions)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.BottomIntervals.inversionCount_eq_card_positions, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨2, Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.BottomIntervals.inversionCount_eq_card_positions) (Realization signature) Unit Unit where
  unitName := `Rossi.BottomIntervals.inversionCount_eq_card_positions.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace SortedMinimum

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Equiv.Perm (Fin n))
    (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def oneBlock : OrderedPartition 2 :=
  ⟨0, fun _ => 0, fun a => ⟨0, by apply Fin.ext; have := a.isLt; omega⟩⟩

private theorem atom_below (p : Equiv.Perm (Fin 2)) : atom p ≤ (oneBlock.toCuts : Face 2) := by
  apply WithBot.coe_le_coe.mpr
  change oneBlock.toCuts.cuts ⊆ (flag p).cuts
  have empty : oneBlock.toCuts.cuts = ∅ := by decide
  simp [empty]


private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (target : OrderedPartition n),
    (⊥ : Face n) ⋖ atom (sortedAtom target) ∧
    atom (sortedAtom target) ≤ (target.toCuts : Face n) ∧
    ∀ p : Equiv.Perm (Fin n), atom p ≤ (target.toCuts : Face n) →
      p ≠ sortedAtom target → inversionCount (sortedAtom target) < R.readout () n p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let idPerm := Equiv.refl (Fin 2)
  let swapPerm := Equiv.swap (0 : Fin 2) 1
  have distinct : idPerm ≠ swapPerm := by decide
  obtain ⟨p, hn⟩ : ∃ p, p ≠ sortedAtom oneBlock := by
    by_cases he : idPerm = sortedAtom oneBlock
    · exact ⟨swapPerm, fun h => distinct (he.trans h.symm)⟩
    · exact ⟨idPerm, he⟩
  have bad := (law oneBlock).2.2 p (atom_below p) hn
  exact Nat.not_lt_zero _ bad

noncomputable def evidence : Registration arena (type_of% (@Rossi.BottomIntervals.sortedAtom_unique_minimum)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.BottomIntervals.sortedAtom_unique_minimum, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨2, Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.BottomIntervals.sortedAtom_unique_minimum) (Realization signature) Unit Unit where
  unitName := `Rossi.BottomIntervals.sortedAtom_unique_minimum.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals.SortedMinimum.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SortedMinimum

namespace BottomLabel

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Equiv.Perm (Fin n))
    (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)


private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (p : Equiv.Perm (Fin n)) (ha : (⊥ : Face n) ⋖ atom p),
    bottomLabel ha = R.readout () n p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let p := Equiv.refl (Fin 1)
  have cover : (⊥ : Face 1) ⋖ atom p := bot_covBy_iff.mpr (atom_isAtom p)
  have bad := law p cover
  rw [bottomLabel_atom] at bad
  exact (by decide : inversionCount p ≠ 1) bad

noncomputable def evidence : Registration arena (type_of% (@Rossi.BottomIntervals.bottomLabel_atom)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.BottomIntervals.bottomLabel_atom, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨2, Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.BottomIntervals.bottomLabel_atom) (Realization signature) Unit Unit where
  unitName := `Rossi.BottomIntervals.bottomLabel_atom.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals.BottomLabel.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => inversionCount p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BottomLabel

namespace AtomFlag

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Equiv.Perm (Fin n)) CutChain

private def actual : Realization signature :=
  realize signature (fun _ _ p => flag p) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => flag (Equiv.refl _)) (fun e => nomatch e)


private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (hn : 1 ≤ n) (p : Equiv.Perm (Fin n)),
    (atomPartition hn p).toCuts = R.readout () n p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let p := Equiv.swap (0 : Fin 2) 1
  have hn : 1 ≤ 2 := by decide
  have bad := law hn p
  rw [atomPartition_toCuts] at bad
  exact (by decide : flag p ≠ flag (Equiv.refl (Fin 2))) bad

noncomputable def evidence : Registration arena (type_of% (@Rossi.BottomIntervals.atomPartition_toCuts)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Rossi.BottomIntervals.atomPartition_toCuts, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    exact ⟨2, Equiv.refl (Fin 2), Equiv.swap (0 : Fin 2) 1, by decide⟩

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@Rossi.BottomIntervals.atomPartition_toCuts) (Realization signature) Unit Unit where
  unitName := `Rossi.BottomIntervals.atomPartition_toCuts.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals.AtomFlag.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => flag p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end AtomFlag

end Reg.D5.S3.Combinatorics.Geometry.Permutohedra.RossiBottomIntervals
