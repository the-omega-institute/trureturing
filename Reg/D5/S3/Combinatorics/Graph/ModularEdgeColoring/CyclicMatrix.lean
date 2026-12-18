import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix

set_option autoImplicit false

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped BigOperators

namespace Reg.GuoWu52.CyclicMatrix

open _root_.GuoWu52
open Finset

private abbrev smallWitness := witness 2 1 (by decide) (by decide)

private theorem heavyEntry : smallWitness.matrix (.inl 0) (.inl 0) = 3 :=
  smallWitness.high_heavy 0

private theorem lowEntry : smallWitness.matrix (.inr 0) (.inl 0) ≤ 1 :=
  smallWitness.low_entry 0 (.inl 0)

namespace Ceiling

private abbrev signature : Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t : ℕ}, 0 < t → t < k →
    (R.readout () k t : ℤ) = ⌈((t * (k - t) : ℕ) : ℚ) / ((2 * k - t : ℕ) : ℚ)⌉

private def actual : Realization signature :=
  realize signature (fun _ k t => sParam k t) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  have hbad := h (k := 2) (t := 1) (by decide) (by decide)
  have h := @sParam_ceiling 2 1 (by decide) (by decide)
  exact (by decide : (0 : ℤ) ≠ (sParam 2 1 : ℤ)) (hbad.trans h.symm)

def evidence : Registration arena (type_of% @GuoWu52.sParam_ceiling) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.sParam_ceiling, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    exact ⟨2, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.sParam_ceiling) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.sParam_ceiling "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k t => sParam k t) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Ceiling

namespace RowCard

private abbrev signature : Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t : ℕ}, t < k → R.readout () k t = 2 * k - t

private def actual : Realization signature :=
  realize signature (fun _ k t => Fintype.card (Rows k t)) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ 0 = 3) (h (k := 2) (t := 1) (by decide))

def evidence : Registration arena (type_of% @GuoWu52.row_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.row_card, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    exact ⟨2, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.row_card) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.row_card "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k t => Fintype.card (Rows k t)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowCard

namespace ColCard

private abbrev signature : Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t : ℕ}, 0 < t → t < k → R.readout () k t = k + sParam k t

private def actual : Realization signature :=
  realize signature (fun _ k t => Fintype.card (Cols k t (rParam k t))) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ 0 = 3) (h (k := 2) (t := 1) (by decide) (by decide))

def evidence : Registration arena (type_of% @GuoWu52.col_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.col_card, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    exact ⟨2, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.col_card) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.col_card "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k t => Fintype.card (Cols k t (rParam k t))) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColCard

namespace RowCardGe

private abbrev signature : Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t : ℕ}, t < k → k ≤ R.readout () k t

private def actual : Realization signature :=
  realize signature (fun _ k t => Fintype.card (Rows k t)) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ 2 ≤ 0) (h (k := 2) (t := 1) (by decide))

def evidence : Registration arena (type_of% @GuoWu52.row_card_ge) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.row_card_ge, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    exact ⟨2, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.row_card_ge) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.row_card_ge "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k t => Fintype.card (Rows k t)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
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

end RowCardGe

namespace ColCardGe

private abbrev signature : Signature where
  Params := ℕ
  State := fun _ => ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t : ℕ}, 0 < t → t < k → k ≤ R.readout () k t

private def actual : Realization signature :=
  realize signature (fun _ k t => Fintype.card (Cols k t (rParam k t))) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ 2 ≤ 0) (h (k := 2) (t := 1) (by decide) (by decide))

def evidence : Registration arena (type_of% @GuoWu52.col_card_ge) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.col_card_ge, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    exact ⟨2, 0, 1, by decide⟩

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.col_card_ge) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.col_card_ge "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ k t => Fintype.card (Cols k t (rParam k t))) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColCardGe

namespace Nonneg

private abbrev signature : Signature where
  Params := Σ k : ℕ, Σ t : ℕ, Σ r : ℕ, Σ _ : Witness k t r, Cols k t r
  State := fun p => Rows p.1 p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t r : ℕ} (w : Witness k t r) (x : Rows k t) (c : Cols k t r),
    0 ≤ R.readout () ⟨k, t, r, w, c⟩ x

private def actual : Realization signature :=
  realize signature (fun _ p x => p.2.2.2.1.intMatrix x p.2.2.2.2) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ (0 : ℤ) ≤ -1) (h smallWitness (.inl 0) (.inl 0))

def evidence : Registration arena (type_of% @GuoWu52.Witness.intMatrix_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.Witness.intMatrix_nonneg, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨⟨2, 1, rParam 2 1, smallWitness, .inl 0⟩, .inl 0, .inr 0, ?_⟩
    change smallWitness.intMatrix (.inl 0) (.inl 0) ≠ smallWitness.intMatrix (.inr 0) (.inl 0)
    simp only [Witness.intMatrix, heavyEntry]
    have h := lowEntry
    omega

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.Witness.intMatrix_nonneg) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.Witness.intMatrix_nonneg "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.2.2.2.1.intMatrix x p.2.2.2.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0, 1, 2, 3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Nonneg

namespace EntryMod

private abbrev signature : Signature where
  Params := Σ k : ℕ, Σ t : ℕ, Σ r : ℕ, Σ _ : Witness k t r, Cols k t r
  State := fun p => Rows p.1 p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t r : ℕ} (w : Witness k t r), 2 ≤ k → ∀ (x : Rows k t) (c : Cols k t r),
    0 < w.matrix x c → R.readout () ⟨k, t, r, w, c⟩ x % k = 1

private def actual : Realization signature :=
  realize signature (fun _ p x => p.2.2.2.1.matrix x p.2.2.2.2) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  have hpos : 0 < smallWitness.matrix (.inl 0) (.inl 0) := by rw [heavyEntry]; decide
  exact (by decide : ¬ 0 % 2 = 1) (h smallWitness (by decide) (.inl 0) (.inl 0) hpos)

def evidence : Registration arena (type_of% @GuoWu52.Witness.entry_mod) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.Witness.entry_mod, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨⟨2, 1, rParam 2 1, smallWitness, .inl 0⟩, .inl 0, .inr 0, ?_⟩
    change smallWitness.matrix (.inl 0) (.inl 0) ≠ smallWitness.matrix (.inr 0) (.inl 0)
    simp only [heavyEntry]
    have h := lowEntry
    omega

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.Witness.entry_mod) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.Witness.entry_mod "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => p.2.2.2.1.matrix x p.2.2.2.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0, 1, 2, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end EntryMod

namespace RowSum

private abbrev signature : Signature where
  Params := Σ k : ℕ, Σ t : ℕ, Σ r : ℕ, Witness k t r
  State := fun p => Rows p.1 p.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t r : ℕ} (w : Witness k t r) (x : Rows k t), R.readout () ⟨k, t, r, w⟩ x ≤ (2 * k : ℤ)

private def actual : Realization signature :=
  realize signature (fun _ p x => ∑ c, p.2.2.2.intMatrix x c) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 5) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ (5 : ℤ) ≤ 2 * 2) (h smallWitness (.inl 0))

def evidence : Registration arena (type_of% @GuoWu52.Witness.intMatrix_row) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.Witness.intMatrix_row, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨⟨2, 1, rParam 2 1, smallWitness⟩, .inl 0, .inr 0, ?_⟩
    change (∑ c, smallWitness.intMatrix (.inl 0) c) ≠ ∑ c, smallWitness.intMatrix (.inr 0) c
    simp only [Witness.intMatrix, ← Nat.cast_sum, smallWitness.high_sum, smallWitness.low_sum]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.Witness.intMatrix_row) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.Witness.intMatrix_row "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => ∑ c, p.2.2.2.intMatrix x c) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RowSum

namespace ColSum

private abbrev signature : Signature where
  Params := Σ k : ℕ, Σ t : ℕ, Σ r : ℕ, Σ _ : Witness k t r, Cols k t r
  State := fun p => Finset (Rows p.1 p.2.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t r : ℕ} (w : Witness k t r) (c : Cols k t r), R.readout () ⟨k, t, r, w, c⟩ univ ≤ (2 * k : ℤ)

private def actual : Realization signature :=
  realize signature (fun _ p rows => ∑ x ∈ rows, p.2.2.2.1.intMatrix x p.2.2.2.2) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 5) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ (5 : ℤ) ≤ 2 * 2) (h smallWitness (.inl 0))

def evidence : Registration arena (type_of% @GuoWu52.Witness.intMatrix_col) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.Witness.intMatrix_col, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨⟨2, 1, rParam 2 1, smallWitness, .inl 0⟩, ∅, {.inl 0}, ?_⟩
    change (∑ x ∈ (∅ : Finset (Rows 2 1)), smallWitness.intMatrix x (.inl 0)) ≠
      ∑ x ∈ ({.inl 0} : Finset (Rows 2 1)), smallWitness.intMatrix x (.inl 0)
    simp only [sum_empty, sum_singleton, Witness.intMatrix, heavyEntry]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.Witness.intMatrix_col) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.Witness.intMatrix_col "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p rows => ∑ x ∈ rows, p.2.2.2.1.intMatrix x p.2.2.2.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0, 1, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColSum

namespace Total

private abbrev signature : Signature where
  Params := Σ k : ℕ, Σ t : ℕ, Σ r : ℕ, Witness k t r
  State := fun p => Finset (Rows p.1 p.2.1)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := fun _ => ℤ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t r : ℕ} (w : Witness k t r), t < k → R.readout () ⟨k, t, r, w⟩ univ = (2 * k : ℤ) * k

private def actual : Realization signature :=
  realize signature (fun _ p rows => ∑ x ∈ rows, ∑ c, p.2.2.2.intMatrix x c) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private theorem rejects : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ (0 : ℤ) = 2 * 2 * 2) (h smallWitness (by decide))

def evidence : Registration arena (type_of% @GuoWu52.Witness.intMatrix_total) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GuoWu52.Witness.intMatrix_total, rejected, rejects⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejects⟩
      intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · intro a
      exact nomatch a
  dependence := by
    intro i
    cases i
    refine ⟨⟨2, 1, rParam 2 1, smallWitness⟩, ∅, {.inl 0}, ?_⟩
    change (∑ x ∈ (∅ : Finset (Rows 2 1)), ∑ c, smallWitness.intMatrix x c) ≠
      ∑ x ∈ ({.inl 0} : Finset (Rows 2 1)), ∑ c, smallWitness.intMatrix x c
    simp only [sum_empty, sum_singleton, Witness.intMatrix, ← Nat.cast_sum, smallWitness.high_sum]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GuoWu52.Witness.intMatrix_total) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``GuoWu52.Witness.intMatrix_total "__information_unit"
  realizationName := ``evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p rows => ∑ x ∈ rows, ∑ c, p.2.2.2.intMatrix x c) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ModularEdgeColoring.CyclicMatrix
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Total

end Reg.GuoWu52.CyclicMatrix
