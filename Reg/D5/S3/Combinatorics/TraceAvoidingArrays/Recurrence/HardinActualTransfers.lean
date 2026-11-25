import Mathlib.Algebra.Group.ULift
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers (C column_power)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations (Column columnV)

abbrev signature : DependentFamily.Signature where
  Params := Σ _ : Nat, Nat
  State := fun k => Column k.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Int
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ k p => ((C k.1)^k.2).mulVec (1 : Column k.1 → Int) p)
    (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (h m : Nat) (p : Column h),
    R.readout () ⟨h, m⟩ p = (columnV m p : Int)

abbrev sourceScope := type_of% (@column_power)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => (0 : Int)) (fun e => nomatch e)

theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have impossible := bad 0 0 (fun _ => 0)
  change (0 : Int) = (columnV 0 (fun _ : Fin 1 => (0 : Fin 3)) : Int) at impossible
  simp [columnV] at impossible

def constantColumn : Column 1 := fun _ => 0
def mixedColumn : Column 1 := fun i => if i.val = 0 then 0 else 1

theorem constant_count : columnV 1 constantColumn = 4 := by decide +kernel
theorem mixed_count : columnV 1 mixedColumn = 1 := by decide +kernel

theorem power_dependence :
    actual.readout () ⟨1, 1⟩ constantColumn ≠ actual.readout () ⟨1, 1⟩ mixedColumn := by
  change ((C 1)^1).mulVec (1 : Column 1 → Int) constantColumn ≠
    ((C 1)^1).mulVec (1 : Column 1 → Int) mixedColumn
  rw [column_power, column_power, constant_count, mixed_count]
  decide

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp column_power, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j distinct
      exact (distinct (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro i
    cases i
    exact ⟨⟨1, 1⟩, constantColumn, mixedColumn, power_dependence⟩

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@column_power) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.column_power.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ k p => ((C k.1)^k.2).mulVec (1 : Column k.1 → Int) p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open scoped BigOperators
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers
  (column_continuations column_count)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (stripGraph)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations (tailGood)

namespace ColumnContinuations

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (h m : Nat) (p : Column h),
    R.readout () ⟨h, m⟩ p = (Nat.card {f : Fin m → Column h // tailGood p f} : Int)

abbrev sourceScope := type_of% (@column_continuations)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  let p : Column 0 := fun _ => 0
  have erasedZero := bad 0 0 p
  change (0 : Int) = (Nat.card {f : Fin 0 → Column 0 // tailGood p f} : Int) at erasedZero
  have actualZero := column_continuations 0 0 p
  simp only [pow_zero, Matrix.one_mulVec, Pi.one_apply] at actualZero
  exact Int.zero_ne_one (erasedZero.trans actualZero.symm)

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp column_continuations, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j distinct
      exact (distinct (@Subsingleton.elim Unit _ j i)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro i
    cases i
    exact ⟨⟨1, 1⟩, constantColumn, mixedColumn, power_dependence⟩

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@column_continuations) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.column_continuations.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.ColumnContinuations.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ k p => ((C k.1)^k.2).mulVec (1 : Column k.1 → Int) p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColumnContinuations

namespace ColumnCount

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (h m : Nat),
    (Nat.card ((stripGraph true h m).Coloring (Fin 3)) : Int) =
      ∑ p : Column h, R.readout () ⟨h, m⟩ p

abbrev sourceScope := type_of% (@column_count)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have erasedZero := bad 0 0
  change (Nat.card ((stripGraph true 0 0).Coloring (Fin 3)) : Int) =
    ∑ _ : Column 0, (0 : Int) at erasedZero
  have actualZero := column_count 0 0
  simp only [Finset.sum_const_zero] at erasedZero
  simp only [pow_zero, Matrix.one_mulVec, Pi.one_apply] at actualZero
  have sumNonzero : (∑ _ : Column 0, (1 : Int)) ≠ 0 := by decide +kernel
  exact sumNonzero (actualZero.symm.trans erasedZero)

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp column_count, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j distinct
      exact (distinct (@Subsingleton.elim Unit _ j i)).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro i
    cases i
    exact ⟨⟨1, 1⟩, constantColumn, mixedColumn, power_dependence⟩

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@column_count) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.column_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.ColumnCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ k p => ((C k.1)^k.2).mulVec (1 : Column k.1 → Int) p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ColumnCount

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers
  (Word wordTransfer word_continuations word_count)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (Row)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers (word_power)

namespace Words

abbrev signature : DependentFamily.Signature where
  Params := Σ _ : Bool, Σ _ : Nat, Nat
  State := fun k => Word k.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Int
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ k p => ((wordTransfer k.1 k.2.1)^k.2.2).mulVec (1 : Word k.2.1 → Int) p)
    (fun e => nomatch e)

def erased : DependentFamily.Realization signature :=
  DependentFamily.realize signature (fun _ _ _ => (0 : Int)) (fun e => nomatch e)

def returningWord : Word 2 := ⟨![0, 1, 0], by decide +kernel⟩
def distinctWord : Word 2 := ⟨![0, 1, 2], by decide +kernel⟩

theorem returning_count :
    ((wordTransfer false 2)^1).mulVec (1 : Word 2 → Int) returningWord = 5 := by
  rw [word_power]
  decide +kernel

theorem distinct_count :
    ((wordTransfer false 2)^1).mulVec (1 : Word 2 → Int) distinctWord = 4 := by
  rw [word_power]
  decide +kernel

theorem readout_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨⟨false, 2, 1⟩, returningWord, distinctWord, ?_⟩
  change ((wordTransfer false 2)^1).mulVec (1 : Word 2 → Int) returningWord ≠
    ((wordTransfer false 2)^1).mulVec (1 : Word 2 → Int) distinctWord
  rw [returning_count, distinct_count]
  decide

namespace Continuations

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (tailGood)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (d : Bool) (k m : Nat) (p : Word k),
    R.readout () ⟨d, k, m⟩ p = (Nat.card {f : Fin m → Row k // tailGood d p.val f} : Int)

abbrev sourceScope := type_of% (@word_continuations)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have erasedOne := bad false 2 1 returningWord
  have actualOne := word_continuations false 2 1 returningWord
  rw [returning_count] at actualOne
  exact (by decide : (0 : Int) ≠ 5) (erasedOne.trans actualOne.symm)

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp word_continuations, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j distinct
      exact (distinct (@Subsingleton.elim Unit _ j i)).elim
    · intro anchor
      exact nomatch anchor
  dependence := readout_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@word_continuations) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.word_continuations.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.Words.Continuations.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ k p => ((wordTransfer k.1 k.2.1)^k.2.2).mulVec (1 : Word k.2.1 → Int) p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Continuations

namespace Count

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (d : Bool) (k m : Nat),
    (Nat.card ((stripGraph d m k).Coloring (Fin 3)) : Int) =
      ∑ p : Word k, R.readout () ⟨d, k, m⟩ p

abbrev sourceScope := type_of% (@word_count)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have erasedZero := bad false 0 0
  change (Nat.card ((stripGraph false 0 0).Coloring (Fin 3)) : Int) =
    ∑ _ : Word 0, (0 : Int) at erasedZero
  have actualZero := word_count false 0 0
  simp only [Finset.sum_const_zero] at erasedZero
  simp only [pow_zero, Matrix.one_mulVec, Pi.one_apply] at actualZero
  have sumNonzero : (∑ _ : Word 0, (1 : Int)) ≠ 0 := by decide +kernel
  exact sumNonzero (actualZero.symm.trans erasedZero)

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp word_count, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j distinct
      exact (distinct (@Subsingleton.elim Unit _ j i)).elim
    · intro anchor
      exact nomatch anchor
  dependence := readout_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@word_count) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.word_count.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.Words.Count.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ k p => ((wordTransfer k.1 k.2.1)^k.2.2).mulVec (1 : Word k.2.1 → Int) p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Count

end Words

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.RowFibres

open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers
  (row_fibres_iff_pow_mulVec)
open scoped BigOperators

universe u v

abbrev Parameters :=
  Σ A : Type u, Σ B : Type v, Σ _ : Fintype A, Σ _ : DecidableEq A,
    Σ _ : Matrix A A ℤ, Σ _ : Matrix B B ℤ, Σ _ : A → B, Σ _ : B → ℤ, Nat

abbrev signature : DependentFamily.Signature where
  Params := Parameters.{u,v}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => Int
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u,v} :=
  DependentFamily.realize signature
    (fun _ p a =>
      letI : Fintype p.1 := p.2.2.1
      letI : DecidableEq p.1 := p.2.2.2.1
      (p.2.2.2.2.1 ^ p.2.2.2.2.2.2.2.2).mulVec
        (p.2.2.2.2.2.2.2.1 ∘ p.2.2.2.2.2.2.1) a)
    (fun e => nomatch e)

def erased : DependentFamily.Realization signature.{u,v} :=
  DependentFamily.realize signature (fun _ _ _ => (0 : Int)) (fun e => nomatch e)

def arena : DependentFamily.Arena where
  signature := signature.{u,v}
  Law R := ∀ {A : Type u} {B : Type v}
      [fA : Fintype A] [dA : DecidableEq A] [Fintype B] [DecidableEq B]
      (T : Matrix A A ℤ) (Q : Matrix B B ℤ) (cls : A → B),
    (∀ a b, (∑ x : A, if cls x = b then T a x else 0) = Q (cls a) b) ↔
      ∀ (v : B → ℤ) (m : Nat) (a : A),
        R.readout () ⟨A, B, fA, dA, T, Q, cls, v, m⟩ a =
          (Q ^ m).mulVec v (cls a)

abbrev sourceScope := type_of% (@row_fibres_iff_pow_mulVec.{u,v})

theorem source_bridge : sourceScope.{u,v} ↔ arena.{u,v}.Law actual := Iff.rfl

private abbrev testClass (a : ULift.{u} Bool) : ULift.{v} Bool := ⟨a.down⟩
private abbrev testVector (b : ULift.{v} Bool) : Int := if b.down then 1 else 0

theorem erased_fails : ¬ arena.{u,v}.Law erased := by
  intro h
  have original := row_fibres_iff_pow_mulVec
    (1 : Matrix (ULift.{u} Bool) (ULift.{u} Bool) Int)
    (1 : Matrix (ULift.{v} Bool) (ULift.{v} Bool) Int) testClass
  have fibres := original.mpr (by intro v m a; simp)
  have zero := (h
    (1 : Matrix (ULift.{u} Bool) (ULift.{u} Bool) Int)
    (1 : Matrix (ULift.{v} Bool) (ULift.{v} Bool) Int) testClass).mp
    fibres testVector 0 ⟨true⟩
  change (0 : Int) =
    ((1 : Matrix (ULift.{v} Bool) (ULift.{v} Bool) Int) ^ (0 : Nat)).mulVec
      testVector ⟨true⟩ at zero
  simp [testVector] at zero

theorem readout_dependence :
    DependentFamily.ObservationalDependence signature.{u,v} actual := by
  intro i
  cases i
  refine ⟨⟨ULift.{u} Bool, ULift.{v} Bool, inferInstance, inferInstance, 1, 1,
    testClass, testVector, 0⟩, ⟨false⟩, ⟨true⟩, ?_⟩
  change
    ((1 : Matrix (ULift.{u} Bool) (ULift.{u} Bool) Int) ^ (0 : Nat)).mulVec
        (testVector.{v} ∘ testClass.{u,v}) ⟨false⟩ ≠
      ((1 : Matrix (ULift.{u} Bool) (ULift.{u} Bool) Int) ^ (0 : Nat)).mulVec
        (testVector.{v} ∘ testClass.{u,v}) ⟨true⟩
  simp [testVector]

def family : DependentFamily.Registration arena.{u,v} sourceScope.{u,v} where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@row_fibres_iff_pow_mulVec.{u,v}), erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, rfl, erased_fails⟩
      intro j different
      exact (different (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := readout_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@row_fibres_iff_pow_mulVec.{u,v}) (DependentFamily.Realization signature.{u,v})
      Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.row_fibres_iff_pow_mulVec.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.RowFibres.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ p a =>
      letI : Fintype p.1 := p.2.2.1
      letI : DecidableEq p.1 := p.2.2.2.1
      (p.2.2.2.2.1 ^ p.2.2.2.2.2.2.2.2).mulVec
        (p.2.2.2.2.2.2.2.1 ∘ p.2.2.2.2.2.2.1) a)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1, 6, 7, 8, 9, 10]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.RowFibres

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers

open _root_.D5.S3.ConceptDynamics.InformationEscape
open scoped BigOperators

namespace WordPowerAudit

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (continuation proper)

private def alternating : Word 2 := ⟨![0, 1, 0], by decide +kernel⟩
private def distinct : Word 2 := ⟨![0, 1, 2], by decide +kernel⟩

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : Bool, Σ _ : ℕ, ℕ)
    (fun dkm => Word dkm.2.1) (fun _ => ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ dkm p => (continuation dkm.1 dkm.2.2 p.val : ℤ))
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ (d : Bool) (k m : ℕ) (p : Word k),
    ((wordTransfer d k) ^ m).mulVec (1 : Word k → ℤ) p =
      R.readout () ⟨d, k, m⟩ p

abbrev sourceScope := type_of% (@word_power)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := h false 2 0 alternating
  change ((wordTransfer false 2) ^ (0 : ℕ)).mulVec (1 : Word 2 → ℤ) alternating = 0 at eq
  simp at eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨false, 2, 1⟩, alternating, distinct, ?_⟩
  change (continuation false 1 alternating.val : ℤ) ≠ continuation false 1 distinct.val
  decide +kernel

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@word_power), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@word_power) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.word_power.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.WordPowerAudit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ dkm p => (continuation dkm.1 dkm.2.2 p.val : ℤ))
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordPowerAudit

namespace CrossAudit

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinColumnContinuations (Column cross)

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ h : ℕ, Column h) (fun p => Column p.1) (fun _ => Bool)

private def structuralNatEq : (a b : ℕ) → Decidable (a = b)
  | 0, 0 => isTrue rfl
  | 0, _ + 1 => isFalse (fun h => Nat.noConfusion h)
  | _ + 1, 0 => isFalse (fun h => Nat.noConfusion h)
  | a + 1, b + 1 =>
      match structuralNatEq a b with
      | isTrue eq => isTrue (congrArg Nat.succ eq)
      | isFalse ne => isFalse (fun eq => ne (Nat.succ.inj eq))

private def structuralNe (a b : Fin 3) : Decidable (a ≠ b) :=
  match structuralNatEq a.val b.val with
  | isTrue eq => isFalse (fun ne => ne (Fin.ext eq))
  | isFalse ne => isTrue (fun eq => ne (congrArg Fin.val eq))

private def structuralForall : (n : ℕ) → (P : Fin n → Prop) →
    (∀ i, Decidable (P i)) → Decidable (∀ i, P i)
  | 0, _, _ => isTrue (fun i => Fin.elim0 i)
  | n + 1, P, dec =>
      let first : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
      match dec first, structuralForall n (fun i => P i.succ) (fun i => dec i.succ) with
      | isTrue hfirst, isTrue htail => isTrue (Fin.forall_fin_succ.mpr ⟨hfirst, htail⟩)
      | isFalse hfirst, _ => isFalse (fun h => hfirst (h first))
      | _, isFalse htail => isFalse (fun h => htail (fun i => h i.succ))

private def structuralCross {h : ℕ} (p q : Column h) : Decidable (cross p q) :=
  @instDecidableAnd _ _
    (structuralForall (h + 1) _ (fun i => structuralNe (p i) (q i)))
    (structuralForall h _ (fun i => @instDecidableAnd _ _
      (structuralNe (p i.castSucc) (q i.succ)) (structuralNe (p i.succ) (q i.castSucc))))

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ p q => @decide (cross p.2 q) (structuralCross p.2 q))
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ {h : ℕ} (p q : Column h),
    (R.readout () ⟨h, p⟩ q = true) ↔ ∀ r s : Fin (h + 1),
      (r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1) → p r ≠ q s

abbrev sourceScope := type_of% (@cross_iff)

theorem source_bridge : sourceScope ↔ arena.Law actual := by
  change (∀ {h : ℕ} (p q : Column h), cross p q ↔ ∀ r s : Fin (h + 1),
    (r.val ≤ s.val + 1 ∧ s.val ≤ r.val + 1) → p r ≠ q s) ↔ _
  simp [arena, actual, DependentFamily.realize]

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ => false)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (h (h := 0) (fun _ => 0) (fun _ => 1)).mpr
    (fun _ _ _ => by decide)
  change false = true at eq
  contradiction

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨0, fun _ => 0⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  have hsame : ¬ cross (h := 0) (fun _ => 0) (fun _ => 0) := by
    intro h
    exact ((@cross_iff 0 _ _).mp h 0 0 (by decide)) rfl
  have hdiff : cross (h := 0) (fun _ => 0) (fun _ => 1) :=
    (@cross_iff 0 _ _).mpr (fun _ _ _ => by decide)
  simp [actual, DependentFamily.realize, hsame, hdiff]

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@cross_iff), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@cross_iff) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.cross_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.CrossAudit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ p q => @decide (cross p.2 q) (structuralCross p.2 q))
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CrossAudit

namespace WordSumAudit

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (Row proper)

universe u

private def zeroRow (k : ℕ) : Row k := fun _ => 0

private def testValue (p : Row 0) : ULift.{u} ℕ :=
  ⟨if p 0 = 0 then 1 else 0⟩

abbrev signature : DependentFamily.Signature.{u + 1, 0, 0, u, 0} where
  Params := Σ k : ℕ, Σ A : Type u, Row k → A
  State kAf := Row kAf.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ kAf := kAf.2.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ kAf p => kAf.2.2 p)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena.{u + 1, 0, 0, u, 0} where
  signature := signature.{u}
  Law := fun R => ∀ {k : ℕ} {A : Type u} [AddCommMonoid A] (f : Row k → A),
    (∑ p : Word k, f p.val) =
      ∑ p : Row k, if proper p then R.readout () ⟨k, A, f⟩ p else 0

abbrev sourceScope := type_of% (@sum_words.{u})

theorem source_bridge : sourceScope.{u} ↔ (arena.{u}).Law actual.{u} := Iff.rfl

def altered : DependentFamily.Realization signature.{u} :=
  DependentFamily.realize signature
    (fun _ kAf _ => kAf.2.2 (zeroRow kAf.1))
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ (arena.{u}).Law altered.{u} := by
  intro h
  have eq := h (k := 0) testValue.{u}
  rw [sum_words testValue.{u}] at eq
  change (∑ p : Row 0, if proper p then testValue.{u} p else 0) =
    ∑ p : Row 0, if proper p then testValue.{u} (zeroRow 0) else 0 at eq
  have impossible : (∑ p : Row 0, if proper p then testValue.{u} p else 0) ≠
      ∑ p : Row 0, if proper p then testValue.{u} (zeroRow 0) else 0 := by decide +kernel
  exact impossible eq

theorem actual_dependence : DependentFamily.ObservationalDependence signature.{u} actual.{u} := by
  intro role
  cases role
  refine ⟨⟨0, ULift.{u} ℕ, testValue.{u}⟩, zeroRow 0, (fun _ => 1), ?_⟩
  decide +kernel

def family : DependentFamily.Registration arena.{u} sourceScope.{u} where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@sum_words.{u}), altered, altered_fails⟩
  sensitivity := by
    refine ⟨fun role => ⟨altered, ?_, ?_, altered_fails⟩, fun anchor => nomatch anchor⟩
    · intro other distinct
      exact (distinct (Subsingleton.elim (α := Unit) other role)).elim
    · funext anchor
      exact nomatch anchor
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
      (@sum_words.{u}) (DependentFamily.Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinActualTransfers.sum_words.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers.WordSumAudit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ kAf p => kAf.2.2 p)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WordSumAudit

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinActualTransfers
