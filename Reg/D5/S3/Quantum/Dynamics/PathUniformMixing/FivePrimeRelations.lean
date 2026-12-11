import D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The row residue used in the private pivot, relation and cardinality theorems. -/

namespace Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations

open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerRelations
  (PathIndex frequency foldedResidue)
open _root_.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open LeanInformationAudit
open scoped BigOperators

noncomputable section

private abbrev rowSignature : Signature := signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def rowActual : Realization rowSignature :=
  realize rowSignature (fun _ p i => foldedResidue p i) (fun e => nomatch e)

private def rowZero : Realization rowSignature :=
  realize rowSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rowDependence : ∀ i : Unit, ∃ p a b : ℕ,
    rowActual.readout i p a ≠ rowActual.readout i p b := by
  intro i
  refine ⟨13, 1, 2, ?_⟩
  change (1 : ℕ) ≠ 2
  decide

private abbrev pivotArena : Arena where
  signature := rowSignature
  Law R := ∀ {p : ℕ} (hp : p.Prime) (hp5 : p ≠ 5),
    (∀ (r : PathIndex p) (i : PathIndex (5 * p)), i = rowPivot hp hp5 r ↔
      foldedResidue 5 i.val = 0 ∧ R.readout () p i.val = r.val) ∧
    (∀ (s : PathIndex 5) (i : PathIndex (5 * p)), i = columnPivot hp hp5 s ↔
      foldedResidue 5 i.val = s.val ∧ foldedResidue p i.val = 0)

private theorem pivotZero_fails : ¬ pivotArena.Law rowZero := by
  intro h
  let r : PathIndex 13 := ⟨1, by decide⟩
  have hp : Nat.Prime 13 := by decide
  have hp5 : 13 ≠ 5 := by decide
  have he := ((h hp hp5).1 r (rowPivot hp hp5 r)).mp rfl
  exact (by decide : ¬ (0 : ℕ) = 1) he.2

def pivotFamily : Registration pivotArena (type_of% @private_pivots) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@private_pivots, rowZero, pivotZero_fails⟩
  sensitivity := sensitivity _ rowActual rowZero pivotZero_fails
  dependence := rowDependence

private abbrev relationArena : Arena where
  signature := rowSignature
  Law R := ∀ {p : ℕ} (_ : p.Prime) (_ : Odd p) (_ : p ≠ 5) (c : PathIndex (5 * p) → ℤ),
    (∑ i, (c i : ℝ) * frequency (5 * p) i) = 0 ↔
      ∃! w : (PathIndex p → ℤ) × (PathIndex 5 → ℤ), ∀ i,
        c i = (∑ r : PathIndex p, if r.val = R.readout () p i.val then w.1 r else 0) +
          (∑ s : PathIndex 5, if s.val = foldedResidue 5 i.val then w.2 s else 0)

private theorem relationZero_fails : ¬ relationArena.Law rowZero := by
  intro h
  have hsum : (∑ i : PathIndex (5 * 13), ((0 : ℤ) : ℝ) * frequency (5 * 13) i) = 0 := by simp
  obtain ⟨w, _, hw⟩ := (h (p := 13) (by decide) (by decide) (by decide) (fun _ => 0)).mp hsum
  let zeroPair : (PathIndex 13 → ℤ) × (PathIndex 5 → ℤ) := (fun _ => 0, fun _ => 0)
  let onePair : (PathIndex 13 → ℤ) × (PathIndex 5 → ℤ) := (fun _ => 1, fun _ => 0)
  have hz := hw zeroPair (by intro i; simp [zeroPair])
  have ho := hw onePair (by
    intro i
    have hr (r : PathIndex 13) : r.val ≠ 0 := fun he =>
      (Nat.not_succ_le_zero _) (he ▸ (Finset.mem_Icc.mp r.property).1)
    simp only [onePair, rowZero, realize, hr, ite_false, ite_self, Finset.sum_const_zero, add_zero])
  let r : PathIndex 13 := ⟨1, by decide⟩
  exact (by decide : ¬ (0 : ℤ) = 1) (congrArg (fun pair => pair.1 r) (hz.trans ho.symm))

def relationFamily : Registration relationArena (type_of% @sum_frequencies_eq_zero_iff) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@sum_frequencies_eq_zero_iff, rowZero, relationZero_fails⟩
  sensitivity := sensitivity _ rowActual rowZero relationZero_fails
  dependence := rowDependence

private abbrev cardinalitiesArena : Arena where
  signature := rowSignature
  Law R := ∀ {p : ℕ} (_ : p.Prime) (_ : Odd p) (_ : p ≠ 5) (r : PathIndex p) (s : PathIndex 5),
    ((Finset.univ : Finset (PathIndex (5 * p))).filter
      (fun i => R.readout () p i.val = r.val)).card = 5 ∧
    ((Finset.univ : Finset (PathIndex (5 * p))).filter
      (fun i => foldedResidue 5 i.val = s.val)).card = p ∧
    ((Finset.univ : Finset (PathIndex (5 * p))).filter
      (fun i => foldedResidue p i.val = r.val ∧ foldedResidue 5 i.val = s.val)).card = 2

private theorem cardinalitiesZero_fails : ¬ cardinalitiesArena.Law rowZero := by
  intro h
  have hrow := (h (p := 13) (by decide) (by decide) (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩).1
  simp [rowZero, realize] at hrow

def cardinalitiesFamily : Registration cardinalitiesArena (type_of% @block_cardinalities) where
  actual := rowActual
  bridge := Iff.rfl
  variation := ⟨@block_cardinalities, rowZero, cardinalitiesZero_fails⟩
  sensitivity := sensitivity _ rowActual rowZero cardinalitiesZero_fails
  dependence := rowDependence

def pivotAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@private_pivots) (Realization rowSignature) Unit Unit where
  unitName := Lean.Name.str ``private_pivots "__information_unit"
  realizationName := ``pivotFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pivotArena⟩
  objectArena := .source ⟨pivotArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source pivotArena ⟨pivotFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ p i => foldedResidue p i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "body", "body", "arg", "arg",
        "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def relationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sum_frequencies_eq_zero_iff) (Realization rowSignature) Unit Unit where
  unitName := Lean.Name.str ``sum_frequencies_eq_zero_iff "__information_unit"
  realizationName := ``relationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨relationArena⟩
  objectArena := .source ⟨relationArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source relationArena ⟨relationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ p i => foldedResidue p i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "body", "body", "arg",
        "fn", "arg", "arg", "body", "fn", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def cardinalitiesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@block_cardinalities) (Realization rowSignature) Unit Unit where
  unitName := Lean.Name.str ``block_cardinalities "__information_unit"
  realizationName := ``cardinalitiesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cardinalitiesArena⟩
  objectArena := .source ⟨cardinalitiesArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source cardinalitiesArena ⟨cardinalitiesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize rowSignature (fun _ p i => foldedResidue p i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg",
        "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.PathUniformMixing.FivePrimeRelations
