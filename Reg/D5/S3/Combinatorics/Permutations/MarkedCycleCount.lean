import D5.S3.Combinatorics.Permutations.MarkedCycleCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source audits for the marked cycle class and aggregate counts. -/

open _root_.D5.S3.Combinatorics.Permutations.MarkedCycleCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Permutations.MarkedCycleCount

universe u
noncomputable section

namespace CommonCycle

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig := realize sig (fun _ _ n => n) (fun e => nomatch e)
private def rejected : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] (k h : ℕ), 0 < k → h < k →
    k ≤ Fintype.card I →
    Nat.card {w : MarkedPerm I // D5.S3.Combinatorics.Permutations.MarkedCycleCount.SameCycleGap (R.readout () () k) h w} =
      (Fintype.card I).factorial ∧
    (3 ≤ k → ∀ w : MarkedPerm I, D5.S3.Combinatorics.Permutations.MarkedCycleCount.SameCycleGap k h w →
        (Separate w ↔ 3 ≤ h ∧ h+3 ≤ k))

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro H
  let I := ULift.{u} (Fin 3)
  have h := (H (I := I) 3 1 (by decide) (by decide) (by decide)).1
  let empty : IsEmpty {w : MarkedPerm I // D5.S3.Combinatorics.Permutations.MarkedCycleCount.SameCycleGap 0 1 w} := ⟨fun w => by
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
      (w.val.perm.injective.mem_periodicPts w.val.first)
    have hz : Function.minimalPeriod w.val.perm w.val.first = 0 := w.property.1
    exact hpos.ne' hz⟩
  change Nat.card {w : MarkedPerm I // D5.S3.Combinatorics.Permutations.MarkedCycleCount.SameCycleGap 0 1 w} = (Fintype.card I).factorial at h
  rw [Nat.card_eq_zero.mpr (Or.inl empty)] at h
  exact (Nat.factorial_pos _).ne h

def source : Registration arena.{u} (type_of% @count_one.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨count_one, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun r => ⟨(), 0, 1, by cases r; decide⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@count_one.{u}) (Realization sig) Unit Unit where
  unitName := .str ``count_one "audit"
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
  readout := some (realize sig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.MarkedCycleCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg", "arg", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CommonCycle

namespace DifferentCycles

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig := realize sig (fun _ _ n => n) (fun e => nomatch e)
private def rejected : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {I : Type u} [Fintype I] (k l : ℕ), 0 < k → 0 < l →
    k+l ≤ Fintype.card I →
    Nat.card {w : MarkedPerm I // DistinctCycleLengths (R.readout () () k) l w} =
      (Fintype.card I).factorial ∧
    (3 ≤ k → 3 ≤ l → ∀ w : MarkedPerm I, DistinctCycleLengths k l w → Separate w)

private theorem bad : ¬ arena.{u}.Law rejected := by
  intro H
  let I := ULift.{u} (Fin 6)
  have h := (H (I := I) 3 1 (by decide) (by decide) (by decide)).1
  let empty : IsEmpty {w : MarkedPerm I // DistinctCycleLengths 0 1 w} := ⟨fun w => by
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
      (w.val.perm.injective.mem_periodicPts w.val.first)
    have hz : Function.minimalPeriod w.val.perm w.val.first = 0 := w.property.1
    exact hpos.ne' hz⟩
  change Nat.card {w : MarkedPerm I // DistinctCycleLengths 0 1 w} = (Fintype.card I).factorial at h
  rw [Nat.card_eq_zero.mpr (Or.inl empty)] at h
  exact (Nat.factorial_pos _).ne h

def source : Registration arena.{u} (type_of% @count_two.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨count_two, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := fun r => ⟨(), 0, 1, by cases r; decide⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@count_two.{u}) (Realization sig) Unit Unit where
  unitName := .str ``count_two "audit"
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
  readout := some (realize sig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.MarkedCycleCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "fn", "arg", "arg", "arg", "body", "fn", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DifferentCycles

namespace Aggregate

private abbrev Inputs := Σ I : Type u, Fintype I

private abbrev sig := signature Inputs.{u} (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig.{u} := realize sig.{u} (fun _ _ n => n.factorial) (fun e => nomatch e)
private def rejected : Realization sig.{u} := realize sig.{u} (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} [Fintype I], 4 ≤ Fintype.card I →
    let n := Fintype.card I
    Nat.card {w : MarkedPerm I // Legal w} = R.readout () ⟨I, inferInstance⟩ n * (n*n + 9 - 5*n) ∧
    Nat.card {w : MarkedPerm I // Legal w ∧ Separate w} = n.factorial * (n-5) * (n-4) ∧
    Nat.card {w : MarkedPerm I // Legal w ∧ InSameCycle w} = (n.choose 2 - 1) * n.factorial ∧
    Nat.card {w : MarkedPerm I // Legal w ∧ ¬ InSameCycle w} = (n-4).choose 2 * n.factorial ∧
    Nat.card {w : MarkedPerm I // (Legal w ∧ InSameCycle w) ∧ Separate w} =
      (n-4).choose 2 * n.factorial ∧
    Nat.card {w : MarkedPerm I // (Legal w ∧ ¬ InSameCycle w) ∧ Separate w} =
      (n-4).choose 2 * n.factorial

private theorem bad : ¬ arena.{u}.Law rejected.{u} := by
  intro h
  let I := ULift.{u} (Fin 6)
  have hn : 4 ≤ Fintype.card I := by decide
  have h0 := (h (I := I) hn).1
  have h1 := (total_counts (I := I) hn).1
  change Nat.card {w : MarkedPerm I // Legal w} = 0 at h0
  rw [h0] at h1
  change 0 = Nat.factorial 6 * (6 * 6 + 9 - 5 * 6) at h1
  exact (Nat.mul_pos (Nat.factorial_pos 6) (by decide)).ne h1

def source : Registration arena.{u} (type_of% @total_counts.{u}) where
  actual := actual.{u}
  bridge := Iff.rfl
  variation := ⟨total_counts, rejected.{u}, bad.{u}⟩
  sensitivity := sensitivity arena.Law actual.{u} rejected.{u} bad.{u}
  dependence := by
    intro r
    refine ⟨⟨ULift.{u} (Fin 6), inferInstance⟩, 1, 2, ?_⟩
    cases r
    decide

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@total_counts.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``total_counts "audit"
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
  readout := some (realize sig.{u} (fun _ _ n => n.factorial) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Permutations.MarkedCycleCount
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Aggregate

end

end Reg.D5.S3.Combinatorics.Permutations.MarkedCycleCount
