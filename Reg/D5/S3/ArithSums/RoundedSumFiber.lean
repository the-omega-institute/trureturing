import D5.S3.ArithSums.RoundedSumFiber
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the maximum rounded sum fiber. -/

namespace Reg.D5.S3.ArithSums.RoundedSumFiber

open _root_.D5.S3.ArithSums.RoundedSumFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization sig := realize sig (fun _ _ m => m) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ m : ℕ, 2 ≤ m → Even m →
      (∀ y : Fin m → ℤ, Finite {x : Fin m → ℤ // rounded m x = y} ∧
        Nat.card {x : Fin m → ℤ // rounded m x = y} ≤ bound m) ∧
      0 < maximizingLabel m ∧
      Nat.card {x : Fin m → ℤ // rounded m x = fun _ => maximizingLabel m} =
        bound (R.readout () () m)

private theorem bad : ¬ arena.Law erased := by
  intro h
  have hm : Even (2 : ℕ) := ⟨1, rfl⟩
  have hp := (sharp_fiber 2 (by decide) hm).2.2
  have he := (h 2 (by decide) hm).2.2
  change Nat.card {x : Fin 2 → ℤ // rounded 2 x = fun _ => maximizingLabel 2} = bound 0 at he
  rw [hp] at he
  exact (by decide : bound 2 ≠ bound 0) he

def source : Registration arena (type_of% @sharp_fiber) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_fiber, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_fiber) (Realization sig) Unit Unit where
  unitName := .str ``sharp_fiber "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.RoundedSumFiber
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


private def inflated : Realization sig := realize sig (fun _ _ _ => 4) (fun e => nomatch e)

namespace Coordinate

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ m : ℕ, 2 ≤ m → Even m → ∀ i : Fin m,
    (∀ x x' : Fin m → ℤ, rounded m x = rounded m x' →
      |x i-x' i| ≤ coordinateBound m) ∧
    ∃ x x' : Fin m → ℤ, rounded m x = rounded m x' ∧
      (∀ j, 0 < rounded m x j) ∧ x i-x' i = coordinateBound (R.readout () () m)


private theorem bad : ¬ arena.Law inflated := by
  intro h
  obtain ⟨x,x',hr,_,hd⟩ := (h 2 (by decide) ⟨1,rfl⟩ 0).2
  have hb := (sharp_coordinate 2 (by decide) ⟨1,rfl⟩ 0).1 x x' hr
  change x 0-x' 0 = coordinateBound 4 at hd
  rw [hd] at hb
  norm_num [coordinateBound] at hb

def source : Registration arena (type_of% @sharp_coordinate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_coordinate, inflated, bad⟩
  sensitivity := sensitivity arena.Law actual inflated bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_coordinate) (Realization sig) Unit Unit where
  unitName := .str ``sharp_coordinate "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.RoundedSumFiber
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Coordinate

namespace Single

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ m : ℕ, 0 < m → ∀ i : Fin m,
    (∀ x x' : Fin m → ℤ, rounded m x = rounded m x' →
      (∀ j, j ≠ i → x j = x' j) → |x i-x' i| ≤ (m : ℤ)-1) ∧
    ∃ x x' : Fin m → ℤ, rounded m x = rounded m x' ∧
      (∀ j, rounded m x j = 1) ∧
      (∀ j, j ≠ i → x j = x' j) ∧ x i-x' i = (R.readout () () m : ℤ)-1

private theorem bad : ¬ arena.Law inflated := by
  intro h
  obtain ⟨x,x',hr,_,hoff,hd⟩ := (h 2 (by decide) 0).2
  have hb := (sharp_single_coordinate 2 (by decide) 0).1 x x' hr hoff
  change x 0-x' 0 = (4 : ℤ)-1 at hd
  rw [hd] at hb
  norm_num at hb

def source : Registration arena (type_of% @sharp_single_coordinate) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_single_coordinate, inflated, bad⟩
  sensitivity := sensitivity arena.Law actual inflated bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_single_coordinate) (Realization sig) Unit Unit where
  unitName := .str ``sharp_single_coordinate "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ m => m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ArithSums.RoundedSumFiber
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Single

end

end Reg.D5.S3.ArithSums.RoundedSumFiber
