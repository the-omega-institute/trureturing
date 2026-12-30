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

end

end Reg.D5.S3.ArithSums.RoundedSumFiber
