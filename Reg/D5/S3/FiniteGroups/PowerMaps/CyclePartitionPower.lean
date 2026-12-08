import LeanInformationAuditInterface.Contract.Registration
import D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
import Reg.Support.SingleDependentReadout

/-! The powered full partition depends on the exponent of the actual permutation. -/

set_option autoImplicit false

namespace Reg.D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower

open _root_.D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev Parameters := Σ n : ℕ, Equiv.Perm (Fin n)

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Parameters (fun _ => ℕ)
    (fun p => Nat.Partition p.1)

private def actual : Realization signature :=
  realize signature (fun _ p d => gcdPowerPartition (finPartition p.2) d)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => finPartition p.2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (g : Equiv.Perm (Fin n)) (d : ℕ), 0 < d →
    R.readout () ⟨n, g⟩ d = finPartition (g ^ d)

private def transposition : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem transposition_sq : transposition ^ 2 = 1 := by
  apply Equiv.Perm.ext
  intro x
  rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact Equiv.swap_apply_self (0 : Fin 2) 1 x

private theorem distinctPartitions :
    finPartition transposition ≠ finPartition (1 : Equiv.Perm (Fin 2)) := by
  intro h
  have hconj : IsConj transposition (1 : Equiv.Perm (Fin 2)) :=
    Equiv.Perm.partition_eq_of_isConj.mpr ((finPartition_eq_iff _ _).mp h)
  have heq := congrArg (fun g : Equiv.Perm (Fin 2) => g 0) (isConj_one_left.mp hconj)
  have h10 : (1 : Fin 2) = 0 := by
    simpa only [transposition, Equiv.swap_apply_left, Equiv.Perm.one_apply] using heq
  exact (by decide : (1 : Fin 2) ≠ 0) h10

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro h
  have heq := h transposition 2 (by decide)
  change finPartition transposition = finPartition (transposition ^ 2) at heq
  rw [transposition_sq] at heq
  exact distinctPartitions heq

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨2, transposition⟩, 1, 2, ?_⟩
  change gcdPowerPartition (finPartition transposition) 1 ≠
    gcdPowerPartition (finPartition transposition) 2
  rw [gcdPowerPartition_finPartition transposition 1 (by decide),
    gcdPowerPartition_finPartition transposition 2 (by decide), pow_one, transposition_sq]
  exact distinctPartitions

def gcdPowerFamily : Registration arena (type_of% (@gcdPowerPartition_finPartition)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@gcdPowerPartition_finPartition, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def gcdPowerRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gcdPowerPartition_finPartition) (Realization signature) Unit Unit := {
  unitName :=
    `D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower.gcdPowerPartition_finPartition.__information_unit
  realizationName := `Reg.D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower.gcdPowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨gcdPowerFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p d => gcdPowerPartition (finPartition p.2) d)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "body", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
