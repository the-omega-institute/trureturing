import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw
import Reg.Support.SingleDependentReadout

/-! Source-bound audits of the actual joint event mass and signed period count. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw

open scoped BigOperators Classical
open _root_.D5.S1.Dynamics.PeriodicOrbits.FinitePermutationStatistics
open _root_.D5.S3.FiniteGroups.PowerMaps.CyclePartitionPower
open _root_.D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev jointSignature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => JointOutcome n → Prop) (fun _ => ℚ)

private def jointActual : Realization jointSignature :=
  realize jointSignature
    (fun _ _ event => uniformPairMass (fun g => event (jointStatistics g)))
    (fun e => nomatch e)

private def jointRejected : Realization jointSignature :=
  realize jointSignature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Vary the mass of joint events in the first clause of the full result. -/
abbrev jointArena : Arena where
  signature := jointSignature
  Law R := ∀ n : ℕ,
      (∀ event : JointOutcome n → Prop,
        R.readout () n event =
          ∑ p ∈ Finset.univ.filter (fun p => event (gcdJointStatistics p)),
            partitionPairWeight p) ∧
      (∀ (a : Fin n.factorial → ℕ) (t : Fin (n.factorial + 1) → ℕ),
        uniformPairMass (fun g => jointStatistics g = (a, t)) =
          ∑ p ∈ Finset.univ.filter (fun p =>
            gcdPeriodVector p = a ∧ (fun k : Fin (n.factorial + 1) =>
              gcdFixedSubsetCount p k.val) = t),
            1 / ((centralizerFactor p.1 : ℚ) * (centralizerFactor p.2 : ℚ))) ∧
      (∀ a : Fin n.factorial → ℕ,
        uniformPairMass (fun g => (jointStatistics g).1 = a) =
          ∑ p ∈ Finset.univ.filter (fun p => gcdPeriodVector p = a), partitionPairWeight p) ∧
      (∀ (m : ℕ) (period a : Fin m → ℕ),
        uniformPairMass (fun (g : PermutationPair n) =>
            (fun i => periodCount (translation g.1 g.2) (period i)) = a) =
          ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
            (fun i => (gcdPeriodInversion p (period i)).toNat) = a),
            partitionPairWeight p) ∧
      (∀ t : Fin (n.factorial + 1) → ℕ,
        uniformPairMass (fun g => (jointStatistics g).2 = t) =
          ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) =>
            (fun k : Fin (n.factorial + 1) => gcdFixedSubsetCount p k.val) = t),
            partitionPairWeight p) ∧
      (∀ (k : ℕ), k ≤ n.factorial → ∀ t : ℕ,
        uniformPairMass (fun (g : PermutationPair n) =>
            Nat.card (FixedSizedSubsets (translation g.1 g.2) k) = t) =
          ∑ p ∈ Finset.univ.filter (fun (p : PartitionPair n) => gcdFixedSubsetCount p k = t),
            partitionPairWeight p) ∧
      (∀ (g : PermutationPair n) (j : ℕ), n.factorial < j →
        periodCount (translation g.1 g.2) j = 0) ∧
      (∀ (p : PartitionPair n) (k : ℕ),
        gcdFixedSubsetCount p k =
          ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
            (gcdCycleCount p j).choose (ρ.parts.count j)) ∧
      (∀ (g : PermutationPair n) (k : ℕ),
        Nat.card (FixedSizedSubsets (translation g.1 g.2) k) =
          ∑ ρ : Nat.Partition k, ∏ j ∈ Finset.Icc 1 k,
            (gcdCycleCount (partitionsOfPair g) j).choose (ρ.parts.count j)) ∧
      (∀ p : PartitionPair n,
        gcdFixedSubsetCount p 0 = 1 ∧ gcdFixedSubsetCount p n.factorial = 1) ∧
      (∑ p : PartitionPair n, partitionPairWeight p) = 1 ∧
      (∑ outcome ∈ (Finset.univ : Finset (PartitionPair n)).image gcdJointStatistics,
        uniformPairMass (fun g => jointStatistics g = outcome)) = 1

private theorem jointRejectedLaw : ¬ jointArena.Law jointRejected := by
  intro h
  have hmass := (h 0).1 (fun _ => True)
  have hzero : (0 : ℚ) = 1 := by
    simpa only [jointRejected, realize, Finset.filter_true, sum_partitionPairWeight]
      using hmass
  exact zero_ne_one hzero

private theorem jointDependence : ObservationalDependence jointSignature jointActual := by
  intro role
  refine ⟨0, fun _ => True, fun _ => False, ?_⟩
  have htrue :
      uniformPairMass (n := 0) (fun g => (fun _ : JointOutcome 0 => True) (jointStatistics g)) = 1 := by
    simpa only [Finset.filter_true, sum_partitionPairWeight]
      using (result 0).1 (fun _ => True)
  have hfalse :
      uniformPairMass (n := 0) (fun g => (fun _ : JointOutcome 0 => False) (jointStatistics g)) = 0 := by
    simpa only [Finset.filter_false, Finset.sum_empty]
      using (result 0).1 (fun _ => False)
  change uniformPairMass (n := 0) (fun _ => True) ≠ uniformPairMass (n := 0) (fun _ => False)
  rw [htrue, hfalse]
  exact one_ne_zero

def resultFamily : Registration jointArena (type_of% (@result)) where
  actual := jointActual
  bridge := Iff.rfl
  variation := ⟨result, jointRejected, jointRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    jointArena.Law jointActual jointRejected jointRejectedLaw
  dependence := jointDependence

def resultRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result) (Realization jointSignature) Unit Unit := {
  unitName :=
    `D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw.result.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw.resultFamily
  realizationSource := none
  generated := false
  arena := .source ⟨jointArena⟩
  objectArena := .source ⟨jointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source jointArena ⟨resultFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize jointSignature
    (fun _ _ event => uniformPairMass (fun g => event (jointStatistics g)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw
    definition := none
    coordinates := #[0]
    readouts := #[
      { path := #["body", "fn", "arg", "body", "fn", "arg"]
        stateBinder := 1
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev PeriodParameters := Σ n : ℕ, PermutationPair n

private abbrev periodSignature :=
  Reg.Support.SingleDependentReadout.signature PeriodParameters (fun _ => ℕ) (fun _ => ℤ)

private def periodActual : Realization periodSignature :=
  realize periodSignature (fun _ p j => gcdPeriodInversion (partitionsOfPair p.2) j)
    (fun e => nomatch e)

private def periodRejected : Realization periodSignature :=
  realize periodSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev periodArena : Arena where
  signature := periodSignature
  Law R := ∀ {n : ℕ} (g : PermutationPair n) (j : ℕ),
    R.readout () ⟨n, g⟩ j = (periodCount (translation g.1 g.2) j : ℤ)

private def emptyPermutationPair : PermutationPair 0 := (1, 1)

private theorem emptyPairInversionOne :
    gcdPeriodInversion (partitionsOfPair emptyPermutationPair) 1 = 1 := by
  have htotal := (gcdPeriodInversion_spec (partitionsOfPair emptyPermutationPair)).2.2
  simpa only [Nat.factorial_zero, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one] using htotal

private theorem periodRejectedLaw : ¬ periodArena.Law periodRejected := by
  intro h
  have hzero := h emptyPermutationPair 1
  change (0 : ℤ) = (periodCount (translation emptyPermutationPair.1 emptyPermutationPair.2) 1 : ℤ)
    at hzero
  exact zero_ne_one
    (hzero.trans ((gcdPeriodInversion_eq_periodCount emptyPermutationPair 1).symm.trans
      emptyPairInversionOne))

private theorem periodDependence : ObservationalDependence periodSignature periodActual := by
  intro role
  refine ⟨⟨0, emptyPermutationPair⟩, 0, 1, ?_⟩
  change gcdPeriodInversion (partitionsOfPair emptyPermutationPair) 0 ≠
    gcdPeriodInversion (partitionsOfPair emptyPermutationPair) 1
  rw [emptyPairInversionOne]
  simp only [gcdPeriodInversion, periodInversion, Nat.divisors_zero, Finset.sum_empty]
  exact (zero_ne_one : (0 : ℤ) ≠ 1)

def periodFamily : Registration periodArena (type_of% (@gcdPeriodInversion_eq_periodCount)) where
  actual := periodActual
  bridge := Iff.rfl
  variation := ⟨@gcdPeriodInversion_eq_periodCount, periodRejected, periodRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    periodArena.Law periodActual periodRejected periodRejectedLaw
  dependence := periodDependence

def periodRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@gcdPeriodInversion_eq_periodCount) (Realization periodSignature) Unit Unit := {
  unitName :=
    `D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw.gcdPeriodInversion_eq_periodCount.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw.periodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena⟩
  objectArena := .source ⟨periodArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source periodArena ⟨periodFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize periodSignature
    (fun _ p j => gcdPeriodInversion (partitionsOfPair p.2) j)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "fn", "arg"]
        stateBinder := 2
        functionOperand := false
        stateOperand := none
        booleanPredicate := false }]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.GroupActions.BouthatTripathiRandomPairLaw
