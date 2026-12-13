import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritAxialPhaseCrossing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritAxialPhaseCrossing

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.QuantumChannels.CyclicPauli
open QutritKernelPhase QutritKernelPhase.Axial

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Bool (fun _ => ℂ) (fun _ => Set ℂ)

private def actual : Realization signature :=
  realize signature (fun _ c z => rightKernelPairings c (4/21) (phaseKernel z))
    (fun a => nomatch a)

private def emptyReadout : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun a => nomatch a)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have hzero : (0 : ℝ) ∈ Set.Icc 0 (Real.pi/2) :=
    ⟨le_rfl, (half_pos Real.pi_pos).le⟩
  have hstar : crossingAngle ∈ Set.Icc 0 (Real.pi/2) :=
    ⟨crossingAngle_mem.1.le, crossingAngle_mem.2.le⟩
  obtain ⟨hleft, hpos, _, _⟩ := angle_crossing hzero false
  obtain ⟨hright, _, heq, _⟩ := angle_crossing hstar false
  refine ⟨false, angleParameter 0, angleParameter crossingAngle, ?_⟩
  change rightKernelPairings false (4/21) (phaseKernel (angleParameter 0)) ≠
    rightKernelPairings false (4/21) (phaseKernel (angleParameter crossingAngle))
  intro hsame
  rw [hsame] at hleft
  have hmin := Complex.ofReal_injective (hleft.unique hright)
  exact (hpos.mpr crossingAngle_mem.1).ne' (hmin.trans (heq.mpr rfl))

private abbrev crossingArena : Arena where
  signature := signature
  Law R := ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) (Real.pi/2) → ∀ c : Bool,
    let z := angleParameter θ
    let m := physicalMinimum z
    IsLeast (R.readout () c z) (m : ℂ) ∧
      (0 < m ↔ θ < crossingAngle) ∧ (m = 0 ↔ θ = crossingAngle) ∧
      (m < 0 ↔ crossingAngle < θ)

private theorem emptyFailsCrossing : ¬ crossingArena.Law emptyReadout := by
  intro h
  have hstar : crossingAngle ∈ Set.Icc 0 (Real.pi/2) :=
    ⟨crossingAngle_mem.1.le, crossingAngle_mem.2.le⟩
  exact (h hstar false).1.1

def crossingSourceRegistration :
    Registration crossingArena (type_of% (@angle_crossing)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@angle_crossing, emptyReadout, emptyFailsCrossing⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ emptyFailsCrossing
  dependence := dependence

def crossingAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@angle_crossing) (Realization signature) Unit Unit where
  unitName := .str ``crossingSourceRegistration "unit"
  realizationName := ``crossingSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨crossingArena⟩
  objectArena := .source ⟨crossingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source crossingArena ⟨crossingSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c z => rightKernelPairings c (4/21) (phaseKernel z))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritAxialPhaseCrossing
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev attainmentArena : Arena where
  signature := signature
  Law R := ∀ {z : ℂ}, Complex.normSq z = 4 → ∀ c : Bool,
    ∃ B : Matrix Site Site ℂ,
      let A := unitFrame c * B * (unitFrame c)ᴴ
      B *ᵥ phaseKernel z = 0 ∧ A.rank = 3 ∧ frobSq A = 1 ∧
        pairing (normalizedChoi c (-(4/21))) A = (physicalMinimum z : ℂ) ∧
        IsLeast (R.readout () c z) (physicalMinimum z : ℂ)

private theorem emptyFailsAttainment : ¬ attainmentArena.Law emptyReadout := by
  intro h
  have hz : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  obtain ⟨B, hB⟩ := h hz false
  exact hB.2.2.2.2.1

def attainmentSourceRegistration :
    Registration attainmentArena (type_of% (@physical_rank_three_attainment)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@physical_rank_three_attainment, emptyReadout, emptyFailsAttainment⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ emptyFailsAttainment
  dependence := dependence

def attainmentAudit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_rank_three_attainment) (Realization signature) Unit Unit where
  unitName := .str ``attainmentSourceRegistration "unit"
  realizationName := ``attainmentSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨attainmentArena⟩
  objectArena := .source ⟨attainmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source attainmentArena ⟨attainmentSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c z => rightKernelPairings c (4/21) (phaseKernel z))
    (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritAxialPhaseCrossing
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQutritAxialPhaseCrossing
