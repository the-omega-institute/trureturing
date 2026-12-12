import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalReturnFormulas
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RayMeasurements
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm
open LeanInformationAudit Matrix

noncomputable section

abbrev signature : Signature := _root_.Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => Matrix (Fin 3) (Fin 3) ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ => frobeniusSquared) Empty.elim

def shifted : Realization signature :=
  realize signature (fun _ _ A => frobeniusSquared A + 1) Empty.elim

def arena : Arena where
  signature := signature
  Law R := ∀ (weight : GateLabel → ℝ), (∑ label, weight label) = 1 →
    let C := physicalPairedChannel weight
    let L := leftBlock weight
    let R₀ := rightBlock weight
    let K := joinedBlock weight
    C.trace / 16 = 1 / 16 ∧
    (∑ q : Fin 12, physicalRayReturn C q) / 12 = 1 / 4 ∧
    ((C*C).trace - C.trace) / 16 =
      (R.readout () () L + frobeniusSquared R₀ + frobeniusSquared K) / 16 ∧
    ((∑ q : Fin 12, physicalRayReturn (C*C) q) - ∑ q : Fin 12, physicalRayReturn C q) / 12 =
      frobeniusSquared K / 12

private theorem shifted_law_false : ¬ arena.Law shifted := by
  intro bad
  let key : GateLabel := (0, 0)
  let weight : GateLabel → ℝ := fun label => if label = key then 1 else 0
  have normalized : (∑ label, weight label) = 1 := by simp [weight]
  have baseline := (physical_paired_return_formulas weight normalized).2.2.1
  have perturbed := (bad weight normalized).2.2.1
  change _ = (frobeniusSquared (leftBlock weight) + 1 +
    frobeniusSquared (rightBlock weight) + frobeniusSquared (joinedBlock weight)) / 16 at perturbed
  linarith

private theorem observed_dependence : ObservationalDependence signature actual := by
  intro role
  let ones : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ => 1
  refine ⟨(), 0, ones, ?_⟩
  change frobeniusSquared (0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ frobeniusSquared ones
  norm_num [frobeniusSquared, ones, Fin.sum_univ_three]

def evidence : Registration arena (type_of% @physical_paired_return_formulas) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨physical_paired_return_formulas, shifted, shifted_law_false⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_law_false
  dependence := observed_dependence

def registerPhysicalPairedReturnFormulas :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@physical_paired_return_formulas) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks.physicalPairedReturnFormulas
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => frobeniusSquared) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "arg", "fn",
        "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks.Reflection

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalReturnFormulas
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns (oneStep)
open LeanInformationAudit Matrix

noncomputable section

abbrev Action := Matrix Coordinate Coordinate ℝ

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Action) (fun _ => Action)

def actual : Realization signature := realize signature (fun _ _ => oneStep) Empty.elim

def erased : Realization signature := realize signature (fun _ _ _ => 0) Empty.elim

def arena : Arena where
  signature := signature
  Law R := ∀ (weight : GateLabel → ℝ),
    pairedAction weight = R.readout () () (∑ label, weight label • addressedAction label)

private theorem erased_law_false : ¬ arena.Law erased := by
  intro failure
  let key : GateLabel := (0,0)
  let weight : GateLabel → ℝ := fun label => if label = key then 1 else 0
  have zero : pairedAction weight = 0 := failure weight
  have sum := pairedAction_trace weight
  rw [zero, Matrix.trace_zero] at sum
  have one : (∑ label, weight label) = 1 := by simp [weight]
  rw [one] at sum
  norm_num at sum

private theorem observed_dependence : ObservationalDependence signature actual := by
  intro role
  let C : Action := fun _ _ => 1
  refine ⟨(), 0, C, ?_⟩
  intro same
  change oneStep (0 : Action) = oneStep C at same
  have entry := congrFun (congrFun same ((0,0) : Coordinate)) ((0,0) : Coordinate)
  norm_num [oneStep, C, Matrix.add_apply, Matrix.transpose_apply] at entry
  change (1 + 1 : ℝ) = 0 at entry
  norm_num at entry

def evidence : Registration arena (type_of% @paired_channel_eq_self_adjoint_part) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨paired_channel_eq_self_adjoint_part, erased, erased_law_false⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_law_false
  dependence := observed_dependence

def registerPairedSelfAdjointPart :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@paired_channel_eq_self_adjoint_part) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks.Reflection.pairedSelfAdjointPart
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks.Reflection.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => oneStep) Empty.elim)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks.Reflection
