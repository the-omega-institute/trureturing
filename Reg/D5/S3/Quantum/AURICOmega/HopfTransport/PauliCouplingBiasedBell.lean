import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
open _root_.D5.S3.Quantum.Foundation.FiniteTraceDistance (act)
open _root_.D5.S3.Quantum.FiniteDimensional (bornProbability)
open scoped BigOperators

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell

abbrev bellGapSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Fin 4) (fun _ => Fin 4 → ℝ) (fun _ => ℝ)

def bellGapActual : Realization bellGapSignature :=
  realize bellGapSignature (fun _ axis μ => optimalCalibrationGap μ axis) (fun e => nomatch e)

def bellGapRejected : Realization bellGapSignature :=
  realize bellGapSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev bellGapArena : Arena where
  signature := bellGapSignature
  Law model := ∀ (axis : Fin 4) (μ : Fin 4 → ℝ)
    (_hnn : ∀ a, 0 ≤ μ a) (_htotal : ∑ a, μ a = 1),
    let gap := model.readout () axis μ
    (axis ≠ 0 → μ 0 + μ axis ≠ 1 / 2 → SharpRotationObstruction μ axis gap) ∧
    (¬ (∀ a, μ a = 1 / 4) →
      ∃ t ≠ 0, SharpRotationObstruction μ t (optimalCalibrationGap μ t))

private def pointInput : Fin 4 → ℝ := ![1, 0, 0, 0]

private def uniformInput : Fin 4 → ℝ := fun _ => 1 / 4

private theorem bellGapRejectedLaw : ¬ bellGapArena.Law bellGapRejected := by
  intro h
  have nonnegative : ∀ a, 0 ≤ pointInput a := by intro a; fin_cases a <;> norm_num [pointInput]
  have normalized : ∑ a, pointInput a = 1 := by norm_num [Fin.sum_univ_four, pointInput]
  have obstruction : SharpRotationObstruction pointInput 3 0 :=
    (h 3 pointInput nonnegative normalized).1 (by decide) (by norm_num [pointInput])
  obtain ⟨_, _, _, _, _, _, _, _, _, hpos, _, _, _⟩ := obstruction
  exact lt_irrefl 0 hpos

private theorem bellGapDependence : ObservationalDependence bellGapSignature bellGapActual := by
  intro role
  refine ⟨3, uniformInput, pointInput, ?_⟩
  change optimalCalibrationGap uniformInput 3 ≠ optimalCalibrationGap pointInput 3
  norm_num [optimalCalibrationGap, heavierHalfPairMass, uniformInput, pointInput]

def bellGapSource : Registration bellGapArena (type_of% @biased_bell_calibration_obstruction) where
  actual := bellGapActual
  bridge := Iff.rfl
  variation := ⟨@biased_bell_calibration_obstruction, bellGapRejected, bellGapRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity bellGapArena.Law
    bellGapActual bellGapRejected bellGapRejectedLaw
  dependence := bellGapDependence

def bellGapRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@biased_bell_calibration_obstruction) (Realization bellGapSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.bellGapUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.bellGapSource
  realizationSource := none
  generated := false
  arena := .source ⟨bellGapArena⟩
  objectArena := .source ⟨bellGapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bellGapArena ⟨bellGapSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bellGapSignature
    (fun _ axis μ => optimalCalibrationGap μ axis) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev halfMassSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 4 → ℝ) (fun _ => Fin 4 → ℝ)

def halfMassActual : Realization halfMassSignature :=
  realize halfMassSignature (fun _ _ μ t => μ 0 + μ t) (fun e => nomatch e)

def halfMassRejected : Realization halfMassSignature :=
  realize halfMassSignature (fun _ _ _ _ => 1 / 2) (fun e => nomatch e)

abbrev halfMassArena : Arena where
  signature := halfMassSignature
  Law model := ∀ (μ : Fin 4 → ℝ) (_total : ∑ i, μ i = 1)
    (_nonuniform : ¬ ∀ i, μ i = 1 / 4),
    let halfMass := model.readout () () μ
    ∃ t : Fin 4, t ≠ 0 ∧ halfMass t ≠ 1 / 2

private theorem halfMassRejectedLaw : ¬ halfMassArena.Law halfMassRejected := by
  intro h
  have htotal : ∑ i, pointInput i = 1 := by norm_num [pointInput, Fin.sum_univ_four]
  have hnonuniform : ¬ ∀ i, pointInput i = 1 / 4 := by
    intro hu
    have hzero := hu 0
    norm_num [pointInput] at hzero
  obtain ⟨_, _, hbad⟩ := h pointInput htotal hnonuniform
  exact hbad rfl

private theorem halfMassDependence : ObservationalDependence halfMassSignature halfMassActual := by
  intro role
  refine ⟨(), uniformInput, pointInput, ?_⟩
  intro he
  have h := congrFun he (1 : Fin 4)
  change uniformInput 0 + uniformInput 1 = pointInput 0 + pointInput 1 at h
  norm_num [uniformInput, pointInput] at h

def halfMassSource : Registration halfMassArena (type_of% @exists_unbalanced_pair) where
  actual := halfMassActual
  bridge := Iff.rfl
  variation := ⟨@exists_unbalanced_pair, halfMassRejected, halfMassRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity halfMassArena.Law
    halfMassActual halfMassRejected halfMassRejectedLaw
  dependence := halfMassDependence

def halfMassRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exists_unbalanced_pair) (Realization halfMassSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.halfMassUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.halfMassSource
  realizationSource := none
  generated := false
  arena := .source ⟨halfMassArena⟩
  objectArena := .source ⟨halfMassArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source halfMassArena ⟨halfMassSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize halfMassSignature (fun _ _ μ t => μ 0 + μ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

abbrev transitionSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : Fin 4, Σ _ : Fin 4, Σ _ : Fin 4, Bool) (fun _ => ℝ) (fun _ => ℝ)

private def transitionKernel (axis input output : Fin 4) (same : Bool) (s : ℝ) : ℝ :=
  if activePair axis input same then
      if output = input ^^^ axis then 4 * s^2 * (1-s^2)
      else if output = input then 1 - 4 * s^2 * (1-s^2) else 0
    else if output = input then 1 else 0

def transitionActual : Realization transitionSignature :=
  realize transitionSignature (fun _ p s => transitionKernel p.1 p.2.1 p.2.2.1 p.2.2.2 s)
    (fun e => nomatch e)

def transitionRejected : Realization transitionSignature :=
  realize transitionSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev transitionArena : Arena where
  signature := transitionSignature
  Law model := ∀ (axis input output : Fin 4) (same : Bool) (_ht : axis ≠ 0)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1),
    (bornProbability (act (reversedAngleChannel axis c s h same) (singletBell input))
      (singletBell output)).re = model.readout () ⟨axis,input,output,same⟩ s

private theorem transitionRejectedLaw : ¬ transitionArena.Law transitionRejected := by
  intro h
  have hg : (1 : ℝ)^2 + 0^2 = 1 := by norm_num
  have hz := h 1 0 0 true (by decide) 1 0 hg
  change (bornProbability (act (reversedAngleChannel 1 1 0 hg true) (singletBell 0))
    (singletBell 0)).re = (0 : ℝ) at hz
  rw [reversed_angle_bell_probability 1 0 0 true (by decide)] at hz
  norm_num [activePair] at hz

private theorem transitionDependence : ObservationalDependence transitionSignature transitionActual := by
  intro role
  refine ⟨⟨1,2,3,true⟩, 0, 1 / 2, ?_⟩
  change transitionKernel 1 2 3 true 0 ≠ transitionKernel 1 2 3 true (1 / 2)
  have hx : (2 : Fin 4) ^^^ 1 = 3 := by decide
  norm_num [transitionKernel, activePair, hx]

def transitionSource : Registration transitionArena (type_of% @reversed_angle_bell_probability) where
  actual := transitionActual
  bridge := Iff.rfl
  variation := ⟨@reversed_angle_bell_probability, transitionRejected, transitionRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity transitionArena.Law
    transitionActual transitionRejected transitionRejectedLaw
  dependence := transitionDependence

def transitionRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reversed_angle_bell_probability) (Realization transitionSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.transitionUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.transitionSource
  realizationSource := none
  generated := false
  arena := .source ⟨transitionArena⟩
  objectArena := .source ⟨transitionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transitionArena ⟨transitionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize transitionSignature (fun _ p s => transitionKernel p.1 p.2.1 p.2.2.1 p.2.2.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

namespace ReversedAngleAction

open Matrix

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : Fin 4, Σ _ : ℝ, Σ _ : ℝ, Bool) (fun _ => PairMatrix) (fun _ => PairMatrix)

private def averageConjugations (axis : Fin 4) (c s : ℝ) (same : Bool)
    (probe : PairMatrix) : PairMatrix :=
  (1 / 2 : ℂ) •
    (productRotation axis c s same * probe * (productRotation axis c s same)ᴴ +
      productRotation axis c (-s) same * probe * (productRotation axis c (-s) same)ᴴ)

private def actual : Realization signature :=
  realize signature (fun _ ⟨axis, c, s, same⟩ probe => averageConjugations axis c s same probe)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model := ∀ (axis : Fin 4) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
      (same : Bool) (probe : PairMatrix),
    act (reversedAngleChannel axis c s h same) probe =
      model.readout () ⟨axis, c, s, same⟩ probe

private theorem average_at_identity (probe : PairMatrix) :
    averageConjugations 0 1 0 true probe = probe := by
  rw [averageConjugations]
  have hlocal : _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.rotation
      0 1 0 = 1 := by
    simp [_root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.rotation]
  have hrotation : productRotation 0 1 0 true = 1 := by
    simp [productRotation, hlocal]
  rw [neg_zero, hrotation]
  simp only [conjTranspose_one, one_mul, mul_one]
  module

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro law
  have hc : (1 : ℝ)^2 + 0^2 = 1 := by norm_num
  have hz := law 0 1 0 hc true (1 : PairMatrix)
  change act (reversedAngleChannel 0 1 0 hc true) (1 : PairMatrix) = 0 at hz
  rw [reversedAngleChannel_apply] at hz
  change averageConjugations 0 1 0 true (1 : PairMatrix) = 0 at hz
  rw [average_at_identity] at hz
  exact one_ne_zero hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, 1, 0, true⟩, 0, 1, ?_⟩
  change averageConjugations 0 1 0 true 0 ≠ averageConjugations 0 1 0 true 1
  rw [average_at_identity, average_at_identity]
  exact zero_ne_one

def source : Registration arena (type_of% @reversedAngleChannel_apply) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reversedAngleChannel_apply, rejected, rejects_zero⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@reversedAngleChannel_apply) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.reversedAngleChannel_apply.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell.ReversedAngleAction.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨axis, c, s, same⟩ probe => averageConjugations axis c s same probe) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
    definition := none
    coordinates := #[0, 1, 2, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ReversedAngleAction

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
