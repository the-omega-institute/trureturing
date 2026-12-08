import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open _root_.D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight (QubitIndex)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
  (matrixOfChannel signedReadout tomographicLaw)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell (twoPointMarginal)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal (JointTable HasMarginals xorWeight)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration (coefficient observedCycle)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling

abbrev bellSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 4 → ℝ) (fun _ => Fin 4 → ℝ)

def bellActual : Realization bellSignature :=
  realize bellSignature (fun _ _ μ axis =>
    sampledBellLaw μ (matrixOfChannel (calibrationWitnessChannel axis)) 0) (fun e => nomatch e)

def bellRejected : Realization bellSignature :=
  realize bellSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev bellArena : Arena where
  signature := bellSignature
  Law model := ∀ (μ : Fin 4 → ℝ) (_total : ∑ a, μ a = 1),
    let q0 := model.readout () () μ
    ((∀ a, μ a = 1 / 4) ↔
      ∀ (C : QuantumChannel (QubitIndex 2) (QubitIndex 2)) (reverse : Bool),
        let Λ := matrixOfChannel C
        ∃ m : JointTable,
          HasMarginals (tomographicLaw (fun a => signedReadout Λ a 0))
            (tomographicLaw (signedReadout Λ 0)) m ∧
          xorWeight m = sampledBellLaw μ Λ ∧
          ∀ k, coefficient m (observedCycle reverse k) =
            signedReadout Λ (observedCycle reverse k).1 (observedCycle reverse k).2) ∧
    (∀ axis, axis ≠ 0 → q0 axis = μ 0 + μ axis) ∧
    ((¬ ∀ a, μ a = 1 / 4) → ∃ axis ≠ 0,
      let Λ := matrixOfChannel (calibrationWitnessChannel axis)
      let p := tomographicLaw (fun a => signedReadout Λ a 0)
      let r := tomographicLaw (signedReadout Λ 0)
      p = twoPointMarginal axis (1 / 2) ∧ r = twoPointMarginal axis (1 / 2) ∧ q0 axis ≠ 1 / 2 ∧
        ∀ reverse, ∃ k, avoidsAxis axis (observedCycle reverse k) ∧
          signedReadout Λ (observedCycle reverse k).1 (observedCycle reverse k).2 = 0 ∧
          ∀ m : JointTable, HasMarginals p r m → xorWeight m = sampledBellLaw μ Λ →
            coefficient m (observedCycle reverse k) = 2 * q0 axis - 1)

private def uniformInput : Fin 4 → ℝ := fun _ => 1 / 4

private def pointInput : Fin 4 → ℝ := ![1, 0, 0, 0]

private theorem uniform_total : ∑ a, uniformInput a = 1 := by
  norm_num [uniformInput, Fin.sum_univ_four]

private theorem point_total : ∑ a, pointInput a = 1 := by
  norm_num [pointInput, Fin.sum_univ_four]

private theorem rejectedLaw : ¬ bellArena.Law bellRejected := by
  intro h
  have hq := (h uniformInput uniform_total).2.1 1 (by decide)
  change (0 : ℝ) = uniformInput 0 + uniformInput 1 at hq
  norm_num [uniformInput] at hq

private theorem dependence : ObservationalDependence bellSignature bellActual := by
  intro role
  refine ⟨(), uniformInput, pointInput, ?_⟩
  intro h
  have hu := (uniform_bell_sampling_cycle_iff uniformInput uniform_total).2.1 1 (by decide)
  have hp := (uniform_bell_sampling_cycle_iff pointInput point_total).2.1 1 (by decide)
  have he := congrFun h (1 : Fin 4)
  change sampledBellLaw uniformInput (matrixOfChannel (calibrationWitnessChannel 1)) 0 =
    sampledBellLaw pointInput (matrixOfChannel (calibrationWitnessChannel 1)) 0 at he
  change sampledBellLaw uniformInput (matrixOfChannel (calibrationWitnessChannel 1)) 0 =
    uniformInput 0 + uniformInput 1 at hu
  change sampledBellLaw pointInput (matrixOfChannel (calibrationWitnessChannel 1)) 0 =
    pointInput 0 + pointInput 1 at hp
  rw [hu, hp] at he
  norm_num [uniformInput, pointInput] at he

def bellSource : Registration bellArena (type_of% @uniform_bell_sampling_cycle_iff) where
  actual := bellActual
  bridge := Iff.rfl
  variation := ⟨@uniform_bell_sampling_cycle_iff, bellRejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity bellArena.Law
    bellActual bellRejected rejectedLaw
  dependence := dependence

def bellRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@uniform_bell_sampling_cycle_iff) (Realization bellSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling.bellUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling.bellSource
  realizationSource := none
  generated := false
  arena := .source ⟨bellArena⟩
  objectArena := .source ⟨bellArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bellArena ⟨bellSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bellSignature (fun _ _ μ axis =>
    sampledBellLaw μ (matrixOfChannel (calibrationWitnessChannel axis)) 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling
