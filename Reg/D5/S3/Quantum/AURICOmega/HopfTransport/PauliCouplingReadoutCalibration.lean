import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

set_option autoImplicit false
noncomputable section

open Finset
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration

abbrev calibrationSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def calibrationActual : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ δ => min 1 (9 / 8 * δ)) (fun e => nomatch e)

def calibrationRejected : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev calibrationArena : Arena where
  signature := calibrationSignature
  Law model := ∀ (δ : ℝ) (_ : 0 ≤ δ),
    let largest := model.readout () () δ
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable), (∑ i, p i) = 1 →
      HasMarginals p r m → HasMarginals p r n →
      (∀ k, xorWeight m k = q k) → (∀ k, xorWeight n k = q k) →
      (∀ k, |coefficient m (index k) - coefficient n (index k)| ≤ δ) →
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤ largest) ∧
    ∃ m n : JointTable,
      (∑ i, commonLaw i) = 1 ∧ HasMarginals commonLaw commonLaw m ∧
      HasMarginals commonLaw commonLaw n ∧
      (∀ k, xorWeight m k = commonLaw k) ∧ (∀ k, xorWeight n k = commonLaw k) ∧
      (∀ k, |coefficient m (index k) - coefficient n (index k)| ≤ δ) ∧
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) = largest

private theorem calibrationRejectedLaw : ¬ calibrationArena.Law calibrationRejected := by
  intro h
  obtain ⟨m, n, _, _, _, _, _, _, hmn⟩ := (h 0 le_rfl).2
  change totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
    (fun i => n i.1 i.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
      (fun i => n i.1 i.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem calibrationDependence :
    ObservationalDependence calibrationSignature calibrationActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change min (1 : ℝ) (9 / 8 * 0) ≠ min (1 : ℝ) (9 / 8 * 1)
  norm_num [min_def]

def calibrationSource : Registration calibrationArena (type_of% @fixed_readout_sharp) where
  actual := calibrationActual
  bridge := Iff.rfl
  variation := ⟨@fixed_readout_sharp, calibrationRejected, calibrationRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity calibrationArena.Law
    calibrationActual calibrationRejected calibrationRejectedLaw
  dependence := calibrationDependence

def calibrationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@fixed_readout_sharp) (Realization calibrationSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.calibrationUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.calibrationSource
  realizationSource := none
  generated := false
  arena := .source ⟨calibrationArena⟩
  objectArena := .source ⟨calibrationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source calibrationArena ⟨calibrationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSignature (fun _ _ δ => min 1 (9 / 8 * δ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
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


def cyclicActual : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ η => min 1 (2 * η)) (fun e => nomatch e)

abbrev cyclicArena : Arena where
  signature := calibrationSignature
  Law model := ∀ (reverse : Bool) (η : ℝ) (_ : 0 ≤ η),
    let largest := model.readout () () η
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable), (∑ i, p i) = 1 →
      HasMarginals p r m → HasMarginals p r n →
      (∀ k, xorWeight m k = q k) → (∀ k, xorWeight n k = q k) →
      p 3 + r 3 ≤ η →
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) →
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) ≤ min largest (4 * min (p 3) (r 3))) ∧
    (∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ k, xorWeight m k = q k) ∧ (∀ k, xorWeight n k = q k) ∧
      p 3 + r 3 = largest / 2 ∧
      (∀ k, coefficient m (observedCycle reverse k) = coefficient n (observedCycle reverse k)) ∧
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2)
        (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) = largest)

private theorem cyclicRejectedLaw : ¬ cyclicArena.Law calibrationRejected := by
  intro h
  obtain ⟨_, _, _, m, n, _, _, _, _, _, _, _, hmn⟩ := (h false 0 le_rfl).2
  change totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
    (fun i => n i.1 i.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
      (fun i => n i.1 i.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem cyclicDependence : ObservationalDependence calibrationSignature cyclicActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change min (1 : ℝ) (2 * 0) ≠ min (1 : ℝ) (2 * 1)
  norm_num [min_def]

def cyclicSource : Registration cyclicArena (type_of% @cyclic_exact_readout_sharp) where
  actual := cyclicActual
  bridge := Iff.rfl
  variation := ⟨@cyclic_exact_readout_sharp, calibrationRejected, cyclicRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity cyclicArena.Law
    cyclicActual calibrationRejected cyclicRejectedLaw
  dependence := cyclicDependence

def cyclicRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@cyclic_exact_readout_sharp) (Realization calibrationSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.cyclicUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.cyclicSource
  realizationSource := none
  generated := false
  arena := .source ⟨cyclicArena⟩
  objectArena := .source ⟨cyclicArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cyclicArena ⟨cyclicSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSignature (fun _ _ η => min 1 (2 * η)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def twoExactActual : Realization calibrationSignature :=
  realize calibrationSignature (fun _ _ η => min 1 (4 * η)) (fun e => nomatch e)

abbrev twoExactArena : Arena where
  signature := calibrationSignature
  Law model := ∀ (k l : Fin 6) (η : ℝ) (_ : 0 ≤ η),
    let witnessDistance := model.readout () () η
    ∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ a, xorWeight m a = q a) ∧ (∀ a, xorWeight n a = q a) ∧
      p 3 + r 3 = witnessDistance / 4 ∧ coefficient m (index k) = coefficient n (index k) ∧
      coefficient m (index l) = coefficient n (index l) ∧
      totalVariation (fun ij : Fin 4 × Fin 4 => m ij.1 ij.2) (fun ij : Fin 4 × Fin 4 => n ij.1 ij.2) =
        witnessDistance

private theorem twoExactRejectedLaw : ¬ twoExactArena.Law calibrationRejected := by
  intro h
  obtain ⟨_, _, _, m, n, _, _, _, _, _, _, _, _, hmn⟩ := h 0 1 0 le_rfl
  change totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
    (fun i => n i.1 i.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
      (fun i => n i.1 i.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem twoExactDependence : ObservationalDependence calibrationSignature twoExactActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change min (1 : ℝ) (4 * 0) ≠ min (1 : ℝ) (4 * 1)
  norm_num [min_def]

def twoExactSource : Registration twoExactArena (type_of% @two_exact_readouts_obstruction) where
  actual := twoExactActual
  bridge := Iff.rfl
  variation := ⟨@two_exact_readouts_obstruction, calibrationRejected, twoExactRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity twoExactArena.Law
    twoExactActual calibrationRejected twoExactRejectedLaw
  dependence := twoExactDependence

def twoExactRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_exact_readouts_obstruction) (Realization calibrationSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.twoExactUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration.twoExactSource
  realizationSource := none
  generated := false
  arena := .source ⟨twoExactArena⟩
  objectArena := .source ⟨twoExactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source twoExactArena ⟨twoExactSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize calibrationSignature (fun _ _ η => min 1 (4 * η)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
