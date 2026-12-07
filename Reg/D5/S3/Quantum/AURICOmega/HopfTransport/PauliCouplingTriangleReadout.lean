import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout

set_option autoImplicit false
noncomputable section

open Finset
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration (coefficient index)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout

abbrev sharpSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

def sharpActual : Realization sharpSignature :=
  realize sharpSignature (fun _ δ η => min 1 (3 / 4 * δ + 6 * η)) (fun e => nomatch e)

def sharpRejected : Realization sharpSignature :=
  realize sharpSignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev sharpArena : Arena where
  signature := sharpSignature
  Law model := ∀ (δ η : ℝ) (_ : 0 ≤ δ) (_ : 0 ≤ η) (k : Fin 6),
    let largest := model.readout () δ η
    (∀ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 → HasMarginals p r m → HasMarginals p r n →
      (∀ i, xorWeight m i = q i) → (∀ i, xorWeight n i = q i) →
      p 3 + r 3 ≤ η → |coefficient m (index k) - coefficient n (index k)| ≤ δ →
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) ≤ largest) ∧
    (∃ (p r q : Fin 4 → ℝ) (m n : JointTable),
      (∑ i, p i) = 1 ∧ HasMarginals p r m ∧ HasMarginals p r n ∧
      (∀ i, xorWeight m i = q i) ∧ (∀ i, xorWeight n i = q i) ∧
      p 3 + r 3 ≤ η ∧ |coefficient m (index k) - coefficient n (index k)| ≤ δ ∧
      totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) = largest)

private theorem sharpRejectedLaw : ¬ sharpArena.Law sharpRejected := by
  intro h
  obtain ⟨_, _, _, m, n, _, _, _, _, _, _, _, hmn⟩ := (h 0 0 le_rfl le_rfl 0).2
  change totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) = -1 at hmn
  have hnonneg : 0 ≤ totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) := by
    unfold totalVariation
    positivity
  linarith only [hmn, hnonneg]

private theorem sharpDependence : ObservationalDependence sharpSignature sharpActual := by
  intro role
  refine ⟨0, 0, 1 / 6, ?_⟩
  change min (1 : ℝ) (3 / 4 * 0 + 6 * 0) ≠ min (1 : ℝ) (3 / 4 * 0 + 6 * (1 / 6))
  norm_num [min_def]

def sharpSource : Registration sharpArena (type_of% @sharp_single_readout) where
  actual := sharpActual
  bridge := Iff.rfl
  variation := ⟨@sharp_single_readout, sharpRejected, sharpRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity sharpArena.Law sharpActual
    sharpRejected sharpRejectedLaw
  dependence := sharpDependence

def sharpRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_single_readout) (Realization sharpSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout.sharpUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout.sharpSource
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena⟩
  objectArena := .source ⟨sharpArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sharpArena ⟨sharpSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sharpSignature (fun _ δ η => min 1 (3 / 4 * δ + 6 * η)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout
