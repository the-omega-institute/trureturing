import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout

set_option autoImplicit false
noncomputable section

open Finset
open _root_.D5.S3.TotalVariation.Pinsker (totalVariation)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCirculation
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration (coefficient index)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout

abbrev identitySignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : JointTable, Fin 6)
    (fun _ => JointTable) (fun _ => ℝ)

def identityActual : Realization identitySignature :=
  realize identitySignature (fun _ c n =>
    (3 / 4) * |coefficient c.1 (index c.2) - coefficient n (index c.2)|) (fun e => nomatch e)

def identityRejected : Realization identitySignature :=
  realize identitySignature (fun _ _ _ => -1) (fun e => nomatch e)

abbrev identityArena : Arena where
  signature := identitySignature
  Law model := ∀ (p r q : Fin 4 → ℝ) (m n : JointTable) (k : Fin 6)
    (_ : p 3 = 0) (_ : r 3 = 0)
    (_ : ∑ i, p i = ∑ i, q i) (_ : ∑ i, r i = ∑ i, q i)
    (_ : HasMarginals p r m) (_ : HasMarginals p r n)
    (_ : ∀ j, xorWeight m j = q j) (_ : ∀ j, xorWeight n j = q j),
    totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2) (fun i => n i.1 i.2) =
      model.readout () ⟨m, k⟩ n

private theorem identityRejectedLaw : ¬ identityArena.Law identityRejected := by
  intro h
  have hm : HasMarginals 0 0 0 := by simp [HasMarginals]
  have hq : ∀ j, xorWeight 0 j = 0 := by simp [xorWeight]
  have heq := h 0 0 0 0 0 0 rfl rfl rfl rfl hm hm hq hq
  change totalVariation (fun _ : Fin 4 × Fin 4 => (0 : ℝ)) (fun _ => 0) = -1 at heq
  norm_num [totalVariation] at heq

private def triangleMarginal : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]
private def triangleOutput : Fin 4 → ℝ := ![0, 1 / 3, 1 / 3, 1 / 3]

private theorem triangleTotals : (∑ i, triangleMarginal i) = ∑ i, triangleOutput i := by
  norm_num [triangleMarginal, triangleOutput, Fin.sum_univ_four]

private theorem triangleSupported (t : ℝ) (hl : -(1 / 3 : ℝ) ≤ t) (hu : t ≤ 1 / 3) :
    let m := circulationTable triangleMarginal triangleMarginal triangleOutput t
    HasMarginals triangleMarginal triangleMarginal m ∧ ∀ j, xorWeight m j = triangleOutput j := by
  apply (circulation_fiber_iff triangleMarginal triangleMarginal triangleOutput _
    rfl rfl triangleTotals triangleTotals).mpr
  refine ⟨?_, ?_, ?_, t, ?_, ?_, rfl⟩
  · norm_num [triangleMarginal, triangleOutput]
  · norm_num [triangleMarginal, triangleOutput]
  · norm_num [triangleMarginal, triangleOutput]
  · norm_num [triangleMarginal, triangleOutput, lower, max_def, hl]
  · norm_num [triangleMarginal, triangleOutput, upper, min_def, hu]

private theorem identityDependence : ObservationalDependence identitySignature identityActual := by
  intro role
  let m := circulationTable triangleMarginal triangleMarginal triangleOutput (-(1 / 3))
  let n := circulationTable triangleMarginal triangleMarginal triangleOutput (1 / 3)
  refine ⟨⟨m, 0⟩, m, n, ?_⟩
  have hm := triangleSupported (-(1 / 3)) le_rfl (by norm_num)
  have hn := triangleSupported (1 / 3) (by norm_num) le_rfl
  have calculation := three_label_readout_tv triangleMarginal triangleMarginal triangleOutput
    m n 0 rfl rfl triangleTotals triangleTotals hm.1 hn.1 hm.2 hn.2
  have distance : totalVariation (fun i : Fin 4 × Fin 4 => m i.1 i.2)
      (fun i => n i.1 i.2) = 1 := by
    norm_num [m, n, totalVariation, circulationTable, triangleMarginal, triangleOutput,
      Fintype.sum_prod_type, Fin.sum_univ_four]
  intro heq
  change (3 / 4 : ℝ) * |coefficient m (index 0) - coefficient m (index 0)| =
    (3 / 4) * |coefficient m (index 0) - coefficient n (index 0)| at heq
  rw [sub_self, abs_zero, mul_zero, ← calculation, distance] at heq
  exact zero_ne_one heq

def identitySource : Registration identityArena (type_of% @three_label_readout_tv) where
  actual := identityActual
  bridge := Iff.rfl
  variation := ⟨@three_label_readout_tv, identityRejected, identityRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity identityArena.Law
    identityActual identityRejected identityRejectedLaw
  dependence := identityDependence

def identityRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@three_label_readout_tv) (Realization identitySignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout.identityUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout.identitySource
  realizationSource := none
  generated := false
  arena := .source ⟨identityArena⟩
  objectArena := .source ⟨identityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source identityArena ⟨identitySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize identitySignature (fun _ c n =>
    (3 / 4) * |coefficient c.1 (index c.2) - coefficient n (index c.2)|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingTriangleReadout
    definition := none
    coordinates := #[3, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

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
