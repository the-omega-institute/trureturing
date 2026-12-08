import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography (sameProductStatistics thirdZ)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography (sharp_third_Z_tomography_diameter)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (Frame nextFrame)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => Frame) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ c A => (nextFrame c A * thirdZ).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ c : ℝ,
    let readout := r.readout () c
    let fiber := fun A : Frame =>
      A.PosSemidef ∧ A.trace = 1 ∧ sameProductStatistics A ((1 / 8 : ℝ) • (1 : Frame))
    (∀ A, fiber A → |readout A| ≤ c^2 / (2 + c^2)) ∧
      (∃ A B, fiber A ∧ fiber B ∧ readout A - readout B = 2 * c^2 / (2 + c^2))

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, B, _, _, gap⟩ := (h 1).2
  change (0 : ℝ) - 0 = 2 * 1^2 / (2 + 1^2) at gap
  norm_num at gap

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨A, B, _, _, gap⟩ := (sharp_third_Z_tomography_diameter 1).2
  refine ⟨1, A, B, ?_⟩
  change (nextFrame 1 A * thirdZ).trace ≠ (nextFrame 1 B * thirdZ).trace
  intro equal
  change (nextFrame 1 A * thirdZ).trace - (nextFrame 1 B * thirdZ).trace =
    2 * (1 : ℝ)^2 / (2 + 1^2) at gap
  rw [equal, sub_self] at gap
  norm_num at gap

def source : Registration arena (type_of% @sharp_third_Z_tomography_diameter) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_third_Z_tomography_diameter, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_third_Z_tomography_diameter) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography.sharp_third_Z_tomography_diameter.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ c A => (nextFrame c A * thirdZ).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography.ZeroEndpoint

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography (sameProductStatistics zero_of_same_product_statistics)
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
  (Frame Slot retain normalization nextFrame)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  SingleDependentReadout.signature Unit (fun _ => Frame) (fun _ => Frame)

private def actual : Realization signature :=
  realize signature (fun _ _ A => nextFrame 0 A) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {A B : Frame} (_ : sameProductStatistics A B),
    r.readout () () A = nextFrame 0 B

private def projector (i : Slot) : Frame := diagonal (Pi.single i 1)

private theorem projector_idempotent (i : Slot) : projector i * projector i = projector i := by
  rw [projector, diagonal_mul_diagonal]
  congr
  funext j
  by_cases h : j = i <;> simp [h]

private theorem projector_fixed (i : Slot) : nextFrame 0 (projector i) = projector i := by
  have hretained : retain 0 (projector i) = projector i := by
    simp [retain, projector]
  have htrace : (projector i).trace = 1 := by
    simp [projector, Matrix.trace, Matrix.diag, Pi.single_apply]
  simp [nextFrame, normalization, hretained, projector_idempotent, htrace]

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  let i : Slot := (0, 0)
  let P := projector i
  have hself : sameProductStatistics P P := by
    intro _ _ _ _ _ _
    rfl
  have hbad := h hself
  change (0 : Frame) = nextFrame 0 (projector i) at hbad
  rw [projector_fixed] at hbad
  have hentry := congrFun (congrFun hbad i) i
  norm_num [projector] at hentry

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let i : Slot := (0, 0)
  let j : Slot := (1, 0)
  refine ⟨(), projector i, projector j, ?_⟩
  change nextFrame 0 (projector i) ≠ nextFrame 0 (projector j)
  rw [projector_fixed, projector_fixed]
  intro equal
  have hentry := congrFun (congrFun equal i) i
  norm_num [projector, i, j, Pi.single_apply] at hentry

def source : Registration arena (type_of% @zero_of_same_product_statistics) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_of_same_product_statistics, rejected, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@zero_of_same_product_statistics) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography.zero_of_same_product_statistics.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography.ZeroEndpoint.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => nextFrame 0 A) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms source
#print axioms audit

end
end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitTomography.ZeroEndpoint
