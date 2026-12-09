import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression

open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Factor) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ G => (compression G * compression G).trace) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law model :=
    IsGreatest {q : ℝ | ∃ G : Factor, NormComposing G ∧ model.readout () () G = q} (89 / 625)

private theorem rejects_zero : ¬ arena.Law rejected := by
  intro h
  obtain ⟨G, _, hq⟩ := h.1
  change (0 : ℝ) = 89 / 625 at hq
  norm_num at hq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨G, _, hq⟩ := sharp_compression_purity.1
  refine ⟨(), 0, G, ?_⟩
  change (compression 0 * compression 0).trace ≠ (compression G * compression G).trace
  change (compression G * compression G).trace = 89 / 625 at hq
  have hzero : compression 0 = 0 := by
    unfold compression
    have hsub : (0 : Factor).submatrix id (Prod.map Sum.inl Sum.inl) =
        (0 : Matrix (Fin 8) (Fin 5 × Fin 5) ℝ) := rfl
    change (25 : ℝ)⁻¹ •
      (((0 : Factor).submatrix id (Prod.map Sum.inl Sum.inl))ᵀ *
        (0 : Factor).submatrix id (Prod.map Sum.inl Sum.inl)) = 0
    rw [hsub]
    simp
  rw [hzero, hq]
  norm_num

def source : Registration arena (type_of% @sharp_compression_purity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_compression_purity, rejected, rejects_zero⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejects_zero
  dependence := dependence

def audit :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_compression_purity) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.sharp_compression_purity.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => (compression G * compression G).trace) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RealCompositionCompression
