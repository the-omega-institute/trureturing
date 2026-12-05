import D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

namespace Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer

open _root_.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer
open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Matrix

set_option autoImplicit false

open _root_.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneSymmetry

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => normalizer × (Bool → ℚ))
    (fun _ => Bool → ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => (planeAction p.1 : PlaneMatrix) *ᵥ p.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ Q : StateOrthogonal,
      Q ∈ normalizer ↔ conjugate Q '' Set.range planeOutput = Set.range planeOutput) ∧
    (∀ (Q : normalizer) (v : Bool → ℚ),
      conjugate Q.val (planeOutput v) = planeOutput (R.readout () () (Q, v))) ∧
    Function.Injective payloadEmbedding ∧
    planeAction.ker = payloadEmbedding.range ∧
    planeAction.comp normalizerSection = MonoidHom.id PlaneOrthogonal

private theorem center_ne_pole : output 0 0 ≠ output 0 1 := by
  intro h
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) h
  norm_num [output, sheet] at entry

private theorem erased_fails : ¬ arena.Law erased := by
  rintro ⟨-, h, -⟩
  have e := h 1 (Pi.single false 1)
  change conjugate (1 : StateOrthogonal) (planeOutput (Pi.single false 1)) = planeOutput 0 at e
  have e' : output 0 1 = output 0 0 := by simpa [conjugate, planeOutput] using e
  exact center_ne_pole e'.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), (1, Pi.single false 1), (1, 0), ?_⟩
  change (planeAction 1 : PlaneMatrix) *ᵥ Pi.single false 1 ≠ (planeAction 1 : PlaneMatrix) *ᵥ 0
  intro h
  have e := congrFun h false
  simp at e

def source : Registration arena (type_of% @output_plane_split) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨output_plane_split, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer.output_plane_split) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer.output_plane_split.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => (planeAction p.1 : PlaneMatrix) *ᵥ p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer
