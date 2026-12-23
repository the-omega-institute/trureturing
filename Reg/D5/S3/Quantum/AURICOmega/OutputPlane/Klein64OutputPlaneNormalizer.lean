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

/-- The readout is the coordinate parametrization `v ↦ planeOutput v` of the output plane. -/
private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Bool → ℚ) (fun _ => State)

private def actual : Realization signature :=
  realize signature (fun _ _ v => planeOutput v) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    (∀ Q : StateOrthogonal,
      Q ∈ normalizer ↔ conjugate Q '' Set.range planeOutput = Set.range planeOutput) ∧
    (∀ (Q : normalizer) (v : Bool → ℚ),
      conjugate Q.val (R.readout () () v) = planeOutput ((planeAction Q : PlaneMatrix) *ᵥ v)) ∧
    Function.Injective payloadEmbedding ∧
    planeAction.ker = payloadEmbedding.range ∧
    planeAction.comp normalizerSection = MonoidHom.id PlaneOrthogonal

private theorem center_ne_pole : output 0 0 ≠ output 0 1 := by
  intro h
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) h
  norm_num [output, sheet] at entry

private theorem erased_fails : ¬ arena.Law erased := by
  rintro ⟨-, h, -⟩
  have e := h 1 0
  change conjugate (1 : StateOrthogonal) 0 =
    planeOutput ((planeAction 1 : PlaneMatrix) *ᵥ 0) at e
  rw [Matrix.mulVec_zero] at e
  have entry := congrArg (fun M : State => M (false, 0) (false, 0)) e
  norm_num [conjugate, planeOutput, output, sheet] at entry

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, Pi.single false 1, ?_⟩
  change planeOutput 0 ≠ planeOutput (Pi.single false 1)
  simpa [planeOutput] using center_ne_pole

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
  readout := some (realize signature (fun _ _ v => planeOutput v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "fn", "arg", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.OutputPlane.Klein64OutputPlaneNormalizer
