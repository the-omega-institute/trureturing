import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.ExactOctagonReconstructionConstant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The tolerance determines the threshold of the strict finite obstruction. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.ExactOctagonReconstructionConstant

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit OctagonReconstruction
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization sig :=
  realize sig (fun _ _ ε => lambda - ε) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => lambda) (fun e => nomatch e)

private abbrev law (R : Realization sig) : Prop :=
  ∀ ε : ℝ, 0 < ε → OctagonObstruction (R.readout () () ε)

private abbrev arena : Arena := ⟨sig, law⟩

private theorem rejected_law : ¬ law rejected := by
  intro h
  obtain ⟨V, fin, G, g, hG, hg, ht, hw⟩ := h 1 zero_lt_one
  let _ := fin
  obtain ⟨u, hu⟩ := octagon_chordal_reconstruction_le_lambda hG g hg ht
  obtain ⟨a, b, hab, he⟩ := hw u
  have hl := hu a b hab
  rw [SimpleGraph.ChordalResidualExtension.residual, sub_sub_eq_add_sub] at he
  exact (not_lt_of_ge hl) he

private theorem dependence : ObservationalDependence sig actual := by
  intro i
  cases i
  refine ⟨(), 0, 1, ?_⟩
  change lambda - 0 ≠ lambda - 1
  intro h
  linarith

def thresholdFamily :
    Registration arena (type_of% (@octagon_chordal_reconstruction_gt_sub_eps)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@octagon_chordal_reconstruction_gt_sub_eps, rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := dependence

def thresholdRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@octagon_chordal_reconstruction_gt_sub_eps) (Realization sig) Type Unit where
  unitName := `OctagonReconstruction.octagon_chordal_reconstruction_gt_sub_eps.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.ExactOctagonReconstructionConstant.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ ε => lambda - ε) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.ExactOctagonReconstructionConstant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.ExactOctagonReconstructionConstant
