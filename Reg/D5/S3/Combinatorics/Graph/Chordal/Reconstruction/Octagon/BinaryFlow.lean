import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.ExactOctagonReconstructionConstant
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The threshold domain of the binary-flow obstruction is detected by its strict upper endpoint. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.BinaryFlow

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open OctagonReconstruction
open SimpleGraph.ChordalResidualExtension (Skew holonomy)
open Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

private abbrev sig := signature Unit (fun _ => ℝ) (fun _ => Bool)

private def actual : Realization sig := by
  classical
  exact realize sig (fun _ _ r => decide (r < lambda)) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => true) (fun e => nomatch e)

private abbrev law (F : Realization sig) : Prop :=
  ∀ {R : ℝ}, 0 ≤ R → F.readout () () R = true →
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (g : V → V → OctagonPlane),
      G.IsChordal ∧ Skew g ∧
      (∀ x y z, G.Adj x y → G.Adj y z → G.Adj x z → ‖holonomy g x y z‖ ≤ 1) ∧
      ∀ u : V → OctagonPlane, ∃ x y, G.Adj x y ∧ R < ‖SimpleGraph.ChordalResidualExtension.residual g u x y‖

private abbrev arena : Arena := ⟨sig, law⟩

private theorem positiveLambda : 0 < lambda := by
  unfold lambda
  positivity

private theorem rejected_law : ¬ law rejected := by
  intro h
  obtain ⟨V, finite, G, g, hG, hg, ht, hbad⟩ := h (R := lambda) positiveLambda.le rfl
  let _ : Fintype V := finite
  obtain ⟨u, hu⟩ := octagon_chordal_reconstruction_le_lambda hG g hg ht
  obtain ⟨x, y, hxy, hlt⟩ := hbad u
  have he : SimpleGraph.ChordalResidualExtension.residual g u x y = g x y + u x - u y := by
    unfold SimpleGraph.ChordalResidualExtension.residual
    abel
  rw [he] at hlt
  exact (not_lt_of_ge (hu x y hxy)) hlt

private theorem scope_dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, lambda, ?_⟩
  simp [actual, realize, positiveLambda]

def thresholdFamily : Registration arena (type_of% (@BinaryTree.exists_chordal_above)) where
  actual := actual
  bridge := by
    simp only [law, actual, realize, decide_eq_true_eq]
  variation := ⟨by
    simpa only [arena, law, actual, realize, decide_eq_true_eq] using
      (@BinaryTree.exists_chordal_above), rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := scope_dependence

def thresholdRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@BinaryTree.exists_chordal_above) (Realization sig) Type Unit where
  unitName := `OctagonReconstruction.BinaryTree.exists_chordal_above.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.BinaryFlow.thresholdFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨thresholdFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.BinaryFlow
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.Octagon.BinaryFlow
