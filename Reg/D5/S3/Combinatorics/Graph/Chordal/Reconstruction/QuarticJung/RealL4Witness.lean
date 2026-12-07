import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Witness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Witness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung
open SimpleGraph.LpHullGap (CoordinateSpace)
open scoped SimpleGraph.QuarticJung

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private abbrev witnessArena : Arena where
  signature := sig
  Law R := ∃ X : Fin 4 → CoordinateSpace 4 12,
    (∀ i j, i ≠ j → ‖X i - X j‖ ^ 4 = 40) ∧
    (∀ i, ‖X i‖ ^ 4 = 6) ∧
    ∀ z : CoordinateSpace 4 12, ∃ i, R.readout () () 6 (‖X i - z‖ ^ 4)

private theorem witness_rejected : ¬ witnessArena.Law rejected := by
  rintro ⟨_, _, _, h⟩
  obtain ⟨_, hf⟩ := h 0
  exact hf

def witnessFamily : Registration witnessArena (type_of% @exists_real_l4_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_real_l4_witness, rejected, witness_rejected⟩
  sensitivity := sensitivity witnessArena.Law actual rejected witness_rejected
  dependence := dependence

def witness : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_real_l4_witness) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.exists_real_l4_witness.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Witness.witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Witness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Witness
