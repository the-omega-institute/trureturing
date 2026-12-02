import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The active quartic center satisfies an ambient upper bound on all sites. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung
open scoped BigOperators

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev centerArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 4 → Fin d → ℝ),
    ∃ (z : Fin d → ℝ) (F : ℝ) (μ : Fin 4 → ℝ),
      (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
      (∀ i, R.readout () () (quarticDistance (X i) z) F) ∧
      (∀ i, 0 < μ i → quarticDistance (X i) z = F) ∧
      (∀ t, ∑ i, μ i * (X i t - z t) ^ 3 = 0)

private theorem centerRejected : ¬ centerArena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, _, hfits, _, _⟩ := h (d := 0) (fun _ _ => 0)
  exact hfits 0

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

def centerFamily : Registration centerArena (type_of% @exists_quartic_center_weights) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_quartic_center_weights, rejected, centerRejected⟩
  sensitivity := sensitivity centerArena.Law actual rejected centerRejected
  dependence := dependence

def center : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_quartic_center_weights) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.exists_quartic_center_weights.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center.centerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨centerArena⟩
  objectArena := .source ⟨centerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source centerArena ⟨centerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Center
