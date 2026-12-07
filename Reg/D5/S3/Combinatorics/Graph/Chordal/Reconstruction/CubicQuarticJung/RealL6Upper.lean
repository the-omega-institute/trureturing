import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL6Upper
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The real sextic bound compares powered costs through the real order readout. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL6Upper

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open SimpleGraph.CubicQuarticJung
open SimpleGraph.LpHullGap (CoordinateSpace)
open scoped SimpleGraph.CubicQuarticJung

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

private abbrev sexticUpperArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 4 → CoordinateSpace 6 d),
    ∃ z : CoordinateSpace 6 d, ∀ i, R.readout () () (‖X i - z‖ ^ 6)
      ((3 / 64 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 6) X)

private theorem sexticUpper_rejected : ¬ sexticUpperArena.Law rejected := by
  intro h
  obtain ⟨_, hz⟩ := h (d := 1) (fun _ => 0)
  exact hz 0

def sexticUpperFamily : Registration sexticUpperArena (type_of% @SimpleGraph.CubicQuarticJung.real_l6_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicQuarticJung.real_l6_upper, rejected, sexticUpper_rejected⟩
  sensitivity := sensitivity sexticUpperArena.Law actual rejected sexticUpper_rejected
  dependence := dependence

def sexticUpper : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicQuarticJung.real_l6_upper) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.real_l6_upper.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL6Upper.sexticUpperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨sexticUpperArena⟩
  objectArena := .source ⟨sexticUpperArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source sexticUpperArena ⟨sexticUpperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL6Upper
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL6Upper
