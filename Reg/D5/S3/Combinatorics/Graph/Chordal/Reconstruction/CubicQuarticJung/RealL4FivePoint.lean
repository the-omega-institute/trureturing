import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The five-site quartic upper bound and attainment observe concrete ambient costs. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.CubicQuarticJung
open SimpleGraph.LpHullGap (CoordinateSpace)
open scoped BigOperators SimpleGraph.QuarticJung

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

private abbrev upperArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 5 → CoordinateSpace 4 d),
    ∃ z : CoordinateSpace 4 d, ∀ i,
      R.readout () () (‖X i - z‖ ^ 4) ((2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X)

private theorem upper_rejected : ¬ upperArena.Law rejected := by
  intro h
  obtain ⟨_, hz⟩ := h (fun _ : Fin 5 => (0 : CoordinateSpace 4 1))
  exact hz 0

private abbrev lowerArena : Arena where
  signature := sig
  Law R := ∃ X : Fin 5 → CoordinateSpace 4 20,
    (∀ i, ‖X i‖ ^ 4 = 8) ∧
    (∀ i j, i ≠ j → ‖X i - X j‖ ^ 4 = 44) ∧
    (∀ t : Fin 20, (∑ i, (X i t) ^ 3) = 0) ∧
    ∀ z : CoordinateSpace 4 20,
      R.readout () () ((2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X)
        (finiteRadius (fun x y => ‖x - y‖ ^ 4) X z)

private theorem lower_rejected : ¬ lowerArena.Law rejected := by
  rintro ⟨_, _, _, _, h⟩
  exact h 0

def upperFamily : Registration upperArena (type_of% @real_l4_five_point_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_l4_five_point_upper, rejected, upper_rejected⟩
  sensitivity := sensitivity upperArena.Law actual rejected upper_rejected
  dependence := dependence

def upper : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_l4_five_point_upper) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.real_l4_five_point_upper.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint.upperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨upperArena⟩
  objectArena := .source ⟨upperArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source upperArena ⟨upperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint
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

def lowerFamily : Registration lowerArena (type_of% @real_l4_five_point_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_l4_five_point_attainment, rejected, lower_rejected⟩
  sensitivity := sensitivity lowerArena.Law actual rejected lower_rejected
  dependence := dependence

def lower : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_l4_five_point_attainment) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.real_l4_five_point_attainment.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint.lowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨lowerArena⟩
  objectArena := .source ⟨lowerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lowerArena ⟨lowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL4FivePoint
