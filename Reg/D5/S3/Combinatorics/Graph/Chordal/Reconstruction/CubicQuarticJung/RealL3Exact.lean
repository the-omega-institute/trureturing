import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Cubic Jung bounds compare powered costs through the real order readout. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open SimpleGraph.CubicQuarticJung
open SimpleGraph.LpHullGap (CoordinateSpace)
open scoped SimpleGraph.CubicQuarticJung SimpleGraph.QuarticJung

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

private abbrev cubicUpperArena : Arena where
  signature := sig
  Law R := ∀ {k d : ℕ}, 2 ≤ k → ∀ X : Fin k → CoordinateSpace 3 d,
    ∃ z : CoordinateSpace 3 d, ∀ i, R.readout () () (‖X i - z‖ ^ 3)
      (((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) * finiteDiameter (fun x y => ‖x - y‖ ^ 3) X)

private theorem cubicUpper_rejected : ¬ cubicUpperArena.Law rejected := by
  intro h
  obtain ⟨_, hz⟩ := h (k := 2) (d := 1) (by decide) (fun _ => 0)
  exact hz 0

def cubicUpperFamily : Registration cubicUpperArena (type_of% @SimpleGraph.CubicQuarticJung.real_l3_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicQuarticJung.real_l3_upper, rejected, cubicUpper_rejected⟩
  sensitivity := sensitivity cubicUpperArena.Law actual rejected cubicUpper_rejected
  dependence := dependence

def cubicUpper : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicQuarticJung.real_l3_upper) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.real_l3_upper.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact.cubicUpperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cubicUpperArena⟩
  objectArena := .source ⟨cubicUpperArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubicUpperArena ⟨cubicUpperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev cubicAttainmentArena : Arena where
  signature := sig
  Law R := ∀ {k : ℕ}, 2 ≤ k →
    ∃ X : Fin k → CoordinateSpace 3 (k * (k - 1)),
      (∀ i, ‖X i‖ ^ 3 = 2 * ((k : ℝ) - 1)) ∧
      (∀ i j, i ≠ j → ‖X i - X j‖ ^ 3 = 4 * ((k : ℝ) + 2)) ∧
      (∀ t, ∑ i, X i t * |X i t| = 0) ∧
      ∀ z, R.readout () ()
        (((k : ℝ) - 1) / (2 * ((k : ℝ) + 2)) * finiteDiameter (fun x y => ‖x - y‖ ^ 3) X)
        (finiteRadius (fun x y => ‖x - y‖ ^ 3) X z)

private theorem cubicAttainment_rejected : ¬ cubicAttainmentArena.Law rejected := by
  intro h
  obtain ⟨_, _, _, _, hz⟩ := h (k := 2) (by decide)
  exact hz 0

def cubicAttainmentFamily : Registration cubicAttainmentArena (type_of% @SimpleGraph.CubicQuarticJung.real_l3_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicQuarticJung.real_l3_attainment, rejected, cubicAttainment_rejected⟩
  sensitivity := sensitivity cubicAttainmentArena.Law actual rejected cubicAttainment_rejected
  dependence := dependence

def cubicAttainment : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicQuarticJung.real_l3_attainment) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.real_l3_attainment.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact.cubicAttainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨cubicAttainmentArena⟩
  objectArena := .source ⟨cubicAttainmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubicAttainmentArena ⟨cubicAttainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.RealL3Exact
