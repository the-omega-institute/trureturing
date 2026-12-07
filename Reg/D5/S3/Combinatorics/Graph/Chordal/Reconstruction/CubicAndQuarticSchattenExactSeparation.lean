import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The seven Jung bounds compare powered costs through the real order readout. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open SimpleGraph.CubicAndQuarticSchattenExactSeparation SimpleGraph.CubicQuarticJung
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

def cubicUpperFamily : Registration cubicUpperArena (type_of% @SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_upper, rejected, cubicUpper_rejected⟩
  sensitivity := sensitivity cubicUpperArena.Law actual rejected cubicUpper_rejected
  dependence := dependence

def cubicUpper : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_upper) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_upper.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation.cubicUpperFamily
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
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

def cubicAttainmentFamily : Registration cubicAttainmentArena (type_of% @SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_attainment, rejected, cubicAttainment_rejected⟩
  sensitivity := sensitivity cubicAttainmentArena.Law actual rejected cubicAttainment_rejected
  dependence := dependence

def cubicAttainment : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_attainment) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l3_attainment.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation.cubicAttainmentFamily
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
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

private abbrev quarticUpperArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 5 → CoordinateSpace 4 d),
    ∃ z : CoordinateSpace 4 d, ∀ i, R.readout () () (‖X i - z‖ ^ 4)
      ((2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X)

private theorem quarticUpper_rejected : ¬ quarticUpperArena.Law rejected := by
  intro h
  obtain ⟨_, hz⟩ := h (d := 1) (fun _ => 0)
  exact hz 0

def quarticUpperFamily : Registration quarticUpperArena (type_of% @SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_upper, rejected, quarticUpper_rejected⟩
  sensitivity := sensitivity quarticUpperArena.Law actual rejected quarticUpper_rejected
  dependence := dependence

def quarticUpper : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_upper) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_upper.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation.quarticUpperFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quarticUpperArena⟩
  objectArena := .source ⟨quarticUpperArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticUpperArena ⟨quarticUpperFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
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

private abbrev quarticAttainmentArena : Arena where
  signature := sig
  Law R := ∃ X : Fin 5 → CoordinateSpace 4 20,
    (∀ i, ‖X i‖ ^ 4 = 8) ∧
    (∀ i j, i ≠ j → ‖X i - X j‖ ^ 4 = 44) ∧
    (∀ t, ∑ i, (X i t) ^ 3 = 0) ∧
    ∀ z, R.readout () () ((2 / 11 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 4) X)
      (finiteRadius (fun x y => ‖x - y‖ ^ 4) X z)

private theorem quarticAttainment_rejected : ¬ quarticAttainmentArena.Law rejected := by
  rintro ⟨_, _, _, _, hz⟩
  exact hz 0

def quarticAttainmentFamily : Registration quarticAttainmentArena (type_of% @SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_attainment) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_attainment, rejected, quarticAttainment_rejected⟩
  sensitivity := sensitivity quarticAttainmentArena.Law actual rejected quarticAttainment_rejected
  dependence := dependence

def quarticAttainment : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_attainment) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l4_five_point_attainment.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation.quarticAttainmentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quarticAttainmentArena⟩
  objectArena := .source ⟨quarticAttainmentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticAttainmentArena ⟨quarticAttainmentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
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

private abbrev sexticUpperArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 4 → CoordinateSpace 6 d),
    ∃ z : CoordinateSpace 6 d, ∀ i, R.readout () () (‖X i - z‖ ^ 6)
      ((3 / 64 : ℝ) * finiteDiameter (fun x y => ‖x - y‖ ^ 6) X)

private theorem sexticUpper_rejected : ¬ sexticUpperArena.Law rejected := by
  intro h
  obtain ⟨_, hz⟩ := h (d := 1) (fun _ => 0)
  exact hz 0

def sexticUpperFamily : Registration sexticUpperArena (type_of% @SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l6_four_point_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l6_four_point_upper, rejected, sexticUpper_rejected⟩
  sensitivity := sensitivity sexticUpperArena.Law actual rejected sexticUpper_rejected
  dependence := dependence

def sexticUpper : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l6_four_point_upper) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicAndQuarticSchattenExactSeparation.real_l6_four_point_upper.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation.sexticUpperFamily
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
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

private abbrev schattenQuarticArena : Arena where
  signature := sig
  Law R := (∀ Z : Matrix4, R.readout () ()
    ((9 / 56 : ℝ) * finiteDiameter (fun a b => schatten4Pow (a - b)) schattenFourByFourSite)
    (finiteRadius (fun a b => schatten4Pow (a - b)) schattenFourByFourSite Z)) ∧
    (3 / 20 : ℝ) < 85153 / 532832 ∧ (85153 / 532832 : ℝ) < 9 / 56

private theorem schattenQuartic_rejected : ¬ schattenQuarticArena.Law rejected := by
  intro h
  exact h.1 0

def schattenQuarticFamily : Registration schattenQuarticArena (type_of% @SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten4_four_by_four_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten4_four_by_four_lower, rejected, schattenQuartic_rejected⟩
  sensitivity := sensitivity schattenQuarticArena.Law actual rejected schattenQuartic_rejected
  dependence := dependence

def schattenQuartic : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten4_four_by_four_lower) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten4_four_by_four_lower.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation.schattenQuarticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨schattenQuarticArena⟩
  objectArena := .source ⟨schattenQuarticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source schattenQuarticArena ⟨schattenQuarticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev schattenSexticArena : Arena where
  signature := sig
  Law R := (∀ Z : Matrix4, R.readout () ()
    ((27 / 416 : ℝ) * finiteDiameter (fun a b => schatten6Pow (a - b)) schattenFourByFourSite)
    (finiteRadius (fun a b => schatten6Pow (a - b)) schattenFourByFourSite Z)) ∧
    (3 / 64 : ℝ) < 27 / 416

private theorem schattenSextic_rejected : ¬ schattenSexticArena.Law rejected := by
  intro h
  exact h.1 0

def schattenSexticFamily : Registration schattenSexticArena (type_of% @SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten6_four_by_four_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten6_four_by_four_lower, rejected, schattenSextic_rejected⟩
  sensitivity := sensitivity schattenSexticArena.Law actual rejected schattenSextic_rejected
  dependence := dependence

def schattenSextic : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten6_four_by_four_lower) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicAndQuarticSchattenExactSeparation.schatten6_four_by_four_lower.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation.schattenSexticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨schattenSexticArena⟩
  objectArena := .source ⟨schattenSexticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source schattenSexticArena ⟨schattenSexticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicAndQuarticSchattenExactSeparation
