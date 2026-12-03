import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The four Jung statements use inequalities between concrete ambient costs
or admissible quartic coefficients. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation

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

private abbrev upperArena : Arena where
  signature := sig
  Law R := ∀ {d : ℕ} (X : Fin 4 → CoordinateSpace 4 d),
    ∃ z : CoordinateSpace 4 d, ∀ i : Fin 4,
      R.readout () () (‖X i - z‖ ^ 4) ((3 / 20 : ℝ) * fourPointDiameter realCost X) ∧
      ‖X i - z‖ ≤ (3 / 20 : ℝ) ^ (1 / 4 : ℝ) *
        fourPointDiameter (fun a b : CoordinateSpace 4 d => ‖a - b‖) X

private theorem upper_rejected : ¬ upperArena.Law rejected := by
  intro h
  obtain ⟨_, hz⟩ := h (fun _ : Fin 4 => (0 : CoordinateSpace 4 1))
  exact (hz 0).1

private abbrev exactArena : Arena where
  signature := sig
  Law R := ∀ c : ℝ, FourPointBound (@realCost 12) c ↔ R.readout () () (3 / 20) c

private theorem exact_rejected : ¬ exactArena.Law rejected := by
  intro h
  exact (h (3 / 20)).mp ((real_l4_twelve_four_point_exact _).mpr le_rfl)

private abbrev lowerArena : Arena where
  signature := sig
  Law R := ∃ X : Fin 4 → Matrix (Fin 6) (Fin 6) ℂ,
      fourPointDiameter schattenCost X = 49953 / 64 ∧
      fourPointRadiusAt schattenCost X 0 = 255459 / 2048 ∧
      ∀ Z : Matrix (Fin 6) (Fin 6) ℂ,
        R.readout () () ((85153 / 532832 : ℝ) * fourPointDiameter schattenCost X)
          (fourPointRadiusAt schattenCost X Z)

private theorem lower_rejected : ¬ lowerArena.Law rejected := by
  rintro ⟨_, _, _, h⟩
  exact h 0

private abbrev separationArena : Arena where
  signature := sig
  Law R := IsLeast {c : ℝ | ∀ d : ℕ, FourPointBound (@realCost d) c} (3 / 20) ∧
      (85153 / 532832 : ℝ) > 3 / 20 ∧
      R.readout () () (85153 / 532832) (sInf {c : ℝ | FourPointBound schattenCost c})

private theorem separation_rejected : ¬ separationArena.Law rejected := by
  intro h
  exact h.2.2

def upperFamily : Registration upperArena (type_of% @real_l4_four_point_upper) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_l4_four_point_upper, rejected, upper_rejected⟩
  sensitivity := sensitivity upperArena.Law actual rejected upper_rejected
  dependence := dependence

def upper : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_l4_four_point_upper) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.real_l4_four_point_upper.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation.upperFamily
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def exactFamily : Registration exactArena (type_of% @real_l4_twelve_four_point_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@real_l4_twelve_four_point_exact, rejected, exact_rejected⟩
  sensitivity := sensitivity exactArena.Law actual rejected exact_rejected
  dependence := dependence

def exact : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@real_l4_twelve_four_point_exact) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.real_l4_twelve_four_point_exact.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation.exactFamily
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactArena ⟨exactFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def lowerFamily : Registration lowerArena (type_of% @schatten4_six_four_point_lower) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schatten4_six_four_point_lower, rejected, lower_rejected⟩
  sensitivity := sensitivity lowerArena.Law actual rejected lower_rejected
  dependence := dependence

def lower : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten4_six_four_point_lower) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.schatten4_six_four_point_lower.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation.lowerFamily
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def separationFamily : Registration separationArena (type_of% @schatten4_six_strict_real_l4_separation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schatten4_six_strict_real_l4_separation, rejected, separation_rejected⟩
  sensitivity := sensitivity separationArena.Law actual rejected separation_rejected
  dependence := dependence

def separation : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten4_six_strict_real_l4_separation) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.schatten4_six_strict_real_l4_separation.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation.separationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨separationArena⟩
  objectArena := .source ⟨separationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source separationArena ⟨separationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.J4L4ExactAndQuantumSeparation
