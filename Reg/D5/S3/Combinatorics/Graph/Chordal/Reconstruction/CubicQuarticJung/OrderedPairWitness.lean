import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ordered-pair witnesses compare exact moments and lower bounds through real readouts. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.CubicQuarticJung
open SimpleGraph.LpHullGap (CoordinateSpace)
open scoped BigOperators

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def exactReadout : Realization sig :=
  realize sig (fun _ _ a b => a = b) (fun e => nomatch e)

private def orderedReadout : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem exactDependence : ObservationalDependence sig exactReadout := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) = 0) = ((1 : ℝ) = 0) := congrFun h 0
  exact one_ne_zero (Eq.mp he rfl)

private theorem orderedDependence : ObservationalDependence sig orderedReadout := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private abbrev normPowerArena : Arena where
  signature := sig
  Law R := ∀ {p k : ℕ} [Fact (1 ≤ ENNReal.ofReal (p : ℝ))], 0 < p → ∀ i : Fin k,
    R.readout () () (‖orderedPairWitness p k i‖ ^ p) (2 * ((k : ℝ) - 1))

private theorem normPower_rejected : ¬ normPowerArena.Law rejected := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩
  exact h (p := 3) (k := 2) (by decide) 0

def normPowerFamily : Registration normPowerArena (type_of% @orderedPairWitness_norm_pow) where
  actual := exactReadout
  bridge := Iff.rfl
  variation := ⟨@orderedPairWitness_norm_pow, rejected, normPower_rejected⟩
  sensitivity := sensitivity normPowerArena.Law exactReadout rejected normPower_rejected
  dependence := exactDependence

def normPower : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderedPairWitness_norm_pow) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.orderedPairWitness_norm_pow.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness.normPowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨normPowerArena⟩
  objectArena := .source ⟨normPowerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source normPowerArena ⟨normPowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev pairPowerArena : Arena where
  signature := sig
  Law R := ∀ {p k : ℕ} [Fact (1 ≤ ENNReal.ofReal (p : ℝ))], 0 < p →
    ∀ {i j : Fin k}, i ≠ j →
      R.readout () () (‖orderedPairWitness p k i - orderedPairWitness p k j‖ ^ p)
        (2 * (2 : ℝ) ^ p + 4 * ((k : ℝ) - 2))

private theorem pairPower_rejected : ¬ pairPowerArena.Law rejected := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩
  exact h (p := 3) (k := 2) (by decide) (i := 0) (j := 1) (by decide)

def pairPowerFamily : Registration pairPowerArena (type_of% @orderedPairWitness_pair_pow) where
  actual := exactReadout
  bridge := Iff.rfl
  variation := ⟨@orderedPairWitness_pair_pow, rejected, pairPower_rejected⟩
  sensitivity := sensitivity pairPowerArena.Law exactReadout rejected pairPower_rejected
  dependence := exactDependence

def pairPower : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderedPairWitness_pair_pow) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.orderedPairWitness_pair_pow.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness.pairPowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairPowerArena⟩
  objectArena := .source ⟨pairPowerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairPowerArena ⟨pairPowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev coordinateSumArena : Arena where
  signature := sig
  Law R := ∀ (p k : ℕ) (t : Fin (k * (k - 1))) (f : ℝ → ℝ), f 0 = 0 →
    R.readout () () (∑ i, f (orderedPairWitness p k i t)) (f 1 + f (-1))

private theorem coordinateSum_rejected : ¬ coordinateSumArena.Law rejected := by
  intro h
  exact h 3 2 0 (fun _ => 0) rfl

def coordinateSumFamily : Registration coordinateSumArena (type_of% @orderedPairWitness_sum_apply) where
  actual := exactReadout
  bridge := Iff.rfl
  variation := ⟨@orderedPairWitness_sum_apply, rejected, coordinateSum_rejected⟩
  sensitivity := sensitivity coordinateSumArena.Law exactReadout rejected coordinateSum_rejected
  dependence := exactDependence

def coordinateSum : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderedPairWitness_sum_apply) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.orderedPairWitness_sum_apply.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness.coordinateSumFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coordinateSumArena⟩
  objectArena := .source ⟨coordinateSumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coordinateSumArena ⟨coordinateSumFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev totalLowerArena : Arena where
  signature := sig
  Law R := ∀ {p k : ℕ} [Fact (1 ≤ ENNReal.ofReal (p : ℝ))],
    0 < p → 2 ≤ k → ∀ z : CoordinateSpace p (k * (k - 1)),
      R.readout () () (2 * (k : ℝ) * ((k : ℝ) - 1))
        (∑ i, ‖orderedPairWitness p k i - z‖ ^ p)

private theorem totalLower_rejected : ¬ totalLowerArena.Law rejected := by
  intro h
  let : Fact (1 ≤ ENNReal.ofReal ((3 : ℕ) : ℝ)) := ⟨by norm_num⟩
  exact h (p := 3) (k := 2) (by decide) (by decide) 0

def totalLowerFamily : Registration totalLowerArena (type_of% @orderedPairWitness_total_lower) where
  actual := orderedReadout
  bridge := Iff.rfl
  variation := ⟨@orderedPairWitness_total_lower, rejected, totalLower_rejected⟩
  sensitivity := sensitivity totalLowerArena.Law orderedReadout rejected totalLower_rejected
  dependence := orderedDependence

def totalLower : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@orderedPairWitness_total_lower) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.orderedPairWitness_total_lower.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness.totalLowerFamily
  realizationSource := none
  generated := false
  arena := .source ⟨totalLowerArena⟩
  objectArena := .source ⟨totalLowerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source totalLowerArena ⟨totalLowerFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.OrderedPairWitness
