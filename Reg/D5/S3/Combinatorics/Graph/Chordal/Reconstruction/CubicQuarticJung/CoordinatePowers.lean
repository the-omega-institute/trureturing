import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Finite maximum comparisons and the powered coordinate norm formula. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.CubicQuarticJung
open SimpleGraph.LpHullGap (CoordinateSpace)
open scoped SimpleGraph.CubicQuarticJung

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def leActual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def eqActual : Realization sig :=
  realize sig (fun _ _ a b => a = b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem leDependence : ObservationalDependence sig leActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private theorem eqDependence : ObservationalDependence sig eqActual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) = 0) = ((1 : ℝ) = 0) := congrFun h 0
  exact one_ne_zero (Eq.mp he rfl)

private abbrev pairArena : Arena where
  signature := sig
  Law R := ∀ {E : Type} {k : ℕ} (cost : E → E → ℝ) (X : Fin k → E) (i j : Fin k),
    R.readout () () (cost (X i) (X j)) (finiteDiameter cost X)

private theorem pair_rejected : ¬ pairArena.Law rejected := by
  intro h
  exact h (fun _ _ : Unit => 0) (fun _ : Fin 1 => ()) 0 0

def pairFamily : Registration pairArena (type_of% @pair_le_finiteDiameter) where
  actual := leActual
  bridge := Iff.rfl
  variation := ⟨@pair_le_finiteDiameter, rejected, pair_rejected⟩
  sensitivity := sensitivity pairArena.Law leActual rejected pair_rejected
  dependence := leDependence

def pair : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pair_le_finiteDiameter) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.pair_le_finiteDiameter.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers.pairFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairArena⟩
  objectArena := .source ⟨pairArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairArena ⟨pairFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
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

private abbrev siteArena : Arena where
  signature := sig
  Law R := ∀ {E : Type} {k : ℕ} (cost : E → E → ℝ) (X : Fin k → E) (z : E) (i : Fin k),
    R.readout () () (cost (X i) z) (finiteRadius cost X z)

private theorem site_rejected : ¬ siteArena.Law rejected := by
  intro h
  exact h (fun _ _ : Unit => 0) (fun _ : Fin 1 => ()) () 0

def siteFamily : Registration siteArena (type_of% @site_le_finiteRadius) where
  actual := leActual
  bridge := Iff.rfl
  variation := ⟨@site_le_finiteRadius, rejected, site_rejected⟩
  sensitivity := sensitivity siteArena.Law leActual rejected site_rejected
  dependence := leDependence

def site : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@site_le_finiteRadius) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.site_le_finiteRadius.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers.siteFamily
  realizationSource := none
  generated := false
  arena := .source ⟨siteArena⟩
  objectArena := .source ⟨siteArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source siteArena ⟨siteFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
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

private abbrev equidistantArena : Arena where
  signature := sig
  Law R := ∀ {E : Type} {k : ℕ} {cost : E → E → ℝ} {X : Fin k → E} {D : ℝ},
    2 ≤ k → 0 ≤ D → (∀ x, cost x x = 0) →
    (∀ i j, i ≠ j → cost (X i) (X j) = D) →
    R.readout () () (finiteDiameter cost X) D

private theorem equidistant_rejected : ¬ equidistantArena.Law rejected := by
  intro h
  exact h (k := 2) (cost := fun _ _ : Unit => 0) (X := fun _ => ()) (D := 0)
    (by decide) le_rfl (fun _ => rfl) (fun _ _ _ => rfl)

def equidistantFamily : Registration equidistantArena (type_of% @finiteDiameter_eq_of_equidistant) where
  actual := eqActual
  bridge := Iff.rfl
  variation := ⟨@finiteDiameter_eq_of_equidistant, rejected, equidistant_rejected⟩
  sensitivity := sensitivity equidistantArena.Law eqActual rejected equidistant_rejected
  dependence := eqDependence

def equidistant : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finiteDiameter_eq_of_equidistant) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.finiteDiameter_eq_of_equidistant.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers.equidistantFamily
  realizationSource := none
  generated := false
  arena := .source ⟨equidistantArena⟩
  objectArena := .source ⟨equidistantArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source equidistantArena ⟨equidistantFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a = b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev normPowerArena : Arena where
  signature := sig
  Law R := ∀ {p d : ℕ} (_ : 0 < p) (x y : CoordinateSpace p d),
    R.readout () () (∑ t : Fin d, |x t - y t| ^ p) (‖x - y‖ ^ p)

private theorem normPower_rejected : ¬ normPowerArena.Law rejected := by
  intro h
  exact h (p := 3) (d := 1) (by decide) 0 0

def normPowerFamily : Registration normPowerArena (type_of% @coordinateDistPow_eq_norm_pow) where
  actual := eqActual
  bridge := Iff.rfl
  variation := ⟨@coordinateDistPow_eq_norm_pow, rejected, normPower_rejected⟩
  sensitivity := sensitivity normPowerArena.Law eqActual rejected normPower_rejected
  dependence := eqDependence

def normPower : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coordinateDistPow_eq_norm_pow) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.CubicQuarticJung.coordinateDistPow_eq_norm_pow.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers.normPowerFamily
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
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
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

end

end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.CubicQuarticJung.CoordinatePowers
