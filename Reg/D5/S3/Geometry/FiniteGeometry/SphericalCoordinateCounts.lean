import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts

noncomputable section

namespace Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts

open _root_.SphericalCoordinateFaces (V wall chamber signed)
open _root_.SphericalCoordinateCounts (pole pole_count
  chamber_wall_counts coordinate_circle_intersection)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := Unit
  State _ := Fin 3 × Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := V (Fin 3)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ s => pole s) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := Nat.card (Set.range (r.readout () ())) = 6

private theorem erased_fails : ¬ arena.Law erased := by
  change Nat.card (Set.range (fun _ : Fin 3 × Bool => (0 : V (Fin 3)))) ≠ 6
  rw [Set.range_const]
  simp

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), (0, true), (0, false), ?_⟩
  intro h
  have same := congrArg (fun v : V (Fin 3) => v (0 : Fin 3)) h
  norm_num [actual, realize, pole, signed] at same

def family : Registration arena (type_of% @pole_count) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pole_count, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@pole_count) (Realization signature) Unit Unit where
  unitName := `SphericalCoordinateCounts.pole_count.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => pole s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev E := V (Fin 3)

namespace ChamberCounts

abbrev chamberSignature : Signature where
  Params := Unit
  State _ := Fin 3 → Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Set E
  Anchor := Empty
  finiteAnchor := inferInstance

def observed : Realization chamberSignature :=
  realize chamberSignature (fun _ _ signs => chamber signs) (fun e => nomatch e)

def erased : Realization chamberSignature :=
  realize chamberSignature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := chamberSignature
  Law q := Nat.card (Set.range (q.readout () ())) = 8 ∧
    Nat.card (Set.range (fun p : Σ i : Fin 3, ({j // j ≠ i} → Bool) => wall p.1 p.2)) = 12

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have first := h.1
  change Nat.card (Set.range (fun _ : Fin 3 → Bool => (∅ : Set E))) = 8 at first
  rw [Set.range_const] at first
  simp at first

private theorem depends : ObservationalDependence chamberSignature observed := by
  intro role
  cases role
  refine ⟨(), (fun _ => true), (fun _ => false), ?_⟩
  change chamber (fun _ : Fin 3 => true) ≠ chamber (fun _ : Fin 3 => false)
  intro h
  let x : E := EuclideanSpace.single 0 1
  have hx : x ∈ chamber (fun _ => true) := by
    refine ⟨by simp [x], ?_⟩
    intro j
    by_cases h0 : j = 0 <;> simp [x, signed, h0]
  rw [h] at hx
  have impossible := hx.2 (0 : Fin 3)
  norm_num [x, signed] at impossible

def family : Registration arena (type_of% @chamber_wall_counts) where
  actual := observed
  bridge := Iff.rfl
  variation := ⟨chamber_wall_counts, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@chamber_wall_counts) (Realization chamberSignature) Unit Unit where
  unitName := `SphericalCoordinateCounts.chamber_wall_counts.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts.ChamberCounts.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chamberSignature (fun _ _ signs => chamber signs) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ChamberCounts

namespace Intersections

abbrev arena : Arena where
  signature := signature
  Law q := ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
    {x : E | ‖x‖ = 1 ∧ x i = 0 ∧ x j = 0} = {q.readout () () (k,true), pole (k,false)}

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have same := h 0 1 2 (by decide) (by decide) (by decide)
  change {x : E | ‖x‖ = 1 ∧ x 0 = 0 ∧ x 1 = 0} = {(0 : E), pole (2,false)} at same
  have hz : (0 : E) ∈ ({(0 : E), pole (2,false)} : Set E) := by simp
  rw [← same] at hz
  have impossible := hz.1
  simp at impossible

def family : Registration arena (type_of% @coordinate_circle_intersection) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coordinate_circle_intersection, erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := actual_depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@coordinate_circle_intersection) (Realization signature) Unit Unit where
  unitName := `SphericalCoordinateCounts.coordinate_circle_intersection.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts.Intersections.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => pole s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Intersections

end Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateCounts
