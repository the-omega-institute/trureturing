import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.FiniteGeometry.SphericalCoordinateFaces

/-! Source audit for the containing chamber in geometric wall incidence. -/

noncomputable section
namespace Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateFaces

open _root_.SphericalCoordinateFaces
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

universe u

abbrev Parameters := Σ I : Type u, Fintype I

abbrev signature : Signature where
  Params := Parameters.{u}
  State p := p.1 → Bool
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Set (V p.1)
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p s => @chamber p.1 p.2 s) (fun e => nomatch e)

def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {I : Type u} [f : Fintype I] [DecidableEq I]
    (i : I) (a : {j // j ≠ i} → Bool) (s : I → Bool),
    wall i a ⊆ r.readout () ⟨I, f⟩ s ↔ ∀ j : {j // j ≠ i}, a j = s j

private theorem bridge : (type_of% @wall_sub_chamber_iff.{u}) ↔ arena.{u}.Law actual :=
  Iff.rfl

private abbrev sampleI := ULift.{u} (Fin 2)
private abbrev sample : Parameters.{u} := ⟨sampleI, inferInstance⟩
private abbrev omitAxis : sampleI.{u} := ULift.up 0
private abbrev positiveAxis : sampleI.{u} := ULift.up 1
private noncomputable def point : V sampleI.{u} := EuclideanSpace.single positiveAxis 1

private theorem point_norm : ‖point.{u}‖ = 1 := by
  simp [point]

private theorem actual_point : point.{u} ∈ chamber (fun _ => true) := by
  refine ⟨point_norm, ?_⟩
  intro j
  by_cases hj : j = positiveAxis
  · simp [point, signed, hj]
  · simp [point, signed, hj]

private theorem erased_fails : ¬ arena.{u}.Law erased := by
  intro h
  have wallPoint : point.{u} ∈ wall omitAxis (fun _ => true) := by
    refine ⟨point_norm, ?_, fun j => actual_point.2 j⟩
    simp [point, show omitAxis.{u} ≠ positiveAxis by decide]
  have inside := (h omitAxis (fun _ => true) (fun _ => true)).2 (fun _ => rfl) wallPoint
  exact inside

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  cases role
  refine ⟨sample, fun _ => true, fun _ => false, ?_⟩
  change chamber (fun _ : sampleI.{u} => true) ≠ chamber (fun _ : sampleI.{u} => false)
  intro he
  have outside : point.{u} ∈ chamber (fun _ => false) := he ▸ actual_point
  have impossible := outside.2 positiveAxis
  have invalid : (0 : ℝ) ≤ -1 := by simpa [point, signed] using impossible
  exact (by norm_num : ¬ (0 : ℝ) ≤ -1) invalid

def family : Registration arena.{u} (type_of% @wall_sub_chamber_iff.{u}) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@wall_sub_chamber_iff.{u}), erased, erased_fails⟩
  sensitivity := ⟨fun i => ⟨erased,
    fun j h => (h (Subsingleton.elim j i)).elim, rfl, erased_fails⟩, fun e => nomatch e⟩
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,0,_,0,0}
    (@wall_sub_chamber_iff.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `SphericalCoordinateFaces.wall_sub_chamber_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateFaces.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => @chamber p.1 p.2 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.FiniteGeometry.SphericalCoordinateFaces
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.FiniteGeometry.SphericalCoordinateFaces
