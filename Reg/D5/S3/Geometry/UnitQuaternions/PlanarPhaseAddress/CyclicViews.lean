import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews

open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.FiniteReader (frameAt Coordinate Vertex)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature := SingleDependentReadout.signature
  (Σ _ : RootPermutation, Σ _ : ℕ, ℕ) (fun _ => Coordinate) (fun _ => Vertex)

private def actual : Realization signature :=
  realize signature (fun _ ⟨σ, n, index⟩ j => rename σ (frameAt n index j)) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (σ : RootPermutation) (n index : ℕ) (j : Coordinate),
    r.readout () ⟨σ, n, index⟩ j = frameAt n (reindex σ n index) (σ j)

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have value := congrFun (h (Equiv.refl Coordinate) 0 0 0) 0
  exact Nat.zero_ne_one (by exact value)

private theorem coordinate_dependence :
    rename (Equiv.refl Coordinate) (frameAt 0 0 0) ≠
      rename (Equiv.refl Coordinate) (frameAt 0 0 1) := by
  intro h
  exact Nat.one_ne_zero (congrFun h 0)

def source : Registration arena (type_of% @reindex_matches) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨reindex_matches, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨Equiv.refl Coordinate, 0, 0⟩, 0, 1, coordinate_dependence⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reindex_matches) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews.reindex_matches.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ ⟨σ, n, index⟩ j => rename σ (frameAt n index j)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.CyclicViews
