import D5.S3.Geometry.AngularReadouts.ExtraCoordinateCosineCollision
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the extra projective query. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.ExtraCoordinateCosineCollision

open _root_.D5.S3.Geometry.AngularReadouts.ExtraCoordinateCosineCollision
open _root_.D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision (LatticePoint ray)
open _root_.D5.S3.Geometry.AngularReadouts.ProjectiveCosineGates (gate linearIndependent_gate)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false

noncomputable section

private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev Query := {p : V // p ≠ 0}

private def axis (i : Fin 4) : Query :=
  ⟨EuclideanSpace.single i 1, by
    intro h
    have hh := congrArg (fun p : V => p i) h
    simp at hh⟩

private abbrev sig := signature Unit (fun _ => Query) (fun _ => Query)

private def actual : Realization sig := realize sig (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => axis 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ q : Query,
    ∃ K : Fin 4 → LatticePoint, Function.Injective (ray ∘ K) ∧
      (∀ i j, |(K i).val j| ≤ 4) ∧ ∀ p : Query,
        CoordinateProbe p ∨ R.readout () () p = q → Agrees K p

private theorem bad : ¬ arena.Law erased := by
  intro h
  obtain ⟨K, hK, _, hp⟩ := h (axis 0)
  have dim : 3 ≤ Module.rank ℝ V := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hLI := (linearIndependent_gate dim (1/8) (by norm_num) (by norm_num)).comp (ray ∘ K) hK
  let c : Fin 4 → ℝ := ![1,1,-1,-1]
  have he : ∑ i, c i • gate (1/8) ((ray ∘ K) i) = 0 := by
    funext p
    have hsum := hp p (Or.inr rfl)
    unfold Agrees at hsum
    simp [Fin.sum_univ_four, c]
    linarith
  have hz := Fintype.linearIndependent_iff.mp hLI c he 0
  norm_num [c] at hz

private theorem axes_ne : axis 0 ≠ axis 1 := by
  intro h
  have hh := congrArg (fun p : Query => (p : V) 0) h
  simp [axis] at hh

def source : Registration arena (type_of% @extra_query_collides) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@extra_query_collides, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), axis 0, axis 1, axes_ne⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extra_query_collides) (Realization sig) Unit Unit where
  unitName := .str ``extra_query_collides "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ p => p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.ExtraCoordinateCosineCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "arg", "body", "domain", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.AngularReadouts.ExtraCoordinateCosineCollision
