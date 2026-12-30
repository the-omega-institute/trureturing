import D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for the distinguishing integer query. -/

namespace Reg.D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision

open _root_.D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev sig := signature Unit (fun _ => LatticePoint) (fun _ => LatticePoint)

private def axis : LatticePoint :=
  ⟨![1, 0, 0, 0], by
    intro h
    have hh := congrFun h 0
    norm_num at hh⟩

private def otherAxis : LatticePoint :=
  ⟨![0, 1, 0, 0], by
    intro h
    have hh := congrFun h 1
    norm_num at hh⟩

private def actual : Realization sig := realize sig (fun _ _ q => q) (fun e => nomatch e)

private def erased : Realization sig := realize sig (fun _ _ _ => axis) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R :=
    ∀ (S : Finset LatticePoint) (H : ℕ),
      ∃ K : Bool × Fin 3 → LatticePoint,
        Function.Injective (ray ∘ K) ∧
        (∃ L : ℝ, (H : ℝ) < L ∧ ∀ p, ‖embed (K p)‖ ^ 2 = L) ∧
        (∀ q ∈ S, Agrees K q) ∧ ∃ q, ¬ Agrees K (R.readout () () q)

private theorem bad : ¬ arena.Law erased := by
  intro h
  obtain ⟨K, _, _, hS, q, hq⟩ := h {axis} 0
  exact hq (hS axis (Finset.mem_singleton_self _))

private theorem axes_ne : axis ≠ otherAxis := by
  intro h
  have hh := congrArg (fun q : LatticePoint => q.val 0) h
  norm_num [axis, otherAxis] at hh

def source : Registration arena (type_of% @fixed_queries_collide) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fixed_queries_collide, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), axis, otherAxis, axes_ne⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixed_queries_collide) (Realization sig) Unit Unit where
  unitName := .str ``fixed_queries_collide "audit"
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
  readout := some (realize sig (fun _ _ q => q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "arg", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.AngularReadouts.FixedQueryCosineCollision
