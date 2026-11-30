import D5.S3.Arith.Additive.HooshmandG1Refutation
import Mathlib.Algebra.Group.ULift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The ordered right difference selected by the collision criterion. -/

namespace Reg.D5.S3.Arith.Additive.HooshmandG1Refutation

open _root_.D5.S3.Arith.Additive.HooshmandG1Refutation
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

set_option autoImplicit false

universe u

private abbrev Parameters := Σ G : Type u, Σ _ : Group G, G

private abbrev signature : Signature where
  Params := Parameters.{u}
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p c => let _ : Group p.1 := p.2.1
    p.2.2 * c⁻¹) (fun e => nomatch e)

private def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ => @One.one _ p.2.1.toOne) (fun e => nomatch e)

private def arena : Arena where
  signature := signature.{u}
  Law R := ∀ {G : Type u} [group : Group G] (A B : Set G),
    direct A B ↔ ∀ b ∈ B, ∀ c ∈ B, R.readout () ⟨G, group, b⟩ c ∈ leftDiff A → b = c

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro law
  let G := ULift.{u} (Multiplicative ℤ)
  let _ : Group G := inferInstanceAs (Group (ULift.{u} (Multiplicative ℤ)))
  let x : G := ⟨Multiplicative.ofAdd 1⟩
  have hDirect : direct ({1} : Set G) univ := by
    apply (direct_iff_no_collision _ _).mpr
    intro b _ c _ h
    have hLeft : leftDiff ({1} : Set G) = {1} := by
      open scoped Pointwise in simp [leftDiff]
    rw [hLeft, Set.mem_singleton_iff] at h
    exact mul_inv_eq_one.mp h
  have hOne : (1 : G) ∈ leftDiff ({1} : Set G) := by
    open scoped Pointwise in simp [leftDiff]
  have hEq : (1 : G) = x :=
    (law ({1} : Set G) univ).mp hDirect 1 (Set.mem_univ _) x (Set.mem_univ _) hOne
  have hInt : (0 : ℤ) = 1 := congrArg (fun g : G => g.down.toAdd) hEq
  exact zero_ne_one hInt

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro i
  let G := ULift.{u} (Multiplicative ℤ)
  let _ : Group G := inferInstanceAs (Group (ULift.{u} (Multiplicative ℤ)))
  let x : G := ⟨Multiplicative.ofAdd 1⟩
  refine ⟨⟨G, inferInstance, 1⟩, 1, x, ?_⟩
  change (1 : G) * 1⁻¹ ≠ 1 * x⁻¹
  intro h
  have hEq : (1 : G) = x := inv_injective (mul_left_cancel h)
  have hInt : (0 : ℤ) = 1 := congrArg (fun g : G => g.down.toAdd) hEq
  exact zero_ne_one hInt

def family : Registration arena.{u} (type_of% @direct_iff_no_collision.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨direct_iff_no_collision, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (@Subsingleton.elim Unit _ j i)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, u+1, u, 0, u, 0, 0}
    (@direct_iff_no_collision.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Arith.Additive.HooshmandG1Refutation.direct_iff_no_collision.__information_unit
  realizationName := `Reg.D5.S3.Arith.Additive.HooshmandG1Refutation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p c => let _ : Group p.1 := p.2.1
    p.2.2 * c⁻¹) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Additive.HooshmandG1Refutation
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg",
        "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Additive.HooshmandG1Refutation
