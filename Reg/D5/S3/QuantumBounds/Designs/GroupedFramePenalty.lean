import D5.S3.QuantumBounds.Designs.GroupedFramePenalty
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Algebra.Field.ULift
import Mathlib.Order.ULift
import Mathlib.Algebra.Order.Field.Rat

/-! Source audit for the calibrated grouped frame bound. -/

namespace Reg.D5.S3.QuantumBounds.Designs.GroupedFramePenalty

open _root_.D5.S3.QuantumBounds.Designs.GroupedFramePenalty
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open scoped BigOperators

set_option autoImplicit false

universe k u v

private abbrev dimSignature := signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization dimSignature :=
  realize dimSignature (fun _ _ d => d) (fun e => nomatch e)

private def erased : Realization dimSignature :=
  realize dimSignature (fun _ _ _ => 2) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := dimSignature
  Law O := ∀ {K : Type k} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      {d : ℕ} {A : Type u} {B : Type v} [Fintype A] [Fintype B]
      (x : A → Fin d → K) (y : B → Fin d → K)
      (_ : ∀ i, x i ≠ 0) (_ : ∀ j, y j ≠ 0)
      (_ : 1 < d) (t : K) (_ : (d : K) * t < 1)
      (_ : 2 * addedWeight d t (Fintype.card A : K) ≤ (Fintype.card B : K)),
    (Fintype.card A : K) * (addedWeight (O.readout () () d) t (Fintype.card A : K) - 1) ≤
        total t x y ∧
    ((∃ i j, overlap (x i) (y j) ≠ t) →
      (Fintype.card A : K) * (addedWeight d t (Fintype.card A : K) - 1) < total t x y) ∧
    (Fintype.card A : K) * (addedWeight d t (Fintype.card A : K) - 1) +
      (∑ j, (d : K) / ((d : K) - 1) *
        ((∑ i, overlap (x i) (y j)) - (Fintype.card A : K) * t) ^ 2) /
        (Fintype.card B : K) / (1 - t) ≤ total t x y

private local instance liftedRatOrder : IsStrictOrderedRing (ULift.{k} ℚ) :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) Iff.rfl Iff.rfl

private theorem erased_fails : ¬ arena.{k,u,v}.Law erased := by
  intro law
  let x : ULift.{u} Unit → Fin 4 → ULift.{k} ℚ := fun _ => ![1, 0, 0, 0]
  let y : ULift.{v} (Fin 2) → Fin 4 → ULift.{k} ℚ := fun _ => ![0, 1, 0, 0]
  have hx (i : ULift.{u} Unit) : x i ≠ 0 := by
    intro h
    have h' := congrFun h (0 : Fin 4)
    norm_num [x] at h'
  have hy (j : ULift.{v} (Fin 2)) : y j ≠ 0 := by
    intro h
    have h' := congrFun h (1 : Fin 4)
    norm_num [y] at h'
  have h := (law x y hx hy (by decide) (-1 / 2) (by norm_num)
    (by norm_num [addedWeight])).1
  have hdim : erased.readout () () 4 = 2 := rfl
  rw [hdim] at h
  norm_num [x, y, total, offSum, penalty, overlap, dotProduct, Fin.sum_univ_succ,
    addedWeight, nsmul_eq_mul] at h

private theorem actual_depends : ObservationalDependence dimSignature actual := by
  intro _
  refine ⟨(), 3, 4, ?_⟩
  change (3 : ℕ) ≠ 4
  decide

def family.{K,A,B} : Registration arena.{K,A,B} (type_of% @grouped_bound.{K,A,B}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@grouped_bound.{K,A,B}, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit.{K,A,B} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@grouped_bound.{K,A,B}) (Realization dimSignature) Unit Unit where
  unitName := .str ``grouped_bound "audit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{K,A,B}⟩
  objectArena := .source ⟨arena.{K,A,B}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{K,A,B} ⟨family.{K,A,B}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize dimSignature (fun _ _ d => d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.QuantumBounds.Designs.GroupedFramePenalty
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.QuantumBounds.Designs.GroupedFramePenalty
