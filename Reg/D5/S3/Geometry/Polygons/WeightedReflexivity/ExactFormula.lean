import D5.S3.Geometry.Polygons.WeightedReflexivity.ExactFormula
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

open scoped BigOperators

namespace ReflexivityWalk

private theorem next_triangle : ∀ i : Fin 3, next66 i = i + 1 := by decide

private theorem triangle_area (p : Fin 3 → Pt66) :
    twiceArea66 p = turn66 (p 0) (p 1) (p 2) := by
  rw [twiceArea66, Fin.sum_univ_three]
  simp only [next_triangle]
  norm_num
  unfold turn66
  ring

private theorem triangle_turn (p : Fin 3 → Pt66) (i : Fin 3) :
    turn66 (p i) (p (next66 i)) (p (next66 (next66 i))) = twiceArea66 p := by
  rw [triangle_area]
  fin_cases i <;> simp only [next_triangle] <;> norm_num <;> unfold turn66 <;> ring

private theorem triangle_reflex (p : Fin 3 → Pt66) : reflex66 p = 0 := by
  unfold reflex66
  simp only [triangle_turn, not_lt_of_ge (mul_self_nonneg (twiceArea66 p)),
    Finset.filter_false, Finset.card_empty]

private theorem value_at_three : value66 3 = 0 := by
  obtain ⟨p, _, σ, hs, hlower⟩ := (exact_worst_case 3 (by decide)).2
  have h := hlower σ hs
  rw [triangle_reflex] at h
  exact Nat.eq_zero_of_le_zero h

private def interiorGrid : Fin 4 → Grid66 3 :=
  ![(0,0), (3,0), (0,3), (1,1)]

private theorem grid_injective : Function.Injective (gridInReal ∘ interiorGrid) := by
  intro i j heq
  fin_cases i <;> fin_cases j <;>
    norm_num [interiorGrid, gridInReal] at *

private theorem interior_general : general66 (gridInReal ∘ interiorGrid) := by
  refine ⟨grid_injective, ?_⟩
  intro i j k hij hik hjk
  simp only [Function.comp_apply, grid_turn, Int.cast_ne_zero]
  revert i j k
  decide

private def signedGridArea (order : Fin 4 → Fin 4) : ℤ :=
  ∑ i, orient66 (0,0) (interiorGrid (order i)) (interiorGrid (order (next66 i)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem all_injective_have_reflex :
    ∀ order : Fin 4 → Fin 4, (∀ i j, order i = order j → i = j) →
      ∃ i, orient66 (interiorGrid (order i)) (interiorGrid (order (next66 i)))
        (interiorGrid (order (next66 (next66 i)))) * signedGridArea order < 0 := by
  decide

private theorem reflex_positive (σ : Equiv.Perm (Fin 4)) :
    0 < reflex66 ((gridInReal ∘ interiorGrid) ∘ σ) := by
  obtain ⟨i, hi⟩ := all_injective_have_reflex σ (fun _ _ h => σ.injective h)
  have harea : twiceArea66 ((gridInReal ∘ interiorGrid) ∘ σ) = (signedGridArea σ : ℝ) := by
    simp only [twiceArea66, signedGridArea, Function.comp_apply, Int.cast_sum]
    have hz : gridInReal ((0, 0) : Grid66 3) = (0, 0) := by norm_num [gridInReal]
    exact Finset.sum_congr rfl fun i _ => hz ▸ grid_turn (0,0) _ _
  unfold reflex66
  apply Finset.card_pos.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  rw [harea]
  simp only [Function.comp_apply, grid_turn, ← Int.cast_mul, Int.cast_lt_zero]
  exact hi

private theorem value_at_four_positive : 0 < value66 4 := by
  obtain ⟨σ, _, hle⟩ := (exact_worst_case 4 (by decide)).1 _ interior_general
  exact (reflex_positive σ).trans_le hle

end ReflexivityWalk

namespace Reg.D5.S3.Geometry.Polygons.WeightedReflexivity

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit ReflexivityWalk

attribute [local irreducible] value66

private abbrev signature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Fin 2
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev actual : Realization signature :=
  realize signature (fun _ _ n => value66 n) (fun e => nomatch e)

private def changed (role : Fin 2) : Realization signature :=
  realize signature
    (fun r _ n => if r = role then (if role = 0 then 0 else n + 1) else value66 n)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, 3 ≤ n →
    upper66 n (R.readout 0 () n) ∧ lower66 n (R.readout 1 () n)

private theorem changed_fails (role : Fin 2) : ¬ arena.Law (changed role) := by
  intro h
  fin_cases role
  · have hu := (h 4 (by decide)).1
    change upper66 4 0 at hu
    obtain ⟨σ, _, hle⟩ := hu _ ReflexivityWalk.interior_general
    exact (not_lt_of_ge hle) (ReflexivityWalk.reflex_positive σ)
  · have hl := (h 4 (by decide)).2
    change lower66 4 5 at hl
    obtain ⟨p, _, σ, hs, hle⟩ := hl
    exact (by decide : ¬ 5 ≤ 4) ((hle σ hs).trans (reflex_le (p ∘ σ)))

private theorem different_of_zero_of_pos {a b : ℕ}
    (ha : a = 0) (hb : 0 < b) : a ≠ b := by
  omega

def family : Registration arena (type_of% (@exact_worst_case)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_worst_case, changed 0, changed_fails 0⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨changed role, ?_, rfl, changed_fails role⟩
      intro r h
      funext p n
      change Fin 2 at r role
      change ℕ at n
      change value66 n = (if r = role then (if role = 0 then 0 else n + 1) else value66 n)
      rw [ite_eq_right h]
    · intro e
      exact nomatch e
  dependence := by
    change ObservationalDependence signature actual
    intro role
    refine ⟨(), (3 : ℕ), (4 : ℕ), ?_⟩
    exact @different_of_zero_of_pos (value66 3) (value66 4)
      ReflexivityWalk.value_at_three ReflexivityWalk.value_at_four_positive

def exactWorstCaseRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exact_worst_case) (Realization signature) Unit Unit where
  unitName := `ReflexivityWalk.exact_worst_case.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.WeightedReflexivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => value66 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.WeightedReflexivity.ExactFormula
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }, {
      path := #["body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.Polygons.WeightedReflexivity
