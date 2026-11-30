/- GID: D5/S3/Combinatorics/Graph/PendantTheta/SelectionWeights
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/PendantTheta/SelectionWeights
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Weighted enumeration of pendant theta vertex subsets with both terminals and a full path. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! The path fibers retain exactly the chosen vertices and add up to the size of the subset. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights

open Finset
open scoped BigOperators

private def pathSelection {n : ℕ} (S : Finset (Fin n × Bool)) (i : Fin n) : Finset Bool :=
  univ.filter fun b => (i, b) ∈ S

private theorem mem_pathSelection {n : ℕ} (S : Finset (Fin n × Bool)) (i : Fin n) (b : Bool) :
    b ∈ pathSelection S i ↔ (i, b) ∈ S := by
  simp [pathSelection]

private def pathSelectionEquiv (n : ℕ) : Finset (Fin n × Bool) ≃ (Fin n → Finset Bool) where
  toFun := pathSelection
  invFun choices := univ.filter fun p => p.2 ∈ choices p.1
  left_inv S := by
    ext ⟨i, b⟩
    simp [mem_pathSelection]
  right_inv choices := by
    funext i
    ext b
    simp [mem_pathSelection]

private theorem card_eq_sum_pathSelection {n : ℕ} (S : Finset (Fin n × Bool)) :
    S.card = ∑ i, (pathSelection S i).card := by
  have h : (∑ p : Fin n × Bool, if p ∈ S then (1 : ℕ) else 0) =
      ∑ i, ∑ b : Bool, if (i, b) ∈ S then (1 : ℕ) else 0 :=
    Fintype.sum_prod_type _
  simpa [pathSelection] using h

private theorem sum_path_weights {n : ℕ} (allowed : Finset (Finset Bool)) (z : ℂ) :
    (∑ S ∈ (univ : Finset (Finset (Fin n × Bool))).filter
      (fun S => ∀ i, pathSelection S i ∈ allowed), z ^ S.card) =
      (∑ state ∈ allowed, z ^ state.card) ^ n := by
  calc
    _ = ∑ choices ∈ Fintype.piFinset (fun _ : Fin n => allowed),
        ∏ i, z ^ (choices i).card := by
      refine Finset.sum_equiv (pathSelectionEquiv n) ?_ ?_
      · intro S
        simp [pathSelectionEquiv, Fintype.mem_piFinset]
      · intro S _
        change z ^ S.card = ∏ i, z ^ (pathSelection S i).card
        rw [Finset.prod_pow_eq_pow_sum, card_eq_sum_pathSelection S]
    _ = _ := (Finset.sum_pow' allowed (fun state => z ^ state.card) n).symm

private theorem all_path_choices :
    (univ : Finset (Finset Bool)) = {∅, {false}, {true}, {false, true}} := by
  decide

private theorem noncrossing_path_choices :
    (univ : Finset (Finset Bool)).filter (fun state => ¬ (false ∈ state ∧ true ∈ state)) =
      {∅, {false}, {true}} := by
  decide

private theorem all_path_weight (z : ℂ) :
    (∑ state : Finset Bool, z ^ state.card) = (1 + z) ^ 2 := by
  rw [all_path_choices]
  simp (disch := decide) only [sum_insert, sum_singleton, card_insert_of_notMem,
    card_singleton, card_empty, pow_zero, pow_one]
  ring

private theorem noncrossing_path_weight (z : ℂ) :
    (∑ state ∈ (univ : Finset (Finset Bool)).filter
      (fun state => ¬ (false ∈ state ∧ true ∈ state)), z ^ state.card) = 1 + 2 * z := by
  rw [noncrossing_path_choices]
  simp (disch := decide) only [sum_insert, sum_singleton, card_singleton, card_empty,
    pow_zero, pow_one]
  ring

private theorem crossing_weight (n : ℕ) (z : ℂ) :
    (∑ S ∈ (univ : Finset (Finset (Fin n × Bool))).filter
      (fun S => ∃ i : Fin n, (i, false) ∈ S ∧ (i, true) ∈ S), z ^ S.card) =
      (1 + z) ^ (2 * n) - (1 + 2 * z) ^ n := by
  have hall : (∑ S : Finset (Fin n × Bool), z ^ S.card) = (1 + z) ^ (2 * n) := by
    simpa [all_path_weight, ← pow_mul] using
      (sum_path_weights (n := n) (univ : Finset (Finset Bool)) z)
  have hnone := sum_path_weights (n := n)
    ((univ : Finset (Finset Bool)).filter (fun state => ¬ (false ∈ state ∧ true ∈ state))) z
  rw [noncrossing_path_weight] at hnone
  simp only [mem_filter, mem_univ, true_and, mem_pathSelection, ← not_exists] at hnone
  apply eq_sub_iff_add_eq.mpr
  rw [← hnone, sum_filter_add_sum_filter_not, hall]

private theorem terminal_choices :
    (univ : Finset (Finset (Fin 4))).filter (fun S => 0 ∈ S ∧ 1 ∈ S) =
      {{0, 1}, {0, 1, 2}, {0, 1, 3}, {0, 1, 2, 3}} := by
  decide

private theorem terminal_weight (z : ℂ) :
    (∑ S ∈ (univ : Finset (Finset (Fin 4))).filter (fun S => 0 ∈ S ∧ 1 ∈ S), z ^ S.card) =
      z ^ 2 * (1 + z) ^ 2 := by
  rw [terminal_choices]
  simp (disch := decide) only [sum_insert, sum_singleton, card_insert_of_notMem, card_singleton]
  ring

/-- The weighted sum over subsets containing both terminals and both vertices of some path. -/
theorem sum_selected_weights (n : ℕ) (z : ℂ) :
    (∑ S ∈ (univ : Finset (Fin 4 ⊕ (Fin n × Bool))).powerset.filter
      (fun S => Sum.inl 0 ∈ S ∧ Sum.inl 1 ∈ S ∧
        ∃ i : Fin n, Sum.inr (i, false) ∈ S ∧ Sum.inr (i, true) ∈ S), z ^ S.card) =
      z ^ 2 * (1 + z) ^ 2 * ((1 + z) ^ (2 * n) - (1 + 2 * z) ^ n) := by
  let terminals := (univ : Finset (Finset (Fin 4))).filter (fun S => 0 ∈ S ∧ 1 ∈ S)
  let paths := (univ : Finset (Finset (Fin n × Bool))).filter
    (fun S => ∃ i : Fin n, (i, false) ∈ S ∧ (i, true) ∈ S)
  calc
    _ = ∑ pair ∈ terminals ×ˢ paths, z ^ pair.1.card * z ^ pair.2.card := by
      refine Finset.sum_equiv Finset.sumEquiv.toEquiv ?_ ?_
      · intro S
        simp [terminals, paths, and_assoc]
      · intro S _
        change z ^ S.card = z ^ S.toLeft.card * z ^ S.toRight.card
        rw [← pow_add, card_toLeft_add_card_toRight]
    _ = (∑ L ∈ terminals, z ^ L.card) * ∑ R ∈ paths, z ^ R.card := by
      rw [sum_product, sum_mul]
      simp only [mul_sum]
    _ = _ := by rw [terminal_weight z, crossing_weight n z]

end D5.S3.Combinatorics.Graph.PendantTheta.SelectionWeights
