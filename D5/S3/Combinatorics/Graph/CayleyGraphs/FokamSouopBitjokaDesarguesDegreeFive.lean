/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesarguesDegreeFive
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The degree-five Desargues candidate at abelian Cayley order 30. -/

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The degree-five Desargues candidate in Problem 2

Fokam Souop and Bitjoka, arXiv:2611.38617v1, Problem 2 and Proposition 4.11.
The order-fifteen quotient of the host has four steps. The configurations from
full involution fibers are ruled out by the resulting common-neighbor counts.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive

open Finset

private abbrev R := ZMod 15

private def steps (a b : R) : Finset R := {a, -a, b, -b}

private def neighbors (T : Finset R) (x : R) : Finset R :=
  T.map (Equiv.addLeft x).toEmbedding

private theorem mem_neighbors {T : Finset R} {x y : R} :
    y ∈ neighbors T x ↔ y - x ∈ T := by
  simp only [neighbors, mem_map, Equiv.toEmbedding_apply]
  change (∃ s ∈ T, x + s = y) ↔ _
  exact ⟨by rintro ⟨s, hs, rfl⟩; rwa [add_comm x, add_sub_cancel_right],
    fun h => ⟨y - x, h, add_sub_cancel _ _⟩⟩

private def common (T : Finset R) (x y : R) : ℕ :=
  ((neighbors T x) ∩ (neighbors T y)).card

private theorem common_translate (T : Finset R) (x y : R) :
    common T x y = common T 0 (y - x) := by
  unfold common
  apply card_bij (fun z _ => z - x)
  · intro z hz
    simp only [mem_inter, mem_neighbors] at hz ⊢
    simpa [sub_sub_sub_cancel_right] using hz
  · intro z _ w _ e
    exact sub_left_injective e
  · intro z hz
    refine ⟨z + x, ?_, add_sub_cancel_right _ _⟩
    simp only [mem_inter, mem_neighbors, sub_zero] at hz ⊢
    rw [add_sub_cancel_right, show z + x - y = z - (y - x) by ring]
    exact hz

private def hit (d s : R) : ℕ := if d = s then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
-- The kernel checks the differences of the four steps in the fifteen residues.
private theorem common_formula : ∀ a b : R, (steps a b).card = 4 →
    ∀ d : R, d ≠ 0 →
    common (steps a b) 0 d =
      ((hit d (2 * a) + hit d (-(2 * a))) +
      (hit d (2 * b) + hit d (-(2 * b)))) +
      2 * (hit d (a + b) + hit d (-(a + b)) +
        hit d (a - b) + hit d (-(a - b))) := by
  decide +kernel

private def doubled (a b : R) : Finset R := steps (2 * a) (2 * b)

set_option maxRecDepth 100000 in
private theorem doubled_facts : ∀ a b : R, (steps a b).card = 4 →
    (doubled a b).card = 4 ∧ 0 ∉ doubled a b ∧
    (∀ t ∈ steps a b, 2 * t ∈ doubled a b) ∧
    (∀ d : R, hit d (2 * a) + hit d (-(2 * a)) +
      (hit d (2 * b) + hit d (-(2 * b))) = if d ∈ doubled a b then 1 else 0) := by
  decide +kernel

private theorem common_odd {a b x y : R} (hT : (steps a b).card = 4) (hxy : x ≠ y) :
    common (steps a b) x y % 2 = 1 ↔ y - x ∈ doubled a b := by
  rw [common_translate, common_formula a b hT _ (sub_ne_zero.mpr hxy.symm),
    (doubled_facts a b hT).2.2.2]
  rw [Nat.add_mul_mod_self_left]
  by_cases h : y - x ∈ doubled a b <;> simp [h]

private theorem common_two {a b x y : R} (hT : (steps a b).card = 4)
    (hxy : x ≠ y) (h : common (steps a b) x y = 2) :
    y - x ∈ steps (a + b) (a - b) := by
  by_contra hn
  simp only [steps, mem_insert, mem_singleton, not_or] at hn
  rw [common_translate, common_formula a b hT _ (sub_ne_zero.mpr hxy.symm),
    (doubled_facts a b hT).2.2.2] at h
  simp only [hit, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, ite_false] at h
  split at h <;> omega

private theorem no_odd_clique {a b : R} (hT : (steps a b).card = 4)
    (hgen : AddSubgroup.closure (↑(steps a b) : Set R) = ⊤)
    {A : Finset R} (hA : A.card = 5)
    (hodd : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → common (steps a b) x y % 2 = 1) :
    False := by
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < A.card by omega)
  have hclosed (x : R) (hx : x ∈ A) (t : R) (ht : t ∈ steps a b) : x + 2 * t ∈ A := by
    have he : A = insert x (neighbors (doubled a b) x) := by
      apply eq_of_subset_of_card_le
      · intro y hy
        by_cases he : x = y
        · simp [← he]
        · exact mem_insert_of_mem (mem_neighbors.mpr ((common_odd hT he).mp (hodd x hx y hy he)))
      · rw [card_insert_of_notMem, neighbors, card_map, (doubled_facts a b hT).1, hA]
        rw [mem_neighbors, sub_self]
        exact (doubled_facts a b hT).2.1
    rw [he]
    exact mem_insert_of_mem (mem_neighbors.mpr (by
      rw [add_comm x, add_sub_cancel_right]
      exact (doubled_facts a b hT).2.2.1 t ht))
  let stab : AddSubgroup R :=
    { carrier := {t | ∀ x ∈ A, x + 2 * t ∈ A ∧ x - 2 * t ∈ A}
      zero_mem' := by simp
      add_mem' := by
        intro t u ht hu x hx
        change (∀ z ∈ A, z + 2 * t ∈ A ∧ z - 2 * t ∈ A) at ht
        change (∀ z ∈ A, z + 2 * u ∈ A ∧ z - 2 * u ∈ A) at hu
        constructor
        · rw [mul_add, ← add_assoc]
          exact (hu _ (ht x hx).1).1
        · rw [mul_add, ← sub_sub]
          exact (hu _ (ht x hx).2).2
      neg_mem' := by
        intro t ht x hx
        change (∀ z ∈ A, z + 2 * t ∈ A ∧ z - 2 * t ∈ A) at ht
        simpa [mul_neg, sub_eq_add_neg, and_comm] using ht x hx }
  have hstab : AddSubgroup.closure (↑(steps a b) : Set R) ≤ stab := by
    apply (AddSubgroup.closure_le stab).mpr
    intro t ht x hx
    refine ⟨hclosed x hx t ht, ?_⟩
    rw [sub_eq_add_neg, ← mul_neg]
    apply hclosed x hx (-t)
    change t ∈ steps a b at ht
    simp only [steps, mem_insert, mem_singleton] at ht ⊢
    rcases ht with h | h | h | h <;> simp [h]
  have hall : A = univ := by
    apply eq_univ_of_forall
    intro y
    let t : R := 8 * (y - x₀)
    have ht : t ∈ stab := hstab (by simp [hgen])
    have hy : x₀ + 2 * t = y := by
      dsimp [t]
      rw [← mul_assoc, show (2 : R) * 8 = 1 by decide, one_mul, add_sub_cancel]
    exact hy ▸ (ht x₀ hx₀).1
  have hcard : (univ : Finset R).card = 15 := by decide
  rw [hall, hcard] at hA
  omega

private theorem no_even_hub {a b : R} (hT : (steps a b).card = 4)
    {A : Finset R} (hA : A.card = 5)
    (heven : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → common (steps a b) x y % 2 = 0)
    (hhub : ∃ x ∈ A, ∀ y ∈ A, x ≠ y → common (steps a b) x y = 2) :
    False := by
  obtain ⟨x, hx, h⟩ := hhub
  let C := neighbors (steps (a + b) (a - b)) x
  have he : A.erase x = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hyx, hyA⟩ := mem_erase.mp hy
      exact mem_neighbors.mpr (common_two hT hyx.symm (h y hyA hyx.symm))
    · rw [card_erase_of_mem hx, hA]
      change (neighbors (steps (a + b) (a - b)) x).card ≤ 5 - 1
      rw [neighbors, card_map, steps]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (Nat.succ_le_succ
          ((card_insert_le _ _).trans (by simp)))))
  let y := x + (a - b)
  let z := x + (a + b)
  have hy : y ∈ A := mem_of_mem_erase (he.symm ▸ (show y ∈ C from mem_neighbors.mpr
    (show y - x ∈ steps (a + b) (a - b) by simp [y, add_comm x, steps])))
  have hz : z ∈ A := mem_of_mem_erase (he.symm ▸ (show z ∈ C from mem_neighbors.mpr
    (show z - x ∈ steps (a + b) (a - b) by simp [z, add_comm x, steps])))
  have hd : z - y = 2 * b := by dsimp [y, z]; ring
  have hm : z - y ∈ doubled a b := by simp [hd, doubled, steps]
  have hyz : y ≠ z := by
    intro h
    rw [h, sub_self] at hm
    exact (doubled_facts a b hT).2.1 hm
  have := (common_odd hT hyz).mpr hm
  have := heven y hy z hz hyz
  omega

#print axioms no_odd_clique
#print axioms no_even_hub

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesarguesDegreeFive
