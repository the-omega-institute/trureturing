/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FibreStarIncidence
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Cubic degree at both parities bounds a fibre's occupancy by the holes in its adjacent fibres. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.IntervalCases

/-! A local bound on one parity bank in terms of holes in its four adjacent fibres. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FibreStarIncidence

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open BalancedCubeComponentBoundary (directions mem_directions)
open BalancedCubeGirth (flip_comm)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (restrictToFibre sameFibre)
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

private theorem sum_card_filter_comm {α β : Type*} (U : Finset α) (V : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    (∑ a ∈ U, (V.filter (p a)).card) = ∑ b ∈ V, (U.filter fun a => p a b).card := by
  simpa only [bipartiteAbove, bipartiteBelow] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := U) (t := V) p)

-- Count the same free edges from either end, with a test on the opposite endpoint.
open Classical in
private theorem sum_free_flip {L Y : Finset (Q 9)} {A : Finset (Fin 9)}
    (hflip : ∀ x ∈ L, ∀ j ∈ A, BalancedCriticalSpectrum.flip x j ∈ Y) (p : Q 9 → Prop)
    [DecidablePred p] :
    (∑ x ∈ L, (A.filter fun j => p (BalancedCriticalSpectrum.flip x j)).card) =
      ∑ y ∈ Y, if p y then (A.filter fun j => BalancedCriticalSpectrum.flip y j ∈ L).card else 0 := by
  calc
    _ = ∑ j ∈ A, (L.filter fun x => p (BalancedCriticalSpectrum.flip x j)).card :=
      sum_card_filter_comm L A (fun x j => p (BalancedCriticalSpectrum.flip x j))
    _ = ∑ j ∈ A, (Y.filter fun y => BalancedCriticalSpectrum.flip y j ∈ L ∧ p y).card := by
      apply sum_congr rfl
      intro j hj
      apply card_bij' (fun x _ => BalancedCriticalSpectrum.flip x j) (fun y _ => BalancedCriticalSpectrum.flip y j)
      · intro x hx
        obtain ⟨hxL, hp⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hflip x hxL j hj, by simpa only [BalancedCriticalSpectrum.flip_flip] using hxL, hp⟩
      · intro y hy
        obtain ⟨_, hyL, hp⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨hyL, by simpa only [BalancedCriticalSpectrum.flip_flip] using hp⟩
      · intro x _
        exact BalancedCriticalSpectrum.flip_flip x j
      · intro y _
        exact BalancedCriticalSpectrum.flip_flip y j
    _ = ∑ y ∈ Y, (A.filter fun j => BalancedCriticalSpectrum.flip y j ∈ L ∧ p y).card :=
      sum_card_filter_comm A Y (fun j y => BalancedCriticalSpectrum.flip y j ∈ L ∧ p y)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      by_cases hp : p y <;> simp [hp]

private theorem sameFibre_flip_both {A : Finset (Fin 9)} {z x : Q 9}
    (h : sameFibre A z x) (i : Fin 9) : sameFibre A (BalancedCriticalSpectrum.flip z i) (BalancedCriticalSpectrum.flip x i) := by
  intro j hj
  by_cases hji : j = i
  · subst j
    simp only [BalancedCriticalSpectrum.flip_apply_same, h i hj]
  · simpa only [BalancedCriticalSpectrum.flip, Function.update_of_ne hji] using h j hj

open Classical in
/-- A parity bank in a five-dimensional fibre of a cubic support requires at
least twelve sevenths as many parity holes across the four adjacent fibres. -/
theorem fibre_star_incidence (S : Finset (Q 9))
    (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (z : Q 9) (b : Bool) :
    let A := univ.map e
    let L := (restrictToFibre S A z).filter (fun x => parity x = b)
    let H (i : Fin 4) :=
      (restrictToFibre univ A (BalancedCriticalSpectrum.flip z (g i))).filter (fun x => parity x = b ∧ x ∉ S)
    12 * L.card ≤ 7 * (∑ i : Fin 4, (H i).card) := by
  intro A L H
  let Y := (restrictToFibre univ A z).filter (fun y => parity y = !b)
  let r (x : Q 9) := (A.filter fun j => BalancedCriticalSpectrum.flip x j ∈ S).card
  let outside (x : Q 9) := (univ.filter fun i : Fin 4 => BalancedCriticalSpectrum.flip x (g i) ∈ S)
  let k (y : Q 9) := (A.filter fun j => BalancedCriticalSpectrum.flip y j ∈ L).card
  let m (y : Q 9) := (univ.filter fun i : Fin 4 => BalancedCriticalSpectrum.flip y (g i) ∉ S).card
  let missing (x : Q 9) (i : Fin 4) :=
    (A.filter fun j => BalancedCriticalSpectrum.flip (BalancedCriticalSpectrum.flip x (g i)) j ∉ S).card
  let R := ∑ y ∈ Y, k y * m y
  let E := ∑ y ∈ Y, if y ∈ S then k y else 0

  have hA : A.card = 5 := by simp [A]
  have hout (i : Fin 4) : g i ∉ A := (hcover _).mpr ⟨i, rfl⟩
  have memL {x : Q 9} : x ∈ L ↔ x ∈ S ∧ sameFibre A z x ∧ parity x = b := by
    simp [L, restrictToFibre, and_assoc]
  have memY {y : Q 9} : y ∈ Y ↔ sameFibre A z y ∧ parity y = !b := by
    simp [Y, restrictToFibre]
  have memH {i : Fin 4} {x : Q 9} :
      x ∈ H i ↔ sameFibre A (BalancedCriticalSpectrum.flip z (g i)) x ∧ parity x = b ∧ x ∉ S := by
    simp [H, restrictToFibre]
  have hactive {x : Q 9} {j : Fin 9} (hx : sameFibre A z x) (hj : j ∈ A) :
      sameFibre A z (BalancedCriticalSpectrum.flip x j) :=
    fun l hl => (flip_same_fibre (z := x) hj l hl).trans (hx l hl)
  have hLY : ∀ x ∈ L, ∀ j ∈ A, BalancedCriticalSpectrum.flip x j ∈ Y := by
    intro x hx j hj
    obtain ⟨_, hf, hp⟩ := memL.mp hx
    exact memY.mpr ⟨hactive hf hj, by rw [parity_flip, hp]⟩

  have hdegree (x : Q 9) (hx : x ∈ S) : r x + (outside x).card = 3 := by
    have hfree : (A.filter fun j => BalancedCriticalSpectrum.flip x j ∈ S) = directions S x ∩ A := by
      ext j
      simp only [mem_filter, mem_inter, mem_directions, and_comm]
    have hoff : (outside x).map g = directions S x \ A := by
      ext j
      simp only [outside, mem_map, mem_filter, mem_univ, true_and, mem_sdiff, mem_directions]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hout i⟩
      · rintro ⟨hj, hjA⟩
        obtain ⟨i, rfl⟩ := (hcover j).mp hjA
        exact ⟨i, hj, rfl⟩
    calc
      r x + (outside x).card = (directions S x ∩ A).card + (directions S x \ A).card := by
        rw [← hoff, card_map, ← hfree]
      _ = (directions S x).card := card_inter_add_card_sdiff _ _
      _ = 3 := hreg x hx
  have hsplitOutside (y : Q 9) : (outside y).card + m y = 4 := by
    simpa [outside, m] using
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (fun i => BalancedCriticalSpectrum.flip y (g i) ∈ S))
  have hk_eq (y : Q 9) (hy : y ∈ Y) : k y = r y := by
    dsimp only [k, r]
    congr 1
    ext j
    simp only [mem_filter, memL]
    constructor
    · rintro ⟨hj, hs, _, _⟩
      exact ⟨hj, hs⟩
    · rintro ⟨hj, hs⟩
      obtain ⟨hf, hp⟩ := memY.mp hy
      exact ⟨hj, hs, hactive hf hj, by rw [parity_flip, hp, Bool.not_not]⟩

  -- Outside flips give a bijection from the missing incidences to the holes.
  have hholes : (∑ y ∈ Y, m y) = ∑ i : Fin 4, (H i).card := by
    calc
      _ = ∑ i : Fin 4, (Y.filter fun y => BalancedCriticalSpectrum.flip y (g i) ∉ S).card :=
        sum_card_filter_comm Y univ (fun y i => BalancedCriticalSpectrum.flip y (g i) ∉ S)
      _ = _ := by
        apply sum_congr rfl
        intro i _
        apply card_bij' (fun y _ => BalancedCriticalSpectrum.flip y (g i)) (fun x _ => BalancedCriticalSpectrum.flip x (g i))
        · intro y hy
          obtain ⟨hyY, hs⟩ := mem_filter.mp hy
          obtain ⟨hf, hp⟩ := memY.mp hyY
          exact memH.mpr ⟨sameFibre_flip_both hf _, by rw [parity_flip, hp, Bool.not_not], hs⟩
        · intro x hx
          obtain ⟨hf, hp, hs⟩ := memH.mp hx
          have hf' := sameFibre_flip_both hf (g i)
          exact mem_filter.mpr
            ⟨memY.mpr ⟨by simpa only [BalancedCriticalSpectrum.flip_flip] using hf', by rw [parity_flip, hp]⟩,
              by simpa only [BalancedCriticalSpectrum.flip_flip] using hs⟩
        · intro y _
          exact BalancedCriticalSpectrum.flip_flip y (g i)
        · intro x _
          exact BalancedCriticalSpectrum.flip_flip x (g i)

  have hupper : 4 * R + 12 * E ≤ 21 * (∑ i : Fin 4, (H i).card) := by
    rw [← hholes]
    simp only [R, E, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    by_cases hs : y ∈ S
    · have he := hk_eq y hy
      have hd := hdegree y hs
      have ho := hsplitOutside y
      have hk : k y ≤ 3 := by omega
      have hm : m y = k y + 1 := by omega
      rw [ite_eq_left hs, hm]
      interval_cases k y <;> decide
    · have hk : k y ≤ 5 := (card_filter_le A _).trans_eq hA
      simp only [ite_eq_right hs, mul_zero, add_zero, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right (m y) (show 4 * k y ≤ 21 by omega)

  have hE : (∑ x ∈ L, r x) = E := sum_free_flip hLY (fun y => y ∈ S)
  have hcomm (x : Q 9) (j : Fin 9) (i : Fin 4) :
      BalancedCriticalSpectrum.flip (BalancedCriticalSpectrum.flip x j) (g i) = BalancedCriticalSpectrum.flip (BalancedCriticalSpectrum.flip x (g i)) j := flip_comm x j (g i)
  have hR : (∑ x ∈ L, ∑ i : Fin 4, missing x i) = R := by
    calc
      _ = ∑ i : Fin 4, ∑ x ∈ L, missing x i := Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ y ∈ Y, if BalancedCriticalSpectrum.flip y (g i) ∉ S then k y else 0 := by
        apply sum_congr rfl
        intro i _
        simpa only [missing, k, hcomm] using
          (sum_free_flip hLY (fun y => BalancedCriticalSpectrum.flip y (g i) ∉ S))
      _ = ∑ y ∈ Y, ∑ i : Fin 4, if BalancedCriticalSpectrum.flip y (g i) ∉ S then k y else 0 := Finset.sum_comm
      _ = R := by
        apply sum_congr rfl
        intro y _
        calc
          _ = ∑ i : Fin 4, k y * (if BalancedCriticalSpectrum.flip y (g i) ∉ S then 1 else 0) := by
            apply sum_congr rfl
            intro i _
            by_cases h : BalancedCriticalSpectrum.flip y (g i) ∉ S <;> simp [h]
          _ = k y * m y := by
            rw [← mul_sum]
            simp only [sum_boole, Nat.cast_id, m]

  -- Each selected outside neighbour already spends one of its three edges
  -- on the return to the centre, leaving at least three free holes.
  have hmissing (x : Q 9) (i : Fin 4) (hx : x ∈ S) (hi : BalancedCriticalSpectrum.flip x (g i) ∈ S) :
      3 ≤ missing x i := by
    let u := BalancedCriticalSpectrum.flip x (g i)
    have hback : 0 < (outside u).card := card_pos.mpr ⟨i, mem_filter.mpr
      ⟨mem_univ _, by simpa [u] using hx⟩⟩
    have hd := hdegree u hi
    have hf : r u + missing x i = 5 := by
      simpa only [r, missing, u, hA] using
        (card_filter_add_card_filter_not (s := A) (fun j => BalancedCriticalSpectrum.flip u j ∈ S))
    omega
  have hrow (x : Q 9) (hx : x ∈ L) :
      9 ≤ (∑ i : Fin 4, missing x i) + 3 * r x := by
    have hs := (memL.mp hx).1
    have hd := hdegree x hs
    have hsum : 3 * (outside x).card ≤ ∑ i : Fin 4, missing x i := by
      calc
        _ = ∑ i ∈ outside x, 3 := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ outside x, missing x i := by
          apply sum_le_sum
          intro i hi
          exact hmissing x i hs (mem_filter.mp hi).2
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    omega
  have hlower : 9 * L.card ≤ R + 3 * E := by
    calc
      _ = ∑ x ∈ L, 9 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ L, ((∑ i : Fin 4, missing x i) + 3 * r x) := sum_le_sum hrow
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hR, hE]
  omega

#print axioms fibre_star_incidence

end Q9FibreStarIncidence
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
