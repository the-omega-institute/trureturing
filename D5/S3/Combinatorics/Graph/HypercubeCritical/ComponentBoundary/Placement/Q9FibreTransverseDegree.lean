/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9FibreTransverseDegree
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Free and transverse degree counts constrain opposite parity banks. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence

/-! Free and transverse incidence counts for parity banks of a five-axis fibre. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9FibreTransverseDegree

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip flip_flip)
open BalancedCubeComponentBoundary (directions mem_directions)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (sameFibre restrictToFibre freeEdges)
open Q9FibreStarIncidence (fibre_star_outside_incidence)
open private flip_same_fibre from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private sameFibre_flip_both sum_card_filter_comm from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreStarIncidence

/-- The points of a support in one parity of a fibre. -/
noncomputable def parityBank (S : Finset (Q 9)) (A : Finset (Fin 9)) (z : Q 9)
    (b : Bool) : Finset (Q 9) :=
  (restrictToFibre S A z).filter fun x => parity x = b

private theorem mem_parityBank {S : Finset (Q 9)} {A : Finset (Fin 9)} {z x : Q 9}
    {b : Bool} : x ∈ parityBank S A z b ↔ x ∈ S ∧ sameFibre A z x ∧ parity x = b := by
  simp [parityBank, restrictToFibre, and_assoc]

/-- Total occupied transverse incidences out of a bank, counted by direction. -/
def transverseDegree (S L : Finset (Q 9)) (g : Fin 4 ↪ Fin 9) : ℕ :=
  ∑ i : Fin 4, (L.filter fun x => flip x (g i) ∈ S).card

private theorem freeEdges_card_flip (S T : Finset (Q 9)) (A : Finset (Fin 9))
    (z : Q 9) (b : Bool) :
    (freeEdges T (parityBank S A z b) A).card =
      (freeEdges S (parityBank T A z (!b)) A).card := by
  let reverse (p : Q 9 × Fin 9) : Q 9 × Fin 9 := (flip p.1 p.2, p.2)
  have hinv : Function.Involutive reverse := fun p => Prod.ext (flip_flip p.1 p.2) rfl
  have hmap (U V : Finset (Q 9)) (c : Bool) (p : Q 9 × Fin 9)
      (hp : p ∈ freeEdges V (parityBank U A z c) A) :
      reverse p ∈ freeEdges U (parityBank V A z (!c)) A := by
    obtain ⟨hp, hV⟩ := mem_filter.mp hp
    obtain ⟨hp, hi⟩ := mem_product.mp hp
    obtain ⟨hU, hf, hpar⟩ := mem_parityBank.mp hp
    have hf' : sameFibre A z (flip p.1 p.2) :=
      fun j hj => (flip_same_fibre (z := p.1) hi j hj).trans (hf j hj)
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_parityBank.mpr ⟨hV, hf', by rw [parity_flip, hpar]⟩, hi⟩,
      by simpa only [reverse, BalancedCriticalSpectrum.flip_flip] using hU⟩
  exact card_bij' (fun p _ => reverse p) (fun p _ => reverse p)
    (hmap S T b) (fun p hp => by simpa only [Bool.not_not] using hmap T S (!b) p hp)
    (fun p _ => hinv p) (fun p _ => hinv p)

/-- Every free flip out of the opposite bank lands in the chosen bank or in a
chosen-parity hole. A hole can receive at most one incidence per free axis. -/
theorem five_mul_opposite_card_le (S : Finset (Q 9)) (A : Finset (Fin 9)) (hA : A.card = 5)
    (z : Q 9) (b : Bool) :
    let L := parityBank S A z b
    let R := parityBank S A z (!b)
    let H := (parityBank univ A z b).filter fun x => x ∉ S
    5 * R.card ≤ (freeEdges S L A).card + 5 * H.card := by
  intro L R H
  let E := freeEdges S (parityBank univ A z b) A
  have htotal : E.card = 5 * R.card := by
    rw [show E.card = (freeEdges univ R A).card from freeEdges_card_flip univ S A z b]
    simp [freeEdges, hA, Nat.mul_comm]
  have hsplit := card_filter_add_card_filter_not (s := E) (fun p => p.1 ∈ S)
  have hoccupied : E.filter (fun p => p.1 ∈ S) = freeEdges S L A := by
    ext p
    simp only [E, L, freeEdges, mem_filter, product_eq_sprod,
      mem_product, mem_parityBank, mem_univ, true_and]
    tauto
  have hholes : (E.filter fun p => p.1 ∉ S) ⊆ H.product A := by
    intro p hp
    obtain ⟨hp, hhole⟩ := mem_filter.mp hp
    have hp' := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp'.1, hhole⟩, hp'.2⟩
  have hbound := card_le_card hholes
  change _ ≤ (H ×ˢ A).card at hbound
  rw [card_product, hA, Nat.mul_comm H.card] at hbound
  rw [hoccupied, htotal] at hsplit
  omega

/-- In a cubic support the free and transverse incidences account for the
whole degree of the chosen parity bank. -/
theorem transverseDegree_add_freeEdges (S : Finset (Q 9))
    (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) (z : Q 9) (b : Bool) :
    let A := univ.map e
    let L := parityBank S A z b
    transverseDegree S L g + (freeEdges S L A).card = 3 * L.card := by
  intro A L
  have hfree : (∑ x ∈ L, (A.filter fun j => flip x j ∈ S).card) = (freeEdges S L A).card :=
    (fibre_star_outside_incidence S hreg e g hcover z b).2.2.2.2.2.1
  rw [transverseDegree, ← sum_card_filter_comm L univ (fun x i => flip x (g i) ∈ S),
    ← hfree, ← sum_add_distrib]
  calc
    _ = ∑ x ∈ L, 3 := by
      apply sum_congr rfl
      intro x hx
      have htrans :
          ((univ : Finset (Fin 4)).filter fun i => BalancedCriticalSpectrum.flip x (g i) ∈ S).map g =
            directions S x \ A := by
        ext j
        simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff, mem_directions]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨hi, (hcover _).mpr ⟨i, rfl⟩⟩
        · rintro ⟨hj, hjA⟩
          obtain ⟨i, rfl⟩ := (hcover j).mp hjA
          exact ⟨i, hj, rfl⟩
      have hactive : (A.filter fun j => flip x j ∈ S) = directions S x ∩ A := by
        ext j
        simp only [mem_filter, mem_inter, mem_directions, and_comm]
      have hcard := congrArg Finset.card htrans
      rw [card_map] at hcard
      rw [hcard, hactive, Nat.add_comm, card_inter_add_card_sdiff]
      exact hreg x (mem_parityBank.mp hx).1
    _ = _ := by simp [Nat.mul_comm]

/-- The same free incidences are charged against the opposite bank's cubic
degree. The chosen holes bound the remaining transverse degree there. -/
theorem opposite_transverseDegree_le (S : Finset (Q 9))
    (hreg : ∀ x ∈ S, (directions S x).card = 3)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j) (z : Q 9) (b : Bool) :
    let A := univ.map e
    let L := parityBank S A z b
    let R := parityBank S A z (!b)
    let H := (parityBank univ A z b).filter fun x => x ∉ S
    let E := (freeEdges S L A).card
    transverseDegree S R g ≤ 3 * (H.card + E / 5) - E := by
  intro A L R H E
  have hA : A.card = 5 := by simp [A]
  have hholes : 5 * R.card ≤ E + 5 * H.card := five_mul_opposite_card_le S A hA z b
  have hdegree : transverseDegree S R g + (freeEdges S R A).card = 3 * R.card :=
    transverseDegree_add_freeEdges S hreg e g hcover z (!b)
  have hflip : (freeEdges S R A).card = E := (freeEdges_card_flip S S A z b).symm
  rw [hflip] at hdegree
  omega

/-- A direction into a bank from the adjacent opposite parity spends at most
the total transverse degree of the receiving bank. -/
theorem adjacent_transverse_card_le (S : Finset (Q 9)) (A : Finset (Fin 9))
    (g : Fin 4 ↪ Fin 9) (z : Q 9) (b : Bool) (i : Fin 4) :
    let L := parityBank S A z b
    let N := parityBank S A (flip z (g i)) (!b)
    (N.filter fun x => flip x (g i) ∈ S).card ≤ transverseDegree S L g := by
  intro L N
  have himage : (N.filter fun x => flip x (g i) ∈ S).card ≤
      (L.filter fun x => flip x (g i) ∈ S).card := by
    apply card_le_card_of_injOn (fun x => flip x (g i))
    · intro x hx
      obtain ⟨hxN, hs⟩ := mem_filter.mp hx
      obtain ⟨hxS, hf, hp⟩ := mem_parityBank.mp hxN
      refine mem_filter.mpr ⟨mem_parityBank.mpr ⟨hs, ?_, ?_⟩, ?_⟩
      · simpa only [BalancedCriticalSpectrum.flip_flip] using sameFibre_flip_both hf (g i)
      · rw [parity_flip, hp, Bool.not_not]
      · simpa only [BalancedCriticalSpectrum.flip_flip] using hxS
    · intro x _ y _ h
      simpa only [BalancedCriticalSpectrum.flip_flip] using
        congrArg (fun u => BalancedCriticalSpectrum.flip u (g i)) h
  exact himage.trans (single_le_sum (f := fun j => (L.filter fun x => flip x (g j) ∈ S).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i))

end Q9FibreTransverseDegree
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
