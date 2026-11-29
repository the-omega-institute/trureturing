/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9TwoOppositeNeighbours
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The opposite banks of a two-leaf centre overload the mixed transverse receivers. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TwoLeafIncidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9ThreeOppositeNeighbours
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9OppositeReceiverCapacity

/-! Combine the eight-fibre joint budget with the two-colour receiving cut. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoOppositeNeighbours

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions flip_injective)
open Q9EightPureOppositeEdges (interiors)
open Q9TransverseEdgeProfile (bank transverseEdgeCount transverseEdgeCount_le_source
  transverseEdgeCount_le_target cubic_bank_incidence_balance)
open private flipNeighbors from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity

open Classical in
/-- Two opposite-colour pure neighbours are impossible if every other pure neighbour
has the colour of the occupied centre. -/
theorem no_two_opposite {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ i, i ∉ univ.map e ↔ ∃ a, g a = i)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hC : ∀ x ∈ C, (directions C x).card = 3)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (P : Finset (Q 4)) (hP : P.card = 8) (p : Q 4) (hp : p ∈ P)
    (I : Finset (Fin 4)) (hI : I.card = 2) (hPure : ∀ a ∈ I, flip p a ∈ P)
    (hPos : (bank C g b p).Nonempty) (hZero : bank D g b p = ∅)
    (hOther : ∀ a ∉ I, flip p a ∈ P → bank D g b (flip p a) = ∅)
    (hLeaf : ∀ a ∈ I, bank C g b (flip p a) = ∅) :
    let U := C ∪ D
    let n := fun r => (bank U g b r).card
    let m := fun r => (bank U g (!b) r).card
    let J := fun r => 2 * n r + m r
    (∑ r, J r) = 387 →
    (∀ r ∉ P, J r ≤ 21) →
    (∀ r ∈ P, r ∉ interiors P → J r ≤ 29) →
    (∀ r ∈ interiors P, J r ≤ 30) →
    (∀ r, n r + m r ≤ 17) →
    (∀ r ∉ P, (bank C g b r).card + (bank D g b r).card ≤ 6) →
    (∀ a ∈ I, n p + n (flip p a) ≤ 13) → False := by
  intro U n m J hTotal hMixed hExposed hInterior hLocal hMixedChosen hEdge
  let L := I.image (flip p)
  have hL : L.card = 2 := (card_image_of_injective I (flip_injective p)).trans hI
  have hLP : L ⊆ P := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
    exact hPure i hi
  have hLN : L ⊆ flipNeighbors p := image_subset_image (subset_univ I)
  obtain ⟨hn, hm⟩ := Q9TripleStarBudget.two_leaf_centre_occupancy P L p hP hp hLP hL hLN n m
    hTotal hMixed hExposed hInterior hLocal (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
      exact hEdge i hi)
  have hBank (t : Bool) : bank U g t p = bank C g t p ∪ bank D g t p := by
    unfold bank
    simp only [U, filter_union]
  have hChosen : n p = (bank C g b p).card := by
    change (bank U g b p).card = _
    rw [hBank, hZero, union_empty]
  rw [hChosen] at hn
  let nC := (bank C g b p).card
  let mC := (bank C g (!b) p).card
  let mD := (bank D g (!b) p).card
  have hm' : 13 ≤ mC + mD := by
    have h := card_union_le (bank C g (!b) p) (bank D g (!b) p)
    rw [← hBank] at h
    exact hm.trans h
  have h1 := Q9OppositeReceiverCapacity.free_star_opposite_capacity C D g e hcover b p hPos hsep
  obtain ⟨h2, h3⟩ := Q9OppositeReceiverCapacity.free_stars_opposite_capacity C D g e hcover b p hsep
  let M : Finset (Fin 4) := univ.filter (fun i => flip p i ∉ P)
  have hIM : Disjoint I M :=
    disjoint_left.mpr fun i hi hMi => (mem_filter.mp hMi).2 (hPure i hi)
  let EC i := transverseEdgeCount C g (!b) p i
  let ED i := transverseEdgeCount D g (!b) p i
  have hIncC : 3 * mC ≤ (∑ i, EC i) + 3 * nC := by
    have h := cubic_bank_incidence_balance C hC g e hcover (!b) p
    simp only [Bool.not_not] at h
    change (∑ i, EC i) + 3 * nC = _ + 3 * mC at h
    omega
  have hIncD : (∑ i, ED i) = 3 * mD := by
    have h := cubic_bank_incidence_balance D hD g e hcover (!b) p
    rw [Bool.not_not, hZero, card_empty, mul_zero, add_zero] at h
    have hout (i : Fin 4) : transverseEdgeCount D g (!b) (flip p i) i = 0 := by
      have hle := transverseEdgeCount_le_target D g (!b) (flip p i) i
      simpa only [Bool.not_not, BalancedCriticalSpectrum.flip_flip, hZero, card_empty,
        Nat.le_zero] using hle
    simpa only [hout, sum_const_zero, zero_add] using h
  refine Q9TwoLeafIncidence.impossible I M hI hIM nC mC mD (card_pos.mpr hPos) hn hm'
    (by change mD ≤ 11 at h1; omega)
    (fun hn => by have hh : mD ≤ 8 := h2 hn; omega)
    (fun hn => by have hh : mD ≤ 7 := h3 hn; omega) EC ED hIncC hIncD
    (transverseEdgeCount_le_source C g (!b) p)
    (transverseEdgeCount_le_source D g (!b) p) ?_ ?_ ?_
  · intro i hi
    have h := transverseEdgeCount_le_target C g (!b) p i
    simpa only [Bool.not_not, hLeaf i hi, card_empty, Nat.le_zero] using h
  · intro i hi hm
    have hpure : flip p i ∈ P := by
      by_contra h
      exact hm (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h := transverseEdgeCount_le_target D g (!b) p i
    simpa only [Bool.not_not, hOther i hi hpure, card_empty, Nat.le_zero] using h
  · intro i hi
    have hc := transverseEdgeCount_le_target C g (!b) p i
    have hd := transverseEdgeCount_le_target D g (!b) p i
    have hcap := hMixedChosen _ (mem_filter.mp hi).2
    change EC i ≤ _ at hc
    change ED i ≤ _ at hd
    rw [Bool.not_not] at hc hd
    omega

open Classical in
/-- At an occupied pure centre, the set of opposite-colour directions has at most one element. -/
theorem opposite_neighbour_card_le_one {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ i, i ∉ univ.map e ↔ ∃ a, g a = i)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hc : IsBalanced C) (hC : ∀ x ∈ C, (directions C x).card = 3)
    (hD : ∀ x ∈ D, (directions D x).card = 3)
    (P : Finset (Q 4)) (hP : P.card = 8) (p : Q 4) (hp : p ∈ P)
    (I : Finset (Fin 4)) (hPure : ∀ a ∈ I, flip p a ∈ P)
    (hPos : (bank C g b p).Nonempty) (hZero : bank D g b p = ∅)
    (hOther : ∀ a ∉ I, flip p a ∈ P → bank D g b (flip p a) = ∅)
    (hLeaf : ∀ a ∈ I, bank C g b (flip p a) = ∅) :
    let U := C ∪ D
    let n := fun r => (bank U g b r).card
    let m := fun r => (bank U g (!b) r).card
    let J := fun r => 2 * n r + m r
    (∑ r, J r) = 387 →
    (∀ r ∉ P, J r ≤ 21) →
    (∀ r ∈ P, r ∉ interiors P → J r ≤ 29) →
    (∀ r ∈ interiors P, J r ≤ 30) →
    (∀ r, n r + m r ≤ 17) →
    (∀ r ∉ P, (bank C g b r).card + (bank D g b r).card ≤ 6) →
    (∀ a ∈ I, n p + n (flip p a) ≤ 13) → I.card ≤ 1 := by
  intro U n m J hTotal hMixed hExposed hInterior hLocal hMixedChosen hEdge
  by_contra h
  by_cases hTwo : I.card = 2
  · exact no_two_opposite b g e hcover hsep hC hD P hP p hp I hTwo hPure
      hPos hZero hOther hLeaf hTotal hMixed hExposed hInterior hLocal hMixedChosen hEdge
  · obtain ⟨L, hLI, hL⟩ := le_card_iff_exists_subset_card.mp (show 3 ≤ I.card by omega)
    exact Q9ThreeOppositeNeighbours.no_three_opposite b g e hcover hsep hc hC P hP p hp L hL
      (fun a ha => hPure a (hLI ha)) hPos hZero (fun a ha => hLeaf a (hLI ha))
      hTotal hMixed hExposed hInterior hLocal (fun a ha => hEdge a (hLI ha))

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TwoOppositeNeighbours
