/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/Q9SevenPureFibreCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.InformationTheory.Hamming]
   utility: none
   digest: Closed-star incidence bounds the interior contribution to the weighted fibre budget. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

/-! Interior patterns and the weighted capacity of the seven-pure-fibre branch. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip_adj)
open BalancedCubeComponentBoundary (flip_injective)
open HuangThreeColumnIntegrality (neighbors common_neighbors_card_le_two)
open CoordinateHalves.BinaryCubeKernelSupport (cubeFinsetEquiv cubeFinsetEquiv_flip)
open private cubeParity cubeParity_ne_of_adj from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private at_most_one_pure_interior pure_edge_capacity_sum from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9PureFibreEdgeCapacity

local notation "flip" => BalancedCriticalSpectrum.flip

private def flipNeighbors (p : Q 4) : Finset (Q 4) :=
  univ.image (flip p)

private theorem flipNeighbors_card (p : Q 4) : (flipNeighbors p).card = 4 := by
  calc
    _ = (univ : Finset (Fin 4)).card := card_image_of_injective _ (flip_injective p)
    _ = 4 := by simp only [card_univ, Fintype.card_fin]

private theorem six_le_card_union_flipNeighbors {p q : Q 4} (hpq : p ≠ q) :
    6 ≤ (flipNeighbors p ∪ flipNeighbors q).card := by
  let e := cubeFinsetEquiv 4
  have hmem {x y : Q 4} (hy : y ∈ flipNeighbors x) : e y ∈ neighbors (e x) := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨i, mem_univ _, (cubeFinsetEquiv_flip x i).symm⟩
  have hsub : ((flipNeighbors p ∩ flipNeighbors q).map e.toEmbedding) ⊆
      neighbors (e p) ∩ neighbors (e q) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    exact mem_inter.mpr ⟨hmem (mem_inter.mp hx).1, hmem (mem_inter.mp hx).2⟩
  have hinter : (flipNeighbors p ∩ flipNeighbors q).card ≤ 2 := by
    simpa only [card_map] using
      (card_le_card hsub).trans (common_neighbors_card_le_two (fun h => hpq (e.injective h)))
  have hcard := card_union_add_card_inter (flipNeighbors p) (flipNeighbors q)
  simp only [flipNeighbors_card] at hcard
  omega

/-- A set containing the closed flip stars of at least three centres has at
least six points on one parity and at least `min 4 I.card` on the other. -/
theorem card_ge_of_three_interior (S I : Finset (Q 4)) (hIS : I ⊆ S)
    (hflip : ∀ p ∈ I, ∀ i : Fin 4, flip p i ∈ S) (hI : 3 ≤ I.card) :
    6 + min 4 I.card ≤ S.card := by
  classical
  let side (U : Finset (Q 4)) (b : Bool) := U.filter (fun p => cubeParity p = b)
  have hsplit (U : Finset (Q 4)) (b : Bool) :
      (side U b).card + (side U (!b)).card = U.card := by
    have hnot (p : Q 4) : (cubeParity p = !b) ↔ ¬ (cubeParity p = b) := by
      cases b <;> cases (cubeParity p) <;> decide
    simpa only [side, hnot] using
      (card_filter_add_card_filter_not (s := U) (fun p => cubeParity p = b))
  have hpair : ∃ b : Bool, 1 < (side I b).card := by
    have h := hsplit I false
    by_cases hb : 1 < (side I false).card
    · exact ⟨false, hb⟩
    · refine ⟨true, ?_⟩
      change (side I false).card + (side I true).card = I.card at h
      omega
  obtain ⟨b, hb⟩ := hpair
  obtain ⟨p, q, hp, hq, hpq⟩ := one_lt_card_iff.mp hb
  have hstar {c : Bool} {x : Q 4} (hx : x ∈ side I c) :
      flipNeighbors x ⊆ side S (!c) := by
    obtain ⟨hxI, hxc⟩ := mem_filter.mp hx
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨hflip x hxI i, ?_⟩
    rw [← hxc]
    exact Bool.eq_not_of_ne (Ne.symm (cubeParity_ne_of_adj (flip_adj x i)))
  have hsix := (six_le_card_union_flipNeighbors hpq).trans
    (card_le_card (union_subset (hstar hp) (hstar hq)))
  have hsmall : min 4 I.card ≤ (side S b).card := by
    by_cases h : (side I (!b)).Nonempty
    · obtain ⟨r, hr⟩ := h
      have hfour := card_le_card (hstar hr)
      rw [flipNeighbors_card, Bool.not_not] at hfour
      exact (min_le_left _ _).trans hfour
    · have hall := hsplit I b
      rw [not_nonempty_iff_eq_empty.mp h, card_empty, add_zero] at hall
      have hsub : side I b ⊆ side S b := filter_subset_filter _ hIS
      rw [← hall]
      exact (min_le_right _ _).trans (card_le_card hsub)
  have h := hsplit S b
  omega

/-- In a set of at most nine patterns there are at most three interior
centres. In a set of at most eight there are at most two. -/
theorem interior_card_bounds (S I : Finset (Q 4)) (hIS : I ⊆ S)
    (hflip : ∀ p ∈ I, ∀ i : Fin 4, flip p i ∈ S) :
    (S.card ≤ 9 → I.card ≤ 3) ∧ (S.card ≤ 8 → I.card ≤ 2) := by
  constructor
  · intro hS
    by_contra! hI
    have h := card_ge_of_three_interior S I hIS hflip (by omega)
    rw [min_eq_left (show 4 ≤ I.card by omega)] at h
    omega
  · intro hS
    by_contra! hI
    have hi3 : 3 ≤ I.card := by omega
    have h := card_ge_of_three_interior S I hIS hflip hi3
    have hmin : 3 ≤ min 4 I.card := le_min (by decide) hi3
    omega

/-- The pure edge budget charges seven for exposure to a mixed fibre and
an additional twenty-one for exposure to an opposite bank of size five. -/
theorem pure_edge_capacity_with_large_exposure
    (P M A : Finset (Q 4)) (holes edges : Q 4 → ℕ)
    (hline : ∀ p ∈ P, edges p ≤ 5 * holes p + 1)
    (hboundary : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p)
    (hA : A ⊆ P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M))
    (hstrong : ∀ p ∈ A, edges p + 27 ≤ 5 * holes p) :
    let I := P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)
    (∑ p ∈ P, edges p) + 7 * (P.card - I.card) + 21 * A.card ≤
      5 * (∑ p ∈ P, holes p) + P.card := by
  classical
  intro I
  let B := P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M)
  let flag (p : Q 4) : ℕ := if p ∈ A then 1 else 0
  let charged (p : Q 4) := edges p + 21 * flag p
  have hline' (p : Q 4) (hp : p ∈ P) : charged p ≤ 5 * holes p + 1 := by
    by_cases ha : p ∈ A
    · have h := hstrong p ha
      simp only [charged, flag, ite_eq_left ha, mul_one]
      omega
    · simpa [charged, flag, ha] using hline p hp
  have hboundary' (p : Q 4) (hp : p ∈ P) (hb : ∃ i : Fin 4, flip p i ∈ M) :
      charged p + 6 ≤ 5 * holes p := by
    by_cases ha : p ∈ A
    · have h := hstrong p ha
      simp only [charged, flag, ite_eq_left ha, mul_one]
      omega
    · simpa [charged, flag, ha] using hboundary p hp hb
  have hsum := pure_edge_capacity_sum P M holes charged hline' hboundary'
  have hAP : A ⊆ P := hA.trans (filter_subset _ _)
  have hflag : (∑ p ∈ P, flag p) = A.card := by
    simp only [flag, sum_boole, Nat.cast_id]
    congr 1
    ext p
    exact ⟨fun hp => (mem_filter.mp hp).2, fun hp => mem_filter.mpr ⟨hAP hp, hp⟩⟩
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p => ∃ i : Fin 4, flip p i ∈ M)
  change B.card + I.card = P.card at hsplit
  change (∑ p ∈ P, charged p) + 7 * B.card ≤ 5 * (∑ p ∈ P, holes p) + P.card at hsum
  simp only [charged, sum_add_distrib, ← mul_sum, hflag] at hsum
  omega

/-- Retaining the pure interior count gives a weighted mixed-fibre bound
for any number of mixed patterns. -/
theorem mixed_fibre_deficit_with_interior
    (P M A : Finset (Q 4)) (holes edges : Q 4 → ℕ) (deficit loss : ℕ)
    (hoccupancy : 129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card)
    (hedges : 215 + loss ≤ 15 * M.card + ∑ p ∈ P, edges p)
    (hline : ∀ p ∈ P, edges p ≤ 5 * holes p + 1)
    (hboundary : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p)
    (hA : A ⊆ P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M))
    (hstrong : ∀ p ∈ A, edges p + 27 ≤ 5 * holes p) :
    860 + 5 * deficit + loss + 21 * A.card ≤ 74 * P.card + 45 * M.card +
      7 * (P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)).card := by
  have h := pure_edge_capacity_with_large_exposure P M A holes edges hline hboundary hA hstrong
  dsimp only at h
  have hi := card_le_card (filter_subset (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M) P)
  omega

/-- Seven pure fibres leave at most one empty pattern. The weighted
exposure bound uses the number of pure patterns with no mixed neighbour. -/
theorem seven_pure_fibre_capacity
    (P M A : Finset (Q 4)) (holes edges : Q 4 → ℕ) (hpure : P.card = 7)
    (hdis : Disjoint P M) (deficit loss : ℕ)
    (hoccupancy : 129 + deficit + (∑ p ∈ P, holes p) ≤ 6 * M.card + 16 * P.card)
    (hedges : 215 + loss ≤ 15 * M.card + ∑ p ∈ P, edges p)
    (hline : ∀ p ∈ P, edges p ≤ 5 * holes p + 1)
    (hboundary : ∀ p ∈ P, (∃ i : Fin 4, flip p i ∈ M) → edges p + 6 ≤ 5 * holes p)
    (hA : A ⊆ P.filter (fun p => ∃ i : Fin 4, flip p i ∈ M))
    (hstrong : ∀ p ∈ A, edges p + 27 ≤ 5 * holes p) :
    let I := P.filter (fun p => ¬ ∃ i : Fin 4, flip p i ∈ M)
    let weight := 5 * deficit + loss + 21 * A.card
    8 ≤ M.card ∧ (univ \ (P ∪ M)).card ≤ 1 ∧
      (M.card = 8 → I.card ≤ 2 ∧ weight ≤ 18 + 7 * I.card ∧ weight ≤ 32 ∧ deficit ≤ 6) ∧
      (M.card = 9 → I.card ≤ 1 ∧ weight ≤ 70) := by
  classical
  intro I weight
  let S : Finset (Q 4) := univ \ M
  have hS : S.card + M.card = 16 := by
    change (univ \ M).card + M.card = 16
    rw [card_sdiff_add_card_eq_card (subset_univ M)]
    decide
  have hiP : I ⊆ P := filter_subset _ _
  have hiS : I ⊆ S := fun p hp =>
    mem_sdiff.mpr ⟨mem_univ _, fun hm => disjoint_left.mp hdis (hiP hp) hm⟩
  have hflip (p : Q 4) (hp : p ∈ I) (i : Fin 4) : flip p i ∈ S :=
    mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_filter.mp hp).2 ⟨i, hm⟩⟩
  have hbounds := interior_card_bounds S I hiS hflip
  have hi := card_le_card hiP
  have hw := mixed_fibre_deficit_with_interior P M A holes edges deficit loss
    hoccupancy hedges hline hboundary hA hstrong
  have hweighted : 860 + weight ≤ 74 * P.card + 45 * M.card + 7 * I.card := by
    simpa only [weight, ← Nat.add_assoc] using hw
  have hmixed : 8 ≤ M.card := by
    by_contra! hm
    have h7 : M.card = 7 := by omega
    have hi3 := hbounds.1 (by omega)
    omega
  have hempty : (univ \ (P ∪ M)).card + (P.card + M.card) = 16 := by
    rw [← card_union_of_disjoint hdis, card_sdiff_add_card_eq_card (subset_univ (P ∪ M))]
    decide
  refine ⟨hmixed, by omega, ?_, ?_⟩
  · intro h8
    have hi2 := hbounds.2 (by omega)
    have hw8 : weight ≤ 18 + 7 * I.card := by omega
    have hw32 : weight ≤ 32 := by omega
    refine ⟨hi2, hw8, hw32, ?_⟩
    dsimp only [weight] at hw32
    omega
  · intro h9
    have hi1 : I.card ≤ 1 := at_most_one_pure_interior P M hdis (by omega)
    exact ⟨hi1, by omega⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity
