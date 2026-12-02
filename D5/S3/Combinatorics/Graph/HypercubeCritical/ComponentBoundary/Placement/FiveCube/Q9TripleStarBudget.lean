/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9TripleStarBudget
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Three leaves of a transverse star leave at most one outside pure interior. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget
import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth

/-! Closed stars in the transverse four-cube constrain the joint weight of
a centre with at least three pure neighbours of the other colour. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TripleStarBudget

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9EightPureOppositeEdges (interiors)
open private flipNeighbors flipNeighbors_card six_le_card_union_flipNeighbors from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SevenPureFibreCapacity
open private cubeParity cubeParity_ne_of_adj from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private sum_le_cap from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureFibreBudget

private theorem adj_of_neighbour {x y : Q 4} (h : y ∈ flipNeighbors x) :
    (hypercube 4).Adj x y := by
  obtain ⟨a, _, rfl⟩ := mem_image.mp h
  exact BalancedCriticalSpectrum.flip_adj _ _

private theorem parity_of_neighbour {x y : Q 4} (h : y ∈ flipNeighbors x) :
    cubeParity y = !cubeParity x :=
  Bool.eq_not_of_ne (cubeParity_ne_of_adj (adj_of_neighbour h)).symm

open Classical in
private theorem closed_union_card_ge_eight {r s : Q 4} (hrs : r ≠ s) :
    8 ≤ ((insert r (flipNeighbors r)) ∪ (insert s (flipNeighbors s))).card := by
  let N := flipNeighbors r ∪ flipNeighbors s
  let Z := insert r (flipNeighbors r) ∪ insert s (flipNeighbors s)
  have hNZ : N ⊆ Z := union_subset_union (subset_insert _ _) (subset_insert _ _)
  by_cases hpar : cubeParity r = cubeParity s
  · have hNr : r ∉ N := by
      intro hr
      rcases mem_union.mp hr with hr | hr
      · exact (adj_of_neighbour hr).ne rfl
      · exact (cubeParity_ne_of_adj (adj_of_neighbour hr)) hpar.symm
    have hNs : s ∉ N := by
      intro hs
      rcases mem_union.mp hs with hs | hs
      · exact (cubeParity_ne_of_adj (adj_of_neighbour hs)) hpar
      · exact (adj_of_neighbour hs).ne rfl
    have hsub : insert r (insert s N) ⊆ Z :=
      insert_subset (mem_union_left _ (mem_insert_self _ _))
        (insert_subset (mem_union_right _ (mem_insert_self _ _)) hNZ)
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hrs,hNr]), card_insert_of_notMem hNs] at hcard
    have hn := six_le_card_union_flipNeighbors hrs
    change 6 ≤ N.card at hn
    exact (by omega : 8 ≤ Z.card)
  · have hdis : Disjoint (flipNeighbors r) (flipNeighbors s) := by
      apply disjoint_left.mpr
      intro x hx hy
      have he := (parity_of_neighbour hx).symm.trans (parity_of_neighbour hy)
      exact hpar (by simpa only [Bool.not_not] using congrArg Bool.not he)
    have hcard := card_le_card hNZ
    change (flipNeighbors r ∪ flipNeighbors s).card ≤ Z.card at hcard
    rw [card_union_of_disjoint hdis, flipNeighbors_card, flipNeighbors_card] at hcard
    exact hcard

open Classical in
/-- Two or more pure leaves at a common centre leave at most one outside
interior. Two outside interior stars would fill the pure support. -/
theorem outside_interiors_le_one (P L : Finset (Q 4)) (p : Q 4)
    (hP : P.card = 8) (hp : p ∈ P) (hLP : L ⊆ P)
    (hsize : 2 ≤ L.card) (hN : L ⊆ flipNeighbors p) :
    ((P \ insert p L) ∩ interiors P).card ≤ 1 := by
  let K := (P \ insert p L) ∩ interiors P
  change K.card ≤ 1
  by_contra! h
  obtain ⟨r, hr, s, hs, hrs⟩ := one_lt_card.mp h
  have hclosed (t : Q 4) (ht : t ∈ K) : insert t (flipNeighbors t) ⊆ P := by
    have hi := (mem_inter.mp ht).2
    apply insert_subset (mem_filter.mp hi).1
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2 i
  have hOutside {t : Q 4} (ht : t ∈ K) : t ≠ p ∧ t ∉ L := by
    have hm := (mem_sdiff.mp (mem_inter.mp ht).1).2
    simpa only [mem_insert, not_or] using hm
  have hZ (r s : Q 4) (hr : r ∈ K) (hs : s ∈ K) (hrs : r ≠ s) :
      insert r (flipNeighbors r) ∪ insert s (flipNeighbors s) = P := by
    apply eq_of_subset_of_card_le (union_subset (hclosed r hr) (hclosed s hs))
    exact hP ▸ closed_union_card_ge_eight hrs
  have hcontra (r s : Q 4) (hr : r ∈ K) (hs : s ∈ K) (hrs : r ≠ s)
      (hpr : p ∈ flipNeighbors r) : False := by
    have hz := hZ r s hr hs hrs
    have hLS : L ⊆ flipNeighbors s := by
      intro x hx
      have hxp := parity_of_neighbour (hN hx)
      have hrp := parity_of_neighbour hpr
      have hxpar : cubeParity x = cubeParity r := by rw [hxp, hrp, Bool.not_not]
      have hxr : x ∉ insert r (flipNeighbors r) := by
        intro hxr
        rcases mem_insert.mp hxr with rfl | hxN
        · exact (hOutside hr).2 hx
        · exact (cubeParity_ne_of_adj (adj_of_neighbour hxN)) hxpar.symm
      have hxU : x ∈ insert r (flipNeighbors r) ∪ insert s (flipNeighbors s) :=
        hz.symm ▸ hLP hx
      rcases mem_insert.mp ((mem_union.mp hxU).resolve_left hxr) with rfl | hsN
      · exact ((hOutside hs).2 hx).elim
      · exact hsN
    have hrP : r ∈ flipNeighbors p := by
      obtain ⟨i, hi⟩ := BalancedCubeGirth.adjacent_exists_flip (adj_of_neighbour hpr).symm
      exact mem_image.mpr ⟨i, mem_univ _, hi.symm⟩
    have hsum := card_union_add_card_inter (flipNeighbors p) (flipNeighbors s)
    rw [flipNeighbors_card, flipNeighbors_card] at hsum
    have hu := six_le_card_union_flipNeighbors (hOutside hs).1.symm
    have hIcap : (flipNeighbors p ∩ flipNeighbors s).card ≤ 2 := by omega
    have hnr : r ∉ flipNeighbors s := by
      intro hrsN
      have hs' : insert r L ⊆ flipNeighbors p ∩ flipNeighbors s :=
        insert_subset (mem_inter.mpr ⟨hrP,hrsN⟩) (subset_inter hN hLS)
      have hsLe := (card_le_card hs').trans hIcap
      rw [card_insert_of_notMem (hOutside hr).2] at hsLe
      omega
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < L.card)
    have hparRS : cubeParity r ≠ cubeParity s := by
      have hb := cubeParity_ne_of_adj (adj_of_neighbour (hLS ha))
      have he := (parity_of_neighbour (hN ha)).trans (parity_of_neighbour hrP).symm
      exact fun h => hb (h.symm.trans he.symm)
    have hdis : Disjoint (flipNeighbors r) (flipNeighbors s) := by
      apply disjoint_left.mpr
      intro x hrx hsx
      have he := (parity_of_neighbour hrx).symm.trans (parity_of_neighbour hsx)
      exact hparRS (by simpa only [Bool.not_not] using congrArg Bool.not he)
    have hNout : r ∉ flipNeighbors r ∪ flipNeighbors s := by
      simp only [mem_union, not_or]
      exact ⟨fun h => (adj_of_neighbour h).ne rfl, hnr⟩
    have hsub : insert r (flipNeighbors r ∪ flipNeighbors s) ⊆ P :=
      insert_subset (hclosed r hr (mem_insert_self _ _))
        (union_subset ((subset_insert _ _).trans (hclosed r hr))
          ((subset_insert _ _).trans (hclosed s hs)))
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hNout, card_union_of_disjoint hdis,
      flipNeighbors_card, flipNeighbors_card, hP] at hcard
    omega
  have hpU : p ∈ insert r (flipNeighbors r) ∪ insert s (flipNeighbors s) :=
    (hZ r s hr hs hrs).symm ▸ hp
  rcases mem_union.mp hpU with hx | hx
  · exact hcontra r s hr hs hrs ((mem_insert.mp hx).resolve_left (hOutside hr).1.symm)
  · exact hcontra s r hs hr hrs.symm ((mem_insert.mp hx).resolve_left (hOutside hs).1.symm)


private theorem star_joint_lower (P L : Finset (Q 4)) (p : Q 4)
    (hP : P.card = 8) (hp : p ∈ P) (hLP : L ⊆ P) (hL : 2 ≤ L.card)
    (hN : L ⊆ flipNeighbors p) (J : Q 4 → ℕ)
    (hTotal : (∑ r : Q 4, J r) = 387)
    (hMixed : ∀ r ∉ P, J r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → J r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, J r ≤ 30) :
    387 ≤ J p + (∑ r ∈ L, J r) + 29 * (7 - L.card) + 169 := by
  classical
  let E := insert p L
  let R := P \ E
  let I := R ∩ interiors P
  have hpL : p ∉ L := fun h => (adj_of_neighbour (hN h)).ne rfl
  have hE : E ⊆ P := insert_subset hp hLP
  have hEc : E.card = L.card + 1 := by rw [show E = insert p L from rfl, card_insert_of_notMem hpL]
  have hRc : R.card = 7 - L.card := by
    rw [show R = P \ E from rfl, card_sdiff_of_subset hE, hP, hEc]
    omega
  have hM : (univ \ P).card = 8 := by
    rw [card_sdiff_of_subset (subset_univ P), card_univ, hP]
    decide
  have hI : I.card ≤ 1 := outside_interiors_le_one P L p hP hp hLP hL hN
  have hIR : I ⊆ R := inter_subset_left
  have hSumM := sum_le_cap J (univ \ P) 21 (fun r hr => hMixed r (mem_sdiff.mp hr).2)
  have hSumI := sum_le_cap J I 30 (fun r hr => hInterior r (mem_inter.mp hr).2)
  have hSumR := sum_le_cap J (R \ I) 29 fun r hr => by
    obtain ⟨hrR, hrI⟩ := mem_sdiff.mp hr
    exact hExposed r (mem_sdiff.mp hrR).1 (fun hi => hrI (mem_inter.mpr ⟨hrR,hi⟩))
  have hCount := card_sdiff_add_card_eq_card hIR
  have hSplit := sum_sdiff (f := J) hIR
  have hSplitP : (∑ r ∈ R, J r) + (∑ r ∈ E, J r) = ∑ r ∈ P, J r := sum_sdiff hE
  have hAll := (sum_sdiff (f := J) (subset_univ P)).trans hTotal
  rw [hM] at hSumM
  rw [show E = insert p L from rfl, sum_insert hpL] at hSplitP
  omega

open Classical in
/-- A centre with three opposite pure neighbours cannot have a positive
chosen bank if its opposite bank obeys the two-colour degree bound. -/
theorem no_three_opposite_leaves (P L : Finset (Q 4)) (p : Q 4)
    (hP : P.card = 8) (hp : p ∈ P) (hLP : L ⊆ P)
    (hL : L.card = 3) (hN : L ⊆ flipNeighbors p)
    (n m : Q 4 → ℕ)
    (hTotal : (∑ r : Q 4, (2 * n r + m r)) = 387)
    (hMixed : ∀ r ∉ P, 2 * n r + m r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → 2 * n r + m r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, 2 * n r + m r ≤ 30)
    (hLocal : ∀ r, n r + m r ≤ 17)
    (hEdge : ∀ q ∈ L, n p + n q ≤ 13) (hpos : 0 < n p)
    (hcenter : m p ≤ 11 + (n p).choose 2) : False := by
  let J := fun r => 2 * n r + m r
  have hStar := star_joint_lower P L p hP hp hLP (by omega) hN J
    hTotal hMixed hExposed hInterior
  have hLow : 102 ≤ J p + (∑ r ∈ L, J r) := by omega
  have hN13 : n p ≤ 13 := by
    obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < L.card)
    exact (Nat.le_add_right _ _).trans (hEdge q hq)
  have hLeaves := sum_le_cap J L (30 - n p) (fun q hq => by
    have h := hEdge q hq
    have hh := hLocal q
    dsimp only [J]
    omega)
  rw [hL] at hLeaves
  have hpLocal := hLocal p
  have hep : J p = 2 * n p + m p := rfl
  have hSmall : n p ≤ 3 := by omega
  have hcases : n p = 1 ∨ n p = 2 ∨ n p = 3 := by omega
  rcases hcases with h | h | h <;> rw [h] at hcenter <;> norm_num at hcenter <;> omega


open Classical in
/-- A centre with two opposite pure neighbours has at most four chosen
vertices and at least thirteen opposite vertices. -/
theorem two_leaf_centre_occupancy (P L : Finset (Q 4)) (p : Q 4)
    (hP : P.card = 8) (hp : p ∈ P) (hLP : L ⊆ P)
    (hL : L.card = 2) (hN : L ⊆ flipNeighbors p)
    (n m : Q 4 → ℕ)
    (hTotal : (∑ r : Q 4, (2 * n r + m r)) = 387)
    (hMixed : ∀ r ∉ P, 2 * n r + m r ≤ 21)
    (hExposed : ∀ r ∈ P, r ∉ interiors P → 2 * n r + m r ≤ 29)
    (hInterior : ∀ r ∈ interiors P, 2 * n r + m r ≤ 30)
    (hLocal : ∀ r, n r + m r ≤ 17) (hEdge : ∀ q ∈ L, n p + n q ≤ 13) :
    n p ≤ 4 ∧ 13 ≤ m p := by
  let J := fun r => 2 * n r + m r
  have hStar := star_joint_lower P L p hP hp hLP (by omega) hN J
    hTotal hMixed hExposed hInterior
  have hLow : 73 ≤ J p + (∑ r ∈ L, J r) := by omega
  have hLeaf (r : Q 4) (hr : r ∈ L) : J r ≤ 30 - n p := by
    have h := hEdge r hr
    have hl := hLocal r
    dsimp [J]
    omega
  have hLeaves := sum_le_cap J L (30 - n p) hLeaf
  have hN13 : n p ≤ 13 := by
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < L.card)
    exact (Nat.le_add_right _ _).trans (hEdge r hr)
  rw [hL] at hLeaves
  have hpLocal := hLocal p
  have hpJ : J p = 2 * n p + m p := rfl
  exact ⟨by omega, by omega⟩

#print axioms no_three_opposite_leaves

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TripleStarBudget
