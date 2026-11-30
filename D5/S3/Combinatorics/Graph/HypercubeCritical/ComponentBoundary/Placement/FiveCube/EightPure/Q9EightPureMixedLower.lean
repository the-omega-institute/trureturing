/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/Q9EightPureMixedLower
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallTransverseNeighbourhood
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9EmptyChosenFibres
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeSupplies
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge

/-! The free-edge budget forces six mixed fibres in an eight-pure layout. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureMixedLower

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced)
local notation "flip" => BalancedCriticalSpectrum.flip
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions directions_card)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank)
open Q9InactiveContactFibre (freeEdges)
open Q9SmallTransverseNeighbourhood (neighbourhood)
open private four_neighbourhood from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SmallTransverseNeighbourhood
open Q9FibreTransverseDegree (parityBank)
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open SupportedEigenSaturation (selected_neighbor_card)
open private free_penalty_of_opposite_neighbour parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree

open Q9PureFibreEdgeCapacity (five_axis_hole_linear_bound)
open Q9UniqueEdgeSupplies (cubic_fibre_totals)
open BalancedCriticalSpectrum (direction_edge_count directionEdges)

set_option maxHeartbeats 1800000 in
-- Account for free incidences and translate the mixed neighbourhood bound.
open Classical in
/-- Eight pure fibres force at least six mixed fibres in the 258-point
five-axis contact branch. In particular at most two chosen fibres are empty. -/
theorem eight_pure_forces_six_mixed {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsize : C.card + D.card = 258) :
    let U := C ∪ D
    let M := (univ : Finset (Q 4)).filter fun p =>
      (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty
    let E := (univ : Finset (Q 4)).filter fun p => bank U g b p = ∅
    ((univ : Finset (Q 4)) \ (M ∪ E)).card = 8 → 6 ≤ M.card ∧ E.card ≤ 2 := by
  intro U M E hP
  let A := univ.map e
  let P := (univ : Finset (Q 4)) \ (M ∪ E)
  let n (p : Q 4) := (bank U g b p).card
  let F (p : Q 4) := (freeEdges U (bank U g b p) A).card
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
      2 ≤ hammingDist x y := hammingDist_comm y x ▸ hsep y hy x hx
  have hC (x : Q 9) (hx : x ∈ C) := regular_directions C hrC hx
  have hD (x : Q 9) (hx : x ∈ D) := regular_directions D hrD hx
  have hNoFlip {S T : Finset (Q 9)}
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
      {x : Q 9} (hx : x ∈ S) (i : Fin 9) : flip x i ∉ T := by
    intro hy
    have h := hST x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hCD : Disjoint C D := disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    simp at h
  have hbU : IsBalanced U := balanced_union hCD (fun x hx y hy h => by
    change hammingDist x y = 1 at h
    have := hsep x hx y hy
    omega) hc hd
  have hdegree (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with hxc | hxd
    · have h : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left (hNoFlip hsep hxc i)
      rw [h, hC x hxc]
    · have h : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right (hNoFlip hsep' hxd i)
      rw [h, hD x hxd]
  have hreg : ((hypercube 9).induce (U : Set (Q 9))).IsRegularOfDegree 3 := by
    intro x
    have h := hdegree x.val x.property
    rw [directions_card] at h
    have hfilter : U.filter (fun y => (hypercube 9).Adj x.val y) =
        (hypercube 9).neighborFinset x.val ∩ U := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [hfilter, selected_neighbor_card x.property] at h
    exact h
  have hsizeU : U.card = 258 := by
    rw [show U = C ∪ D from rfl, card_union_of_disjoint hCD, hsize]
  have hBankUnion (t : Bool) (p : Q 4) :
      bank U g t p = bank C g t p ∪ bank D g t p := by
    ext x
    simp only [U, mem_bank, mem_union]
    tauto
  have hdis : Disjoint M E := disjoint_left.mpr fun p hp hq => by
    have hz : bank U g b p = ∅ := (mem_filter.mp hq).2
    have hn : (bank C g b p).Nonempty := (mem_filter.mp hp).2.1
    rw [hBankUnion, union_eq_empty] at hz
    exact hn.ne_empty hz.1
  have hmissing' (i : Fin 9) (hi : i ∉ A) :
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    rw [minimumDisplacements_swap_two D C b]
    exact hmissing i hi
  have hFreeBank {S T : Finset (Q 9)}
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
      {p : Q 4} :
      freeEdges (S ∪ T) (bank S g b p) A = freeEdges S (bank S g b p) A := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union]
    exact and_congr_right fun hv => or_iff_left (hNoFlip hST (mem_bank.mp hv.1).1 _)
  let N := neighbourhood M
  let X := P ∩ N
  have hX (p : Q 4) (hp : p ∈ X) : F p + 5 * n p ≤ 74 := by
    obtain ⟨hpP, hpN⟩ := mem_inter.mp hp
    have hpM : p ∉ M := fun h => (mem_sdiff.mp hpP).2 (mem_union_left _ h)
    obtain ⟨q, hq, hpq⟩ := mem_biUnion.mp hpN
    rcases mem_insert.mp hpq with hpq | hpq
    · exact (hpM (hpq.symm ▸ hq)).elim
    obtain ⟨i, _, hflip⟩ := mem_image.mp hpq
    have hi : flip p i ∈ M := by rw [← hflip, BalancedCriticalSpectrum.flip_flip]; exact hq
    obtain ⟨hCq, hDq⟩ := (mem_filter.mp hi).2
    have hf : F p + 6 ≤ 5 * (16 - n p) := by
      by_cases hC0 : bank C g b p = ∅
      · have hUD : bank U g b p = bank D g b p := by rw [hBankUnion, hC0, empty_union]
        rw [show F p = (freeEdges U (bank U g b p) A).card from rfl,
          show n p = (bank U g b p).card from rfl, hUD, show U = D ∪ C from union_comm C D,
          hFreeBank hsep']
        exact free_penalty_of_opposite_neighbour b g e hcover hsep hd
          (fun x hx => (hD x hx).le) hj hk hjk hmissing p i hCq
      · have hD0 : bank D g b p = ∅ := by
          by_contra h
          exact hpM (mem_filter.mpr ⟨mem_univ _,
            nonempty_iff_ne_empty.mpr hC0, nonempty_iff_ne_empty.mpr h⟩)
        have hUC : bank U g b p = bank C g b p := by rw [hBankUnion, hD0, union_empty]
        rw [show F p = (freeEdges U (bank U g b p) A).card from rfl,
          show n p = (bank U g b p).card from rfl, hUC, show U = C ∪ D from rfl, hFreeBank hsep]
        exact free_penalty_of_opposite_neighbour b g e hcover hsep' hc
          (fun x hx => (hC x hx).le) hj hk hjk hmissing' p i hDq
    omega
  have hLine (p : Q 4) : F p + 5 * n p ≤ 81 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    let L := parityBank U A z b
    let T := parityBank univ A z b
    have hsub : L ⊆ T := fun x hx =>
      mem_parityBank.mpr ⟨mem_univ x, (mem_parityBank.mp hx).2⟩
    have hT : T.card = 16 := five_axis_parity_fibre_card e z b
    have hn : n p = L.card := congrArg card (bank_eq_parityBank U g e hcover b p hz)
    have hholes : (T \ L).card = 16 - n p := by
      rw [card_sdiff_of_subset hsub, hT, hn]
    have h := (five_axis_hole_linear_bound U e ((hcover _).mpr ⟨0, rfl⟩) z b
      hbU (fun x hx => (hdegree x hx).le)).1
    have h' : (freeEdges U L A).card ≤ 5 * (T \ L).card + 1 := by
      have he : ((Q9InactiveContactFibre.restrictToFibre univ A z).filter
          (fun x => Q9IsotropicHuang.parity x = b ∧ x ∉ U)) = T \ L := by
        ext x
        simp only [mem_filter, mem_sdiff, T, L, mem_parityBank, mem_univ, true_and,
          Q9InactiveContactFibre.restrictToFibre]
        tauto
      rw [← he]
      exact h
    rw [hholes] at h'
    have hF : F p = (freeEdges U L A).card := by
      change (freeEdges U (bank U g b p) A).card = _
      rw [bank_eq_parityBank U g e hcover b p hz]
    have h16 := card_le_card hsub
    rw [hT, ← hn] at h16
    omega
  have hMixed (p : Q 4) (hp : p ∈ M) : F p + 5 * n p ≤ 45 := by
    obtain ⟨hcP, hdP⟩ := (mem_filter.mp hp).2
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hbc := bank_eq_parityBank C g e hcover b p hz
    have hbd := bank_eq_parityBank D g e hcover b p hz
    have hcz : (parityBank C A z b).Nonempty := hbc ▸ hcP
    have hdz : (parityBank D A z b).Nonempty := hbd ▸ hdP
    have hn6 := Q9InactiveContactFibre.mixed_five_axis_fibre_capacity b z e hsep hinside hcz hdz
    change (parityBank C A z b).card + (parityBank D A z b).card ≤ 6 at hn6
    have hf15 := Q9InactiveContactFibre.mixed_five_axis_fibre_edge_capacity b z e hsep
      hinside hc hd (fun x hx => (hC x hx).le) (fun x hx => (hD x hx).le) hcz hdz
    change (freeEdges C (parityBank C A z b) A).card +
      (freeEdges D (parityBank D A z b) A).card ≤ 15 at hf15
    rw [← hbc, ← hbd] at hn6 hf15
    have hDisBank : Disjoint (bank C g b p) (bank D g b p) :=
      disjoint_left.mpr fun x hx hy => disjoint_left.mp hCD (mem_bank.mp hx).1 (mem_bank.mp hy).1
    have hnEq : n p = (bank C g b p).card + (bank D g b p).card := by
      rw [show n p = (bank U g b p).card from rfl, hBankUnion, card_union_of_disjoint hDisBank]
    have hfEq : F p = (freeEdges C (bank C g b p) A).card +
        (freeEdges D (bank D g b p) A).card := by
      have hu : freeEdges U (bank U g b p) A =
          freeEdges C (bank C g b p) A ∪ freeEdges D (bank D g b p) A := by
        rw [hBankUnion]
        ext v
        simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
        constructor
        · rintro ⟨⟨hxc | hxd, ha⟩, hyc | hyd⟩
          · exact Or.inl ⟨⟨hxc, ha⟩, hyc⟩
          · exact (hNoFlip hsep (mem_bank.mp hxc).1 _ hyd).elim
          · exact (hNoFlip hsep' (mem_bank.mp hxd).1 _ hyc).elim
          · exact Or.inr ⟨⟨hxd, ha⟩, hyd⟩
        · rintro (⟨⟨hx, hi⟩, hy⟩ | ⟨⟨hx, hi⟩, hy⟩)
          · exact ⟨⟨Or.inl hx, hi⟩, Or.inl hy⟩
          · exact ⟨⟨Or.inr hx, hi⟩, Or.inr hy⟩
      rw [show F p = (freeEdges U (bank U g b p) A).card from rfl, hu, card_union_of_disjoint]
      exact disjoint_left.mpr fun v hx hy => disjoint_left.mp hDisBank
        (mem_product.mp (mem_filter.mp hx).1).1 (mem_product.mp (mem_filter.mp hy).1).1
    omega
  have hZero (p : Q 4) (hp : p ∈ E) : F p + 5 * n p = 0 := by
    have h := (mem_filter.mp hp).2
    simp [F, n, h, freeEdges]
  have hTotals : (∑ p : Q 4, (F p + 5 * n p)) = 860 := by
    have hf := cubic_fibre_totals U b g e hcover hbU hdegree hreg (parity_filter_card U b hreg)
    have hd := direction_edge_count (d := 3) U hreg hbU 0
    change (∑ p : Q 4, n p) = 3 * directionEdges U 0 ∧
      (∑ p : Q 4, F p) = 5 * directionEdges U 0 at hf
    rw [sum_add_distrib, ← mul_sum, hf.1, hf.2]
    omega
  let score (p : Q 4) := F p + 5 * n p
  have hPsum : (∑ p ∈ P, score p) + 7 * X.card ≤ 648 := by
    have h := sum_le_sum (s := P) (f := fun p => score p + if p ∈ X then 7 else 0)
      (g := fun _ => 81) (fun p hp => by
        by_cases hx : p ∈ X
        · simp only [if_pos hx]; have := hX p hx; dsimp [score]; omega
        · simpa only [if_neg hx, Nat.add_zero] using hLine p)
    have hx : P.filter (fun p => p ∈ X) = X := by
      ext p
      simp only [mem_filter, X, mem_inter, and_self_left]
    have hPc : P.card = 8 := hP
    simpa only [sum_add_distrib, sum_ite, sum_const_zero, add_zero, hx, sum_const,
      hPc, Nat.nsmul_eq_mul, Nat.mul_comm 7 X.card] using h
  have hMsum : (∑ p ∈ M, score p) ≤ 45 * M.card := calc
    _ ≤ ∑ _p ∈ M, (45 : ℕ) := sum_le_sum hMixed
    _ = _ := by simp [Nat.mul_comm]
  have hsplit := sum_sdiff (f := score) (subset_univ (M ∪ E))
  change (∑ p ∈ P, score p) + (∑ p ∈ M ∪ E, score p) = _ at hsplit
  rw [sum_union hdis, sum_eq_zero hZero, Nat.add_zero, hTotals] at hsplit
  have hME : (M ∪ E).card = 8 := by
    have h16 : (univ : Finset (Q 4)).card = 16 := by decide
    change ((univ : Finset (Q 4)) \ (M ∪ E)).card = 8 at hP
    rw [card_sdiff_of_subset (subset_univ _), h16] at hP
    have hcard := card_le_card (subset_univ (M ∪ E))
    rw [h16] at hcard
    omega
  have hSix : 6 ≤ M.card := by
    by_contra! hs
    have hm : M.card = 5 := by omega
    have hX1 : X.card ≤ 1 := by omega
    have hsub : N ⊆ (M ∪ E) ∪ X := by
      intro p hp
      by_cases hu : p ∈ M ∪ E
      · exact mem_union_left _ hu
      · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hu⟩, hp⟩)
    have hN9 : N.card ≤ 9 := (card_le_card hsub).trans (by
      have := card_union_le (M ∪ E) X
      omega)
    obtain ⟨K, hKM, hK⟩ := exists_subset_card_eq (s := M) (n := 4) (by omega)
    have hKN : neighbourhood K ⊆ N := by
      intro p hp
      obtain ⟨q, hq, he⟩ := mem_biUnion.mp hp
      exact mem_biUnion.mpr ⟨q, hKM hq, he⟩
    have h11 := (four_neighbourhood K hK).1
    exact (by omega : ¬ 11 ≤ N.card) (h11.trans (card_le_card hKN))
  rw [card_union_of_disjoint hdis] at hME
  exact ⟨hSix, by omega⟩

open Classical in
/-- The eight pure words leave at most two empty chosen-parity banks. -/
theorem empty_chosen_card_le_two {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬ T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (hsize : C.card + D.card = 258) (hpure : (Q9GeometricNumericalBridge.pureWords C D b g).card = 8) :
    ((univ : Finset (Q 4)).filter fun p => bank (C ∪ D) g b p = ∅).card ≤ 2 := by
  let M := (univ : Finset (Q 4)).filter fun p =>
    (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty
  let E := (univ : Finset (Q 4)).filter fun p => bank (C ∪ D) g b p = ∅
  have hbank (p : Q 4) : bank (C ∪ D) g b p = bank C g b p ∪ bank D g b p := by
    ext x
    simp only [mem_bank, mem_union]
    tauto
  have hP : univ \ (M ∪ E) = Q9GeometricNumericalBridge.pureWords C D b g := by
    ext p
    simp only [M, E, Q9GeometricNumericalBridge.pureWords, mem_filter, mem_univ, true_and,
      mem_sdiff, mem_union, hbank, union_eq_empty, nonempty_iff_ne_empty]
    tauto
  apply (eight_pure_forces_six_mixed b g e hcover hsep hinside hc hd hrC hrD
    hj hk hjk hmissing hsize ?_).2
  change (univ \ (M ∪ E)).card = 8
  rw [hP, hpure]

#print axioms empty_chosen_card_le_two

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureMixedLower
