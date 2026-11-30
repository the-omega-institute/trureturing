/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9UniqueEdgeSupplies
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five chosen vertices in a mixed fibre restrict free edges and the opposing transverse receiver. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9TransverseEdgeProfile
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9CompanionOrderBound

/-! The five-point mixed bank capacity at its own fibre and across a transverse flip. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9UniqueEdgeSupplies

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced directionEdges direction_edge_count)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9TransverseEdgeProfile (sum_transverseEdgeCount_add_freeEdges sum_transverseEdgeCount_eq_directionEdges)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions)
open Q9TransverseEdgeProfile (bank bank_eq_parityBank mem_bank transverseEdgeCount
  transverseEdgeCount_eq_card_filter transverseEdgeCount_le_target cubic_bank_incidence_balance)
open Q9InactiveContactFibre (freeEdges)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9FibreTransverseDegree (parityBank)
open Q9PureFibreEdgeCapacity (adjacent_fibre_five_point_capacity)
open private flipEquiv from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9DescendingEdgeParity
open private parity_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private projected_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9FibreCoordinates
open private mem_parityBank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FibreTransverseDegree
open private freeEdges_le_of_five_near_antipodes five_axis_cross_distance mixed_five_axis_fibre_shape from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9InactiveContactFibre

open Classical in
/-- A full mixed chosen bank loses three free incidences from its cubic budget. -/
theorem free_le_twelve {S T : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ T, ∀ y ∈ S, 2 ≤ hammingDist x y)
    (hinside : ∀ W ∈ minimumDisplacements T S b 2, ¬ W ⊆ univ.map e)
    (hbal : IsBalanced S) (hdeg : ∀ y ∈ S, (directions S y).card ≤ 3)
    (p : Q 4) (ht : (bank T g b p).Nonempty) (h5 : (bank S g b p).card = 5) :
    (freeEdges S (bank S g b p) (univ.map e)).card ≤ 12 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  rw [bank_eq_parityBank T g e hcover b p hz] at ht
  rw [bank_eq_parityBank S g e hcover b p hz] at h5 ⊢
  obtain ⟨x, hx⟩ := ht
  obtain ⟨hxT, hxF, hxb⟩ := mem_parityBank.mp hx
  have hA : (univ.map e).card = 5 := by simp
  refine freeEdges_le_of_five_near_antipodes _ hA x z hxF h5
    (fun _ hy => (mem_parityBank.mp hy).1) ?_ hdeg hbal
  intro y hy
  obtain ⟨hyS, hyF, hyb⟩ := mem_parityBank.mp hy
  exact ⟨hyF, five_axis_cross_distance b z _ hA hsep hinside hxT hyS hxb hyb hxF hyF⟩

open Classical in
/-- Five points on one side of a mixed fibre imply an upper bound of eight
on the other colour in the adjacent fibre. -/
theorem opposing_neighbour_le_eight {S T : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y)
    (hinside : ∀ W ∈ minimumDisplacements S T b 2, ¬ W ⊆ univ.map e)
    (hbal : IsBalanced T) (hdeg : ∀ y ∈ T, (directions T y).card ≤ 3)
    (p : Q 4) (i : Fin 4) {j k : Fin 9}
    (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmj : ({g i, j} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
    (hmk : ({g i, k} : Finset (Fin 9)) ∉ minimumDisplacements S T b 2)
    (h5 : (bank S g b p).card = 5) (ht : (bank T g b p).Nonempty) :
    (bank T g b (flip p i)).card ≤ 8 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have hq : flip z (g i) ∘ g = flip p i :=
    (projected_flip g z i).trans (congrArg (fun x => flip x i) hz)
  rw [bank_eq_parityBank S g e hcover b p hz] at h5
  rw [bank_eq_parityBank T g e hcover b p hz] at ht
  rw [bank_eq_parityBank T g e hcover b _ hq]
  exact (adjacent_fibre_five_point_capacity b z e
    ((hcover _).mpr ⟨i, rfl⟩) hj hk hjk hmj hmk hsep hinside hbal hdeg ht h5).1

open Classical in
/-- A six-point mixed chosen bank has sizes one and five. -/
theorem five_one_of_chosen_six {C D : Finset (Q 9)} (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ W ∈ minimumDisplacements C D b 2, ¬ W ⊆ univ.map e)
    (p : Q 4) (hc : (bank C g b p).Nonempty) (hd : (bank D g b p).Nonempty)
    (h : (bank C g b p).card + (bank D g b p).card = 6) :
    (bank C g b p).card = 5 ∧ (bank D g b p).card = 1 ∨
      (bank C g b p).card = 1 ∧ (bank D g b p).card = 5 := by
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  rw [bank_eq_parityBank C g e hcover b p hz] at hc h ⊢
  rw [bank_eq_parityBank D g e hcover b p hz] at hd h ⊢
  have hs := mixed_five_axis_fibre_shape b z e hsep hinside hc hd
  change (parityBank C (univ.map e) z b).card ≤ 5 ∧
    (parityBank D (univ.map e) z b).card ≤ 5 ∧
    _ ≤ 6 ∧ (1 < (parityBank C (univ.map e) z b).card → (parityBank D (univ.map e) z b).card ≤ 2) ∧
    (1 < (parityBank D (univ.map e) z b).card → (parityBank C (univ.map e) z b).card ≤ 2) at hs
  obtain ⟨hc5, hd5, _, hcd, hdc⟩ := hs
  by_cases hc2 : 1 < (parityBank C (univ.map e) z b).card
  · have hd2 := hcd hc2
    by_cases hd2' : 1 < (parityBank D (univ.map e) z b).card
    · have hc2' := hdc hd2'
      omega
    · have hd' := card_pos.mpr hd
      omega
  have hc' := card_pos.mpr hc
  have hd' := card_pos.mpr hd
  omega

open Classical in
/-- Uniform axis counts give the chosen and free-edge totals of a cubic component. -/
theorem cubic_fibre_totals (S : Finset (Q 9)) (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hbal : IsBalanced S) (hdeg : ∀ y ∈ S, (directions S y).card = 3)
    (hreg : ((hypercube 9).induce (S : Set (Q 9))).IsRegularOfDegree 3)
    (hParity : 2 * (S.filter (fun x => parity x = b)).card = S.card) :
    (∑ p : Q 4, (bank S g b p).card) = 3 * directionEdges S 0 ∧
      (∑ p : Q 4, (freeEdges S (bank S g b p) (univ.map e)).card) =
        5 * directionEdges S 0 := by
  have hsize (i : Fin 9) : 6 * directionEdges S i = S.card :=
    direction_edge_count (d := 3) S hreg hbal i
  have hBank : (∑ p : Q 4, (bank S g b p).card) =
      (S.filter (fun x => parity x = b)).card :=
    (card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ g)
      (s := S.filter (fun x => parity x = b)) (t := (univ : Finset (Q 4)))
      (fun _ _ => mem_univ _)).symm
  have hChosen : (∑ p : Q 4, (bank S g b p).card) = 3 * directionEdges S 0 := by
    have h := hsize 0
    omega
  refine ⟨hChosen, ?_⟩
  have hAxes (i : Fin 4) : (∑ p : Q 4, Q9TransverseEdgeProfile.transverseEdgeCount S g b p i) =
      directionEdges S 0 := by
    rw [sum_transverseEdgeCount_eq_directionEdges S g b i]
    have h := hsize (g i)
    have h0 := hsize 0
    omega
  have hSum := sum_congr rfl (fun p (_ : p ∈ (univ : Finset (Q 4))) =>
    sum_transverseEdgeCount_add_freeEdges S hdeg g e hcover b p)
  rw [sum_add_distrib, sum_comm (s := (univ : Finset (Q 4))) (t := (univ : Finset (Fin 4))),
    ← mul_sum, hChosen] at hSum
  simp_rw [hAxes] at hSum
  simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hSum
  omega

open Classical in
/-- Separation lets the 258-vertex companion lower bound apply to a cubic component. -/
theorem direction_ge_eleven {C D : Finset (Q 9)}
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hC : C.Nonempty) (hbal : IsBalanced C)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : (C ∪ D).card = 258)
    (hdeg : ∀ x ∈ C ∪ D, (directions (C ∪ D) x).card ≤ 3) :
    11 ≤ directionEdges C 0 := by
  let U := C ∪ D
  have hSubcubic (x : (U : Set (Q 9))) :
      ((hypercube 9).induce (U : Set (Q 9))).degree x ≤ 3 := by
    have h := hdeg x.val x.property
    rw [BalancedCubeComponentBoundary.directions_card] at h
    have he : U.filter (fun y => (hypercube 9).Adj x.val y) =
        (hypercube 9).neighborFinset x.val ∩ U := by
      ext y
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [he, SupportedEigenSaturation.selected_neighbor_card x.property] at h
    exact h
  have hClosed : ∀ x ∈ C, ∀ y ∈ U, (hypercube 9).Adj x y → y ∈ C := by
    intro x hx y hy hadj
    apply (mem_union.mp hy).resolve_right
    intro hyD
    have h := hsep x hx y hyD
    change hammingDist x y = 1 at hadj
    omega
  have hLower := companion_order_ge_sixty_six hsize hSubcubic hC hrC hbal subset_union_left hClosed
  have hExact : 6 * directionEdges C 0 = C.card := direction_edge_count (d := 3) C hrC hbal 0
  omega

/-- The two banks at a transverse edge share sixteen free slots. Their
occupancy in excess of sixteen forces that many transverse edges. -/
theorem transverse_occ_add_le_edges_add_sixteen (S : Finset (Q 9))
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (b : Bool) (p : Q 4) (a : Fin 4) :
    (bank S g b p).card + (bank S g (!b) (flip p a)).card ≤
      transverseEdgeCount S g b p a + 16 := by
  classical
  let H := bank univ g b p
  let X := bank S g b p
  let Y := (bank S g (!b) (flip p a)).map (flipEquiv (g a)).toEmbedding
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have hH : H.card = 16 := by
    change (bank univ g b p).card = 16
    rw [bank_eq_parityBank univ g e hcover b p hz]
    exact five_axis_parity_fibre_card e z b
  have hX : X ⊆ H := fun y hy =>
    mem_bank.mpr ⟨mem_univ y, (mem_bank.mp hy).2⟩
  have hY : Y ⊆ H := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    obtain ⟨_, hb, hp⟩ := mem_bank.mp hx
    change flip x (g a) ∈ H
    exact mem_bank.mpr ⟨mem_univ _, by rw [parity_flip, hb, Bool.not_not],
      by simp only [projected_flip, hp, BalancedCriticalSpectrum.flip_flip]⟩
  have hXY : X ∩ Y = X.filter (fun x => flip x (g a) ∈ S) := by
    ext x
    rw [mem_inter, mem_filter]
    apply and_congr_right
    intro hx
    rw [show x ∈ Y ↔ flip x (g a) ∈ bank S g (!b) (flip p a) from mem_map_equiv]
    exact ⟨fun hy => (mem_bank.mp hy).1, fun hy => Q9TransverseEdgeProfile.flip_mem_bank hx hy⟩
  have hUnion := card_le_card (union_subset hX hY)
  rw [hH] at hUnion
  have hsum := card_union_add_card_inter X Y
  rw [hXY, show Y.card = (bank S g (!b) (flip p a)).card from card_map _] at hsum
  rw [transverseEdgeCount_eq_card_filter]
  change X.card + _ ≤ (X.filter _).card + 16
  omega

open Classical in
/-- The four incoming matchings and cubic balance limit the occupancy of a closed
transverse star. The count uses the full induced cubic support. -/
theorem closed_star_filtering (S : Finset (Q 9)) (b : Bool)
    (g : Fin 4 ↪ Fin 9) (e : Fin 5 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hdeg : ∀ y ∈ S, (directions S y).card = 3) (p : Q 4) :
    let n := fun q => (bank S g b q).card
    let m := fun q => (bank S g (!b) q).card
    3 * n p + m p + (∑ i : Fin 4, n (flip p i)) ≤
      64 + ∑ i : Fin 4, m (flip p i) := by
  intro n m
  have hIncoming (i : Fin 4) : n (flip p i) + m p ≤
      transverseEdgeCount S g b (flip p i) i + 16 := by
    simpa only [n, m, BalancedCriticalSpectrum.flip_flip] using
      transverse_occ_add_le_edges_add_sixteen S g e hcover b (flip p i) i
  have hIn := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hIncoming i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hIn
  have hOutgoing (i : Fin 4) : transverseEdgeCount S g b p i ≤ m (flip p i) :=
    transverseEdgeCount_le_target S g b p i
  have hOut := sum_le_sum (s := (univ : Finset (Fin 4))) (fun i _ => hOutgoing i)
  have hBalance := cubic_bank_incidence_balance S hdeg g e hcover b p
  change (∑ i, transverseEdgeCount S g b p i) + 3 * m p =
    (∑ i, transverseEdgeCount S g b (flip p i) i) + 3 * n p at hBalance
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9UniqueEdgeSupplies
