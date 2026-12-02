/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/TwoEmpty/Q9EmptyBankFlow
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9EmptyChosenFibres
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9GeometricNumericalBridge

/-! Cancel the internal edges before counting along the transverse cube. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EmptyBankFlow

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q flip IsBalanced directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9TransverseEdgeProfile
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity
open private fibre_capacity from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.Q9EmptyChosenFibres
open private sum_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure
open private parity_filter_card mixed_bank_joint_le_twenty_one from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

/-- Occupancy and transverse flow with the within-fibre incidences eliminated. -/
structure Flow where
  chosen : Mask → ℕ
  opposite : Mask → ℕ
  edge : Mask → Fin 4 → ℕ

def mixed (P E : Finset Mask) : Finset Mask := univ \ (P ∪ E)

/-- The constraints depend on the transverse geometry and the two support sets. -/
structure Feasible (F : Flow) (P E : Finset Mask) : Prop where
  chosen_total : (∑ p, F.chosen p) = 129
  edge_total : (∑ p, ∑ i, F.edge p i) = 172
  empty_chosen : ∀ p ∈ E, F.chosen p = 0
  empty_edge : ∀ p ∈ E, ∀ i, F.edge p i = 0
  occupancy : ∀ p, F.chosen p + F.opposite p ≤ 17
  mixed_chosen : ∀ p ∈ mixed P E, F.chosen p ≤ 6
  mixed_joint : ∀ p ∈ mixed P E, 2 * F.chosen p + F.opposite p ≤ 21
  balance : ∀ p, (∑ i, F.edge p i) + 3 * F.opposite p =
    (∑ i, F.edge (maskFlip p i) i) + 3 * F.chosen p
  overlap : ∀ p i, F.chosen p + F.opposite (maskFlip p i) ≤ 16 + F.edge p i

/-- Relabel the transverse words and their coordinate directions together. -/
def Flow.reindex (F : Flow) (π : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4)) : Flow where
  chosen p := F.chosen (π.symm p)
  opposite p := F.opposite (π.symm p)
  edge p i := F.edge (π.symm p) (σ.symm i)

/-- Translations and coordinate permutations preserve the flow constraints. -/
theorem Feasible.reindex {F : Flow} {P E : Finset Mask} (h : Feasible F P E)
    (π : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ p i, π (maskFlip p i) = maskFlip (π p) (σ i)) :
    Feasible (F.reindex π σ) (P.map π.toEmbedding) (E.map π.toEmbedding) := by
  have hflip (p : Mask) (i : Fin 4) :
      π.symm (maskFlip p i) = maskFlip (π.symm p) (σ.symm i) := by
    apply π.injective
    rw [π.apply_symm_apply, hπ, π.apply_symm_apply, σ.apply_symm_apply]
  have hmix (p : Mask) :
      p ∈ mixed (P.map π.toEmbedding) (E.map π.toEmbedding) ↔
        π.symm p ∈ mixed P E := by
    simp only [mixed, mem_sdiff, mem_univ, true_and, mem_union, mem_map_equiv]
  have sum_words (a : Mask → ℕ) :
      (∑ p : Mask, a (π.symm p)) = ∑ p : Mask, a p := Equiv.sum_comp π.symm a
  have sum_dirs (a : Fin 4 → ℕ) :
      (∑ i : Fin 4, a (σ.symm i)) = ∑ i : Fin 4, a i := Equiv.sum_comp σ.symm a
  refine {
    chosen_total := (sum_words F.chosen).trans h.chosen_total
    edge_total := ?_
    empty_chosen := fun p hp => h.empty_chosen _ (mem_map_equiv.mp hp)
    empty_edge := fun p hp i => h.empty_edge _ (mem_map_equiv.mp hp) (σ.symm i)
    occupancy := fun p => h.occupancy (π.symm p)
    mixed_chosen := fun p hp => h.mixed_chosen _ ((hmix p).mp hp)
    mixed_joint := fun p hp => h.mixed_joint _ ((hmix p).mp hp)
    balance := ?_
    overlap := fun p i => by
      simpa only [Flow.reindex, hflip] using h.overlap (π.symm p) (σ.symm i) }
  · change (∑ p, ∑ i, F.edge (π.symm p) (σ.symm i)) = 172
    simp_rw [sum_dirs]
    exact (sum_words (fun p => ∑ i, F.edge p i)).trans h.edge_total
  · intro p
    simp only [Flow.reindex, hflip]
    rw [sum_dirs (fun i => F.edge (π.symm p) i),
      sum_dirs (fun i => F.edge (maskFlip (π.symm p) i) i)]
    exact h.balance (π.symm p)

open Classical in
private theorem overlap (S : Finset (Q 9)) (b : Bool) (e : Fin 5 ↪ Fin 9)
    (g : Fin 4 ↪ Fin 9) (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (p : Q 4) (i : Fin 4) :
    (bank S g b p).card + (bank S g (!b) (flip p i)).card ≤
      16 + transverseEdgeCount S g b p i := by
  let X := bank S g b p
  let Y := bank S g (!b) (flip p i)
  let f (x : Q 9) := flip x (g i)
  have hf : Function.Involutive f := fun x => BalancedCriticalSpectrum.flip_flip x (g i)
  have hX : X ⊆ bank univ g b p := fun _ hx =>
    mem_bank.mpr ⟨mem_univ _, (mem_bank.mp hx).2⟩
  have hY : Y.image f ⊆ bank univ g b p := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hy' : y ∈ bank univ g (!b) (flip p i) :=
      mem_bank.mpr ⟨mem_univ _, (mem_bank.mp hy).2⟩
    simpa only [f, Bool.not_not, BalancedCriticalSpectrum.flip_flip] using flip_mem_bank (i := i) hy' (mem_univ _)
  have hinter : (X ∩ Y.image f).card = transverseEdgeCount S g b p i := by
    rw [transverseEdgeCount_eq_card_filter]
    congr 1
    ext x
    simp only [mem_inter, mem_filter]
    refine and_congr_right fun hx => ⟨?_, fun hy => mem_image.mpr ⟨f x, flip_mem_bank hx hy, hf x⟩⟩
    intro hxImg
    obtain ⟨y, hyY, hfxy⟩ := mem_image.mp hxImg
    rw [← hfxy]
    change f (f y) ∈ S
    rw [hf y]
    exact (mem_bank.mp hyY).1
  obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
  have h16 : (bank univ g b p).card = 16 := by
    rw [bank_eq_parityBank univ g e hcover b p hz]
    exact five_axis_parity_fibre_card e z b
  have hcup := (card_le_card (union_subset hX hY)).trans h16.le
  change X.card + Y.card ≤ _
  rw [← card_image_of_injective Y hf.injective, ← card_union_add_card_inter, hinter]
  omega

open Classical in
/-- Every geometric candidate gives a constrained flow on the transverse cube. -/
theorem feasible_of_geometry {C D : Finset (Q 9)} (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9)
    (hcover : ∀ j, j ∉ univ.map e ↔ ∃ i, g i = j)
    (hsep : ∀ x ∈ C, ∀ y ∈ D, 2 ≤ hammingDist x y)
    (hinside : ∀ T ∈ minimumDisplacements C D b 2, ¬T ⊆ univ.map e)
    (hc : IsBalanced C) (hd : IsBalanced D)
    (hrC : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hrD : ((hypercube 9).induce (D : Set (Q 9))).IsRegularOfDegree 3)
    (hbal : IsBalanced (C ∪ D))
    (hreg : ((hypercube 9).induce ((C ∪ D : Finset (Q 9)) : Set (Q 9))).IsRegularOfDegree 3)
    (hsize : (C ∪ D).card = 258)
    (P E : Finset Mask)
    (hE : ∀ p ∈ E, bank (C ∪ D) g b (cubeMask p) = ∅)
    (hM : ∀ p ∈ mixed P E,
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty) :
    Feasible
      ⟨fun p => (bank (C ∪ D) g b (cubeMask p)).card,
       fun p => (bank (C ∪ D) g (!b) (cubeMask p)).card,
       fun p i => transverseEdgeCount (C ∪ D) g b (cubeMask p) i⟩ P E := by
  let U := C ∪ D
  let F : Flow := ⟨fun p => (bank U g b (cubeMask p)).card,
    fun p => (bank U g (!b) (cubeMask p)).card,
    fun p i => transverseEdgeCount U g b (cubeMask p) i⟩
  change U.card = 258 at hsize
  change Feasible F P E
  have hdeg := fun x hx => regular_directions U hreg (x := x) hx
  have hC := fun x hx => regular_directions C hrC (x := x) hx
  have hD := fun x hx => regular_directions D hrD (x := x) hx
  have hocc (p : Mask) : F.chosen p + F.opposite p ≤ 17 :=
    fibre_capacity U b e g hcover hbal (fun x hx => (hdeg x hx).le) (cubeMask p)
  refine {
    chosen_total := ?_
    edge_total := ?_
    empty_chosen := fun p hp => by change (bank U g b (cubeMask p)).card = 0; rw [hE p hp, card_empty]
    empty_edge := ?_
    occupancy := hocc
    mixed_chosen := ?_
    mixed_joint := ?_
    balance := ?_
    overlap := ?_ }
  · change (∑ p : Mask, (bank U g b (cubeMask p)).card) = 129
    rw [Equiv.sum_comp cubeMask (fun q => (bank U g b q).card), sum_bank]
    have h := parity_filter_card U b hreg
    omega
  · have hcol (i : Fin 4) : (∑ p : Mask, F.edge p i) = 43 := by
      change (∑ p : Mask, transverseEdgeCount U g b (cubeMask p) i) = 43
      rw [Equiv.sum_comp cubeMask (fun p => transverseEdgeCount U g b p i),
        sum_transverseEdgeCount_eq_directionEdges]
      have h := direction_edge_count (d := 3) U hreg hbal (g i)
      omega
    rw [sum_comm]
    simp [hcol]
  · intro p hp i
    have h := transverseEdgeCount_le_source U g b (cubeMask p) i
    rw [hE p hp, card_empty] at h
    exact Nat.eq_zero_of_le_zero h
  · intro p hp
    let q := cubeMask p
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) q
    obtain ⟨hCp, hDp⟩ := hM p hp
    have hu : bank U g b q = bank C g b q ∪ bank D g b q := by
      ext x
      simp only [U, mem_bank, mem_union]
      tauto
    rw [bank_eq_parityBank C g e hcover b q hz] at hCp
    rw [bank_eq_parityBank D g e hcover b q hz] at hDp
    have h := Q9InactiveContactFibre.mixed_five_axis_fibre_capacity b z e hsep hinside hCp hDp
    change (Q9FibreTransverseDegree.parityBank C (univ.map e) z b).card +
      (Q9FibreTransverseDegree.parityBank D (univ.map e) z b).card ≤ 6 at h
    rw [← bank_eq_parityBank C g e hcover b q hz, ← bank_eq_parityBank D g e hcover b q hz] at h
    change (bank U g b q).card ≤ 6
    rw [hu]
    exact (card_union_le _ _).trans h
  · intro p hp
    exact mixed_bank_joint_le_twenty_one b g e hcover hsep hinside hc hd hC hD
      (cubeMask p) (hM p hp).1 (hM p hp).2 (hocc p)
  · intro p
    simpa only [F, decode_flip] using cubic_bank_incidence_balance U hdeg g e hcover b (cubeMask p)
  · intro p i
    simpa only [F, decode_flip] using overlap U b e g hcover (cubeMask p) i

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EmptyBankFlow
