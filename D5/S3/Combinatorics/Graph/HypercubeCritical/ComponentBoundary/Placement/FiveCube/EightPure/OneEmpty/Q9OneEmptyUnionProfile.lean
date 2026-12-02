/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/EightPure/OneEmpty/Q9OneEmptyUnionProfile
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite incidence bound for the transverse eight-pure fibre exclusion. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.EightPure.TwoEmpty.Q9EmptyBankFlow

/-! Retain within-fibre incidences and the four separate transverse budgets. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyUnionProfile

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced flip directionEdges direction_edge_count)
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9MonochromaticProfiles (Mask cubeMask maskFlip)
open Q9EmptyBankFlow (Flow Feasible mixed)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseEdgeProfile
open Q9InactiveContactFibre (freeEdges)
open Q9UniqueEdgeSupplies (cubic_fibre_totals)
open private decode_flip from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
open private sum_bank from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightMonochromaticPure
open private free_penalty_of_opposite_neighbour joint_le_twenty_nine_of_free_penalty parity_filter_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private five_axis_parity_fibre_card from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ExposedFibreEdgeCapacity

structure Profile extends Flow where
  free : Mask → ℕ

/-- The whole support's direction-resolved profile. Exposure records an
adjacent mixed bank, so the six-edge loss applies to its one pure colour. -/
structure Admissible (K : Profile) (P E : Finset Mask) extends Feasible K.toFlow P E : Prop where
  pure_nonzero : ∀ p ∈ P, 1 ≤ K.chosen p
  chosen_cap : ∀ p, K.chosen p ≤ 16
  opposite_cap : ∀ p, K.opposite p ≤ 16
  opposite_total : (∑ p, K.opposite p) = 129
  free_total : (∑ p, K.free p) = 215
  direction_total : ∀ i, (∑ p, K.edge p i) = 43
  chosen_degree : ∀ p, K.free p + (∑ i, K.edge p i) = 3 * K.chosen p
  opposite_degree : ∀ p, K.free p + (∑ i, K.edge (maskFlip p i) i) = 3 * K.opposite p
  source : ∀ p i, K.edge p i ≤ K.chosen p
  target : ∀ p i, K.edge p i ≤ K.opposite (maskFlip p i)
  mixed_chosen_pos : ∀ p ∈ mixed P E, 2 ≤ K.chosen p
  exposed_score : ∀ p ∈ P, (∃ i, maskFlip p i ∈ mixed P E) →
    K.free p + 5 * K.chosen p ≤ 74
  exposed_joint : ∀ p ∈ P, (∃ i, maskFlip p i ∈ mixed P E) →
    2 * K.chosen p + K.opposite p ≤ 29

def Profile.reindex (K : Profile) (π : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4)) : Profile where
  toFlow := K.toFlow.reindex π σ
  free p := K.free (π.symm p)

/-- The direction-resolved profile transports along the same cube action. -/
theorem Admissible.reindex {K : Profile} {P E : Finset Mask} (h : Admissible K P E)
    (π : Mask ≃ Mask) (σ : Equiv.Perm (Fin 4))
    (hπ : ∀ p i, π (maskFlip p i) = maskFlip (π p) (σ i)) :
    Admissible (K.reindex π σ) (P.map π.toEmbedding) (E.map π.toEmbedding) := by
  have hflip (p : Mask) (i : Fin 4) :
      π.symm (maskFlip p i) = maskFlip (π.symm p) (σ.symm i) := by
    apply π.injective
    rw [π.apply_symm_apply, hπ, π.apply_symm_apply, σ.apply_symm_apply]
  have hmix (p : Mask) :
      p ∈ mixed (P.map π.toEmbedding) (E.map π.toEmbedding) ↔
        π.symm p ∈ mixed P E := by
    simp only [mixed, mem_sdiff, mem_univ, true_and, mem_union, mem_map_equiv]
  have hex (p : Mask) (h : ∃ i, maskFlip p i ∈ mixed (P.map π.toEmbedding) (E.map π.toEmbedding)) :
      ∃ i, maskFlip (π.symm p) i ∈ mixed P E := by
    obtain ⟨i, hi⟩ := h
    exact ⟨σ.symm i, hflip p i ▸ (hmix _).mp hi⟩
  have sum_words (f : Mask → ℕ) : (∑ p, f (π.symm p)) = ∑ p, f p :=
    Equiv.sum_comp π.symm f
  have sum_axes (f : Fin 4 → ℕ) : (∑ i, f (σ.symm i)) = ∑ i, f i :=
    Equiv.sum_comp σ.symm f
  refine {
    toFeasible := h.toFeasible.reindex π σ hπ
    pure_nonzero := fun p hp => h.pure_nonzero _ (mem_map_equiv.mp hp)
    chosen_cap := fun p => h.chosen_cap (π.symm p)
    opposite_cap := fun p => h.opposite_cap (π.symm p)
    opposite_total := (sum_words K.opposite).trans h.opposite_total
    free_total := (sum_words K.free).trans h.free_total
    direction_total := fun i =>
      (sum_words (fun p => K.edge p (σ.symm i))).trans (h.direction_total (σ.symm i))
    chosen_degree := ?_
    opposite_degree := ?_
    source := fun p i => h.source (π.symm p) (σ.symm i)
    target := ?_
    mixed_chosen_pos := fun p hp => h.mixed_chosen_pos _ ((hmix p).mp hp)
    exposed_score := fun p hp hi => h.exposed_score _ (mem_map_equiv.mp hp) (hex p hi)
    exposed_joint := fun p hp hi => h.exposed_joint _ (mem_map_equiv.mp hp) (hex p hi) }
  · intro p
    change K.free (π.symm p) + (∑ i, K.edge (π.symm p) (σ.symm i)) =
      3 * K.chosen (π.symm p)
    rw [sum_axes]
    exact h.chosen_degree (π.symm p)
  · intro p
    simp only [Profile.reindex, Flow.reindex, hflip]
    rw [sum_axes (fun i => K.edge (maskFlip (π.symm p) i) i)]
    exact h.opposite_degree (π.symm p)
  · intro p i
    simpa only [Profile.reindex, Flow.reindex, hflip] using h.target (π.symm p) (σ.symm i)

noncomputable def profile (S : Finset (Q 9)) (b : Bool)
    (e : Fin 5 ↪ Fin 9) (g : Fin 4 ↪ Fin 9) : Profile where
  chosen p := (bank S g b (cubeMask p)).card
  opposite p := (bank S g (!b) (cubeMask p)).card
  edge p i := transverseEdgeCount S g b (cubeMask p) i
  free p := (freeEdges S (bank S g b (cubeMask p)) (univ.map e)).card

open Classical in
theorem of_geometry {C D : Finset (Q 9)} (b : Bool)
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
    {j k : Fin 9} (hj : j ∈ univ.map e) (hk : k ∈ univ.map e) (hjk : j ≠ k)
    (hmissing : ∀ i ∉ univ.map e,
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements C D b 2)
    (P E : Finset Mask)
    (hP : ∀ p ∈ P,
      (bank C g b (cubeMask p)).Nonempty ∧ bank D g b (cubeMask p) = ∅ ∨
      bank C g b (cubeMask p) = ∅ ∧ (bank D g b (cubeMask p)).Nonempty)
    (hE : ∀ p ∈ E, bank (C ∪ D) g b (cubeMask p) = ∅)
    (hM : ∀ p ∈ mixed P E,
      (bank C g b (cubeMask p)).Nonempty ∧ (bank D g b (cubeMask p)).Nonempty) :
    Admissible (profile (C ∪ D) b e g) P E := by
  let U := C ∪ D
  let K := profile U b e g
  change U.card = 258 at hsize
  change Admissible K P E
  have hdeg (x : Q 9) (hx : x ∈ U) := regular_directions U hreg (x := x) hx
  have hC (x : Q 9) (hx : x ∈ C) := regular_directions C hrC (x := x) hx
  have hD (x : Q 9) (hx : x ∈ D) := regular_directions D hrD (x := x) hx
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) :
      2 ≤ hammingDist x y := hammingDist_comm y x ▸ hsep y hy x hx
  have hCD : Disjoint C D := disjoint_left.mpr fun x hx hy => by
    have h := hsep x hx x hy
    simp at h
  have hBank (t : Bool) (p : Q 4) : bank U g t p = bank C g t p ∪ bank D g t p := by
    ext x
    simp only [U, mem_bank, mem_union]
    tauto
  have hBankSize (t : Bool) (p : Q 4) :
      (bank U g t p).card = (bank C g t p).card + (bank D g t p).card := by
    rw [hBank, card_union_of_disjoint]
    exact disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp hCD (mem_bank.mp hx).1 (mem_bank.mp hy).1
  have hcap (t : Bool) (p : Q 4) : (bank U g t p).card ≤ 16 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hsub : bank U g t p ⊆ bank univ g t p := fun _ hx =>
      mem_bank.mpr ⟨mem_univ _, (mem_bank.mp hx).2⟩
    have h16 : (bank univ g t p).card = 16 := by
      rw [bank_eq_parityBank univ g e hcover t p hz]
      exact five_axis_parity_fibre_card e z t
    exact (card_le_card hsub).trans h16.le
  have ht := Q9EmptyBankFlow.feasible_of_geometry b e g hcover hsep hinside hc hd hrC hrD
    hbal hreg hsize P E hE hM
  have hTotals := cubic_fibre_totals U b g e hcover hbal hdeg hreg (parity_filter_card U b hreg)
  have hDirection (i : Fin 9) : directionEdges U i = 43 := by
    have h := direction_edge_count (d := 3) U hreg hbal i
    omega
  have hdegree (p : Mask) : K.free p + (∑ i, K.edge p i) = 3 * K.chosen p :=
    (Nat.add_comm _ _).trans
      (sum_transverseEdgeCount_add_freeEdges U hdeg g e hcover b (cubeMask p))
  have hFreeBank {S T : Finset (Q 9)}
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y) (p : Q 4) :
      freeEdges (S ∪ T) (bank S g b p) (univ.map e) =
        freeEdges S (bank S g b p) (univ.map e) := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union]
    refine and_congr_right fun hv => or_iff_left ?_
    intro hy
    have h := hST v.1 (mem_bank.mp hv.1).1 _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hpen (p : Mask) (hp : p ∈ P) (i : Fin 4) (hi : maskFlip p i ∈ mixed P E) :
      K.free p + 6 ≤ 5 * (16 - K.chosen p) := by
    obtain ⟨hCq, hDq⟩ := hM (maskFlip p i) hi
    rw [decode_flip] at hCq hDq
    let q := cubeMask p
    change (freeEdges U (bank U g b q) (univ.map e)).card + 6 ≤ 5 * (16 - (bank U g b q).card)
    rcases hP p hp with ⟨hCn, hD0⟩ | ⟨hC0, hDn⟩
    · rw [hBank, hD0, union_empty, show U = C ∪ D from rfl, hFreeBank hsep]
      have hmissing' : ∀ l ∉ univ.map e,
          ({l, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
          ({l, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
        intro l hl
        simpa only [minimumDisplacements_swap_two D C b] using hmissing l hl
      exact free_penalty_of_opposite_neighbour b g e hcover hsep' hc
        (fun x hx => (hC x hx).le) hj hk hjk hmissing' q i hDq
    · rw [hBank, hC0, empty_union, show U = D ∪ C from union_comm C D, hFreeBank hsep']
      exact free_penalty_of_opposite_neighbour b g e hcover hsep hd
        (fun x hx => (hD x hx).le) hj hk hjk hmissing q i hCq
  refine {
    toFeasible := ht
    pure_nonzero := ?_
    chosen_cap := fun p => hcap b (cubeMask p)
    opposite_cap := fun p => hcap (!b) (cubeMask p)
    opposite_total := ?_
    free_total := ?_
    direction_total := ?_
    chosen_degree := hdegree
    opposite_degree := ?_
    source := fun p i => transverseEdgeCount_le_source U g b (cubeMask p) i
    target := ?_
    mixed_chosen_pos := ?_
    exposed_score := ?_
    exposed_joint := ?_ }
  · intro p hp
    change 1 ≤ (bank U g b (cubeMask p)).card
    rw [hBankSize]
    rcases hP p hp with h | h
    · have h' := card_pos.mpr h.1
      omega
    · have h' := card_pos.mpr h.2
      omega
  · change (∑ p : Mask, (bank U g (!b) (cubeMask p)).card) = 129
    rw [Equiv.sum_comp cubeMask (fun p => (bank U g (!b) p).card), sum_bank]
    have h := parity_filter_card U (!b) hreg
    omega
  · change (∑ p : Mask, (freeEdges U (bank U g b (cubeMask p)) (univ.map e)).card) = 215
    rw [Equiv.sum_comp cubeMask (fun p => (freeEdges U (bank U g b p) (univ.map e)).card)]
    exact hTotals.2.trans (by rw [hDirection])
  · intro i
    change (∑ p : Mask, transverseEdgeCount U g b (cubeMask p) i) = 43
    rw [Equiv.sum_comp cubeMask (fun p => transverseEdgeCount U g b p i),
      sum_transverseEdgeCount_eq_directionEdges, hDirection]
  · intro p
    have hb := ht.balance p
    have hd := hdegree p
    change (∑ i, K.edge p i) + 3 * K.opposite p =
      (∑ i, K.edge (maskFlip p i) i) + 3 * K.chosen p at hb
    omega
  · intro p i
    simpa only [K, profile, decode_flip] using transverseEdgeCount_le_target U g b (cubeMask p) i
  · intro p hp
    change 2 ≤ (bank U g b (cubeMask p)).card
    rw [hBankSize]
    have ha := card_pos.mpr (hM p hp).1
    have hb := card_pos.mpr (hM p hp).2
    omega
  · rintro p hp ⟨i, hi⟩
    have h := hpen p hp i hi
    have hc : K.chosen p ≤ 16 := hcap b (cubeMask p)
    omega
  · rintro p hp ⟨i, hi⟩
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) (cubeMask p)
    have h := hpen p hp i hi
    change (freeEdges U (bank U g b (cubeMask p)) (univ.map e)).card + 6 ≤
      5 * (16 - (bank U g b (cubeMask p)).card) at h
    rw [bank_eq_parityBank U g e hcover b _ hz] at h
    change 2 * (bank U g b (cubeMask p)).card + (bank U g (!b) (cubeMask p)).card ≤ 29
    rw [bank_eq_parityBank U g e hcover b _ hz, bank_eq_parityBank U g e hcover (!b) _ hz]
    exact joint_le_twenty_nine_of_free_penalty U e z b hbal (fun x hx => (hdeg x hx).le) h

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9OneEmptyUnionProfile
