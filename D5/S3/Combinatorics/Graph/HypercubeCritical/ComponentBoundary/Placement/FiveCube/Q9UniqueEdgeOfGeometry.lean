/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q9UniqueEdgeOfGeometry
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual eight-pure contact geometry excludes a unique bichromatic pure edge. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeExclusion
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9UniqueEdgeSupplies
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

/-! Realize the closed-star and free-edge budget in the two cubic components. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges

open Finset
open scoped BigOperators
open BalancedCriticalSpectrum (Q IsBalanced directionEdges direction_edge_count)
local notation "flip" => BalancedCriticalSpectrum.flip
open BalancedCubeComponentBoundary (directions mem_directions regular_directions)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open Q9IsotropicHuang (parity)
open Q9InactiveContactFibre (freeEdges mixed_five_axis_fibre_capacity)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9TransverseEdgeProfile (bank mem_bank bank_eq_parityBank sum_transverseEdgeCount_add_freeEdges)
open Q9UniqueEdgeDeficit (weight jointCap)
open Q9UniqueEdgeSupplies
open private minimumDisplacements_swap_two from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCenter
open private balanced_union from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9WeightedBoundaryGram
open private parity_filter_card free_penalty_of_opposite_neighbour mixed_bank_joint_le_twenty_one
  joint_le_twenty_nine_of_free_penalty joint_le_thirty_of_interior from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9EightPureOppositeEdges

set_option maxHeartbeats 1000000 in
open Classical in
/-- In the eight-pure, eight-mixed contact geometry there is no unique pure
edge joining opposite colours. -/
theorem unique_opposite_edge_false {C D : Finset (Q 9)} (b : Bool)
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
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    {u v : Q 4} (edge : UniqueOppositeEdge P colour u v) : False := by
  have hC := fun x hx => regular_directions C hrC (x := x) hx
  have hD := fun x hx => regular_directions D hrD (x := x) hx
  let U := C ∪ D
  let A := univ.map e
  let n (p : Q 4) := (bank U g b p).card
  let m (p : Q 4) := (bank U g (!b) p).card
  let J (p : Q 4) := 2 * n p + m p
  have hsep' (x : Q 9) (hx : x ∈ D) (y : Q 9) (hy : y ∈ C) : 2 ≤ hammingDist x y := by
    rw [hammingDist_comm]
    exact hsep y hy x hx
  have hmissing' (i : Fin 9) (hi : i ∉ A) :
      ({i, j} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 ∧
      ({i, k} : Finset (Fin 9)) ∉ minimumDisplacements D C b 2 := by
    rw [minimumDisplacements_swap_two D C b]
    exact hmissing i hi
  have hNoFlip (S T : Finset (Q 9))
      (hST : ∀ x ∈ S, ∀ y ∈ T, 2 ≤ hammingDist x y) (x : Q 9) (i : Fin 9)
      (hx : x ∈ S) : BalancedCriticalSpectrum.flip x i ∉ T := by
    intro hy
    have h := hST x hx _ hy
    rw [BalancedCriticalSpectrum.flip_adj] at h
    omega
  have hdU (x : Q 9) (hx : x ∈ U) : (directions U x).card = 3 := by
    rcases mem_union.mp hx with h | h
    · have he : directions U x = directions C x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_left (hNoFlip C D hsep x i h)
      rw [he, hC x h]
    · have he : directions U x = directions D x := by
        ext i
        simp only [mem_directions, U, mem_union]
        exact or_iff_right (hNoFlip D C hsep' x i h)
      rw [he, hD x h]
  have hCD : Disjoint C D := disjoint_left.mpr fun x hxc hxd => by
    have h := hsep x hxc x hxd
    simp at h
  have hSum (t : Bool) : (∑ p : Q 4, (bank U g t p).card) = 129 := by
    have hbank : (U.filter fun x => parity x = t).card =
        ∑ p : Q 4, (bank U g t p).card :=
      card_eq_sum_card_fiberwise (f := fun x : Q 9 => x ∘ g)
        (s := U.filter fun x => parity x = t) (t := (univ : Finset (Q 4)))
        (fun _ _ => mem_univ _)
    rw [← hbank]
    have ha := parity_filter_card C t hrC
    have hb := parity_filter_card D t hrD
    have hdis : Disjoint (C.filter fun x => parity x = t) (D.filter fun x => parity x = t) :=
      disjoint_left.mpr fun x hx hy =>
        disjoint_left.mp hCD (mem_filter.mp hx).1 (mem_filter.mp hy).1
    change ((C ∪ D).filter fun x => parity x = t).card = 129
    rw [filter_union, card_union_of_disjoint hdis]
    omega
  have hTotal : (∑ p : Q 4, J p) = 387 := by
    simp only [J, n, m, sum_add_distrib, ← mul_sum, hSum]
    decide
  have hbU : IsBalanced U := balanced_union hCD (fun x hxc y hyd h => by
    change hammingDist x y = 1 at h
    have := hsep x hxc y hyd
    omega) hc hd
  have h17 (p : Q 4) : n p + m p ≤ 17 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    simp only [n, m, bank_eq_parityBank U g e hcover _ p hz]
    exact _root_.FiveCubeBalancedFibreCapacity.parity_banks_card_add_le_seventeen
      U A (by simp [A]) z b hbU (fun x hx => (hdU x hx).le)
  have hMixedJ (p : Q 4) (hp : p ∉ P) : J p ≤ 21 :=
    mixed_bank_joint_le_twenty_one b g e hcover hsep hinside hc hd hC hD p
      (hmixed p hp).1 (hmixed p hp).2 (h17 p)
  have hBU (p : Q 4) : bank U g b p = bank C g b p ∪ bank D g b p := by
    ext x
    simp only [mem_bank, U, mem_union]
    constructor
    · rintro ⟨hC | hD, hpar, hproj⟩
      · exact Or.inl ⟨hC, hpar, hproj⟩
      · exact Or.inr ⟨hD, hpar, hproj⟩
    · rintro (⟨hC, hpar, hproj⟩ | ⟨hD, hpar, hproj⟩)
      · exact ⟨Or.inl hC, hpar, hproj⟩
      · exact ⟨Or.inr hD, hpar, hproj⟩
  have hpC (p : Q 4) (hp : p ∈ P) (h : colour p = false) : bank U g b p = bank C g b p := by
    rw [hBU, show bank D g b p = ∅ by simpa [h] using hpure p hp, union_empty]
  have hpD (p : Q 4) (hp : p ∈ P) (h : colour p = true) : bank U g b p = bank D g b p := by
    rw [hBU, show bank C g b p = ∅ by simpa [h] using hpure p hp, empty_union]
  have hFreeC (p : Q 4) : freeEdges U (bank C g b p) A = freeEdges C (bank C g b p) A := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
    exact and_congr_right fun hv => or_iff_left (hNoFlip C D hsep _ _ (mem_bank.mp hv.1).1)
  have hFreeD (p : Q 4) : freeEdges U (bank D g b p) A = freeEdges D (bank D g b p) A := by
    ext v
    simp only [freeEdges, product_eq_sprod, mem_filter, mem_product, mem_union, U]
    exact and_congr_right fun hv => or_iff_right (hNoFlip D C hsep' _ _ (mem_bank.mp hv.1).1)
  have hExposed (p : Q 4) (hp : p ∈ P) (hi : p ∉ interiors P) : J p ≤ 29 := by
    have h : ¬ ∀ i : Fin 4, BalancedCriticalSpectrum.flip p i ∈ P :=
      fun h => hi (mem_filter.mpr ⟨hp, h⟩)
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    have hbound : (freeEdges U (bank U g b p) A).card + 6 ≤ 5 * (16 - n p) := by
      unfold n
      cases hpC' : colour p
      · rw [hpC p hp hpC', hFreeC]
        exact free_penalty_of_opposite_neighbour b g e hcover hsep' hc
          (fun x hx => (hC x hx).le) hj hk hjk hmissing' p i (hmixed _ hi).2
      · rw [hpD p hp hpC', hFreeD]
        exact free_penalty_of_opposite_neighbour b g e hcover hsep hd
          (fun x hx => (hD x hx).le) hj hk hjk hmissing p i (hmixed _ hi).1
    rw [show n p = (bank U g b p).card from rfl, bank_eq_parityBank U g e hcover b p hz] at hbound
    have hJ := joint_le_twenty_nine_of_free_penalty U e z b hbU
      (fun x hx => (hdU x hx).le) hbound
    simpa only [J, n, m, bank_eq_parityBank U g e hcover _ p hz] using hJ
  have hInterior (r : Q 4) (hr : r ∈ interiors P) : J r ≤ 30 :=
    joint_le_thirty_of_interior U g e b hcover hbU hdU P hP r hr hTotal hMixedJ

  have hSwapInside : ∀ T ∈ minimumDisplacements D C b 2, ¬ T ⊆ A := by
    rw [minimumDisplacements_swap_two D C b]
    exact hinside
  let S (s : Bool) := if s then D else C
  let chosen (s : Bool) (p : Q 4) := (bank (S s) g b p).card
  let opposite (s : Bool) (p : Q 4) := (bank (S s) g (!b) p).card
  let F (s : Bool) (p : Q 4) := (freeEdges (S s) (bank (S s) g b p) A).card
  let d (s : Bool) := directionEdges (S s) 0
  have hBankAdd (t : Bool) (p : Q 4) :
      (bank U g t p).card = (bank C g t p).card + (bank D g t p).card := by
    have hb : bank U g t p = bank C g t p ∪ bank D g t p := by
      unfold bank
      simp only [U, filter_union]
    rw [hb, card_union_of_disjoint]
    exact disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp hCD (mem_bank.mp hx).1 (mem_bank.mp hy).1
  have hnAdd (p : Q 4) : chosen false p + chosen true p = n p := (hBankAdd _ _).symm
  have hmAdd (p : Q 4) : opposite false p + opposite true p = m p := (hBankAdd _ _).symm
  have hPureChoice (p : Q 4) (hp : p ∈ P) : chosen (!colour p) p = 0 := by
    have h := hpure p hp
    cases hcp : colour p <;> simp only [hcp, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, chosen, S] at h ⊢ <;> rw [h, card_empty]
  have hBound : n u + n v ≤ 13 := opposite_edge_chosen_le_thirteen b g e hcover hsep hinside
    hc hd hrC hrD hj hk hjk hmissing P hP colour hpure hmixed hsize
    edge.left_mem edge.right_mem edge.adj edge.opposite
  have hCap (p : Q 4) : weight n m p ≤ jointCap P (interiors P) p := by
    by_cases hp : p ∈ P
    · by_cases hi : p ∈ interiors P
      · simpa only [weight, jointCap, if_pos hp, if_pos hi] using hInterior p hi
      · simpa only [weight, jointCap, if_pos hp, if_neg hi, Nat.add_zero] using hExposed p hp hi
    · simpa only [weight, jointCap, if_neg hp] using hMixedJ p hp
  have hCut (p : Q 4) : 3 * n p + m p + (∑ i : Fin 4, n (flip p i)) ≤
      64 + ∑ i : Fin 4, m (flip p i) := closed_star_filtering U b g e hcover hdU p
  have hMixed (p : Q 4) (hp : p ∉ P) : n p ≤ 6 := by
    obtain ⟨z, hz⟩ := g.injective.surjective_comp_right' (fun _ : Fin 9 => false) p
    obtain ⟨hCp, hDp⟩ := hmixed p hp
    rw [← hnAdd, show chosen false p = (bank C g b p).card from rfl,
      show chosen true p = (bank D g b p).card from rfl]
    rw [bank_eq_parityBank C g e hcover b p hz] at hCp ⊢
    rw [bank_eq_parityBank D g e hcover b p hz] at hDp ⊢
    exact mixed_five_axis_fibre_capacity b z e hsep hinside hCp hDp
  have hShape (p : Q 4) (hp : p ∉ P) (h6 : n p = 6) :
      chosen false p = 5 ∨ chosen true p = 5 := by
    have h := five_one_of_chosen_six b g e hcover hsep hinside p
      (hmixed p hp).1 (hmixed p hp).2 ((hnAdd p).trans h6)
    exact h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  have hCross (s : Bool) (p : Q 4) (i : Fin 4) :
      chosen s p + opposite (!s) (flip p i) ≤ 16 := by
    cases s
    · exact Q9OppositeReceiverCapacity.transverse_disjoint_capacity C D g e hcover b p i hsep
    · exact Q9OppositeReceiverCapacity.transverse_disjoint_capacity D C g e hcover b p i hsep'
  have hExpose (s : Bool) (p : Q 4) (i : Fin 4) (hp : p ∉ P) (hq : flip p i ∈ P)
      (hqColour : colour (flip p i) = !s) (hFive : chosen s p = 5) : n (flip p i) ≤ 8 := by
    have hi := (hcover (g i)).mpr ⟨i, rfl⟩
    cases s
    · rw [show n (flip p i) = (bank U g b (flip p i)).card from rfl, hpD _ hq hqColour]
      exact opposing_neighbour_le_eight b g e hcover hsep hinside hd (fun x hx => (hD x hx).le)
        p i hj hk hjk (hmissing _ hi).1 (hmissing _ hi).2 hFive (hmixed p hp).2
    · rw [show n (flip p i) = (bank U g b (flip p i)).card from rfl, hpC _ hq hqColour]
      exact opposing_neighbour_le_eight b g e hcover hsep' hSwapInside hc (fun x hx => (hC x hx).le)
        p i hj hk hjk (hmissing' _ hi).1 (hmissing' _ hi).2 hFive (hmixed p hp).1
  have hFree (s : Bool) (p : Q 4) : F s p ≤ 3 * chosen s p := by
    have hreg (x : Q 9) (hx : x ∈ S s) : (directions (S s) x).card = 3 := by
      cases s
      · exact hC x hx
      · exact hD x hx
    have h := sum_transverseEdgeCount_add_freeEdges (S s) hreg g e hcover b p
    change _ + F s p = 3 * chosen s p at h
    omega
  have hFive (s : Bool) (p : Q 4) (hp : p ∉ P) (h5 : chosen s p = 5) : F s p ≤ 12 := by
    cases s
    · exact free_le_twelve b g e hcover hsep' hSwapInside hc (fun x hx => (hC x hx).le)
        p (hmixed p hp).2 h5
    · exact free_le_twelve b g e hcover hsep hinside hd (fun x hx => (hD x hx).le)
        p (hmixed p hp).1 h5
  have hExposedFree (p : Q 4) (hp : p ∈ P) (hi : p ∉ interiors P) :
      F (colour p) p + 5 * n p ≤ 74 := by
    have hf : ¬ ∀ i : Fin 4, flip p i ∈ P := fun h => hi (mem_filter.mpr ⟨hp,h⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hf
    cases hcp : colour p
    · have h := free_penalty_of_opposite_neighbour b g e hcover hsep' hc
        (fun x hx => (hC x hx).le) hj hk hjk hmissing' p i (hmixed _ hi).2
      rw [← congrArg Finset.card (hpC p hp hcp)] at h
      change F false p + 6 ≤ 5 * (16 - n p) at h
      have hn16 : n p ≤ 16 := by have := h17 p; have := hExposed p hp (by assumption); omega
      omega
    · have h := free_penalty_of_opposite_neighbour b g e hcover hsep hd
        (fun x hx => (hD x hx).le) hj hk hjk hmissing p i (hmixed _ hi).1
      rw [← congrArg Finset.card (hpD p hp hcp)] at h
      change F true p + 6 ≤ 5 * (16 - n p) at h
      have hn16 : n p ≤ 16 := by have := h17 p; have := hExposed p hp (by assumption); omega
      omega
  have hTotals (s : Bool) :
      (∑ p, chosen s p) = 3 * d s ∧ (∑ p, F s p) = 5 * d s := by
    cases s
    · exact cubic_fibre_totals C b g e hcover hc hC hrC (parity_filter_card C b hrC)
    · exact cubic_fibre_totals D b g e hcover hd hD hrD (parity_filter_card D b hrD)
  have hsizeU : U.card = 258 := by rw [show U = C ∪ D from rfl, card_union_of_disjoint hCD, hsize]
  have hMixSome : ∃ p : Q 4, p ∉ P := by
    by_contra! h
    have he : P = univ := eq_univ_of_forall h
    rw [he, card_univ] at hP
    exact (by decide : Fintype.card (Q 4) ≠ 8) hP
  obtain ⟨r, hr⟩ := hMixSome
  obtain ⟨x, hx⟩ := (hmixed r hr).1
  obtain ⟨y, hy⟩ := (hmixed r hr).2
  have hOrder (s : Bool) : 11 ≤ d s := by
    cases s
    · exact direction_ge_eleven hsep ⟨x,(mem_bank.mp hx).1⟩ hc hrC hsizeU
        (fun p hp => (hdU p hp).le)
    · exact direction_ge_eleven hsep' ⟨y,(mem_bank.mp hy).1⟩ hd hrD
        (by rw [union_comm]; exact hsizeU)
        (fun p hp => by
          change p ∈ D ∪ C at hp
          change (directions (D ∪ C) p).card ≤ 3
          rw [union_comm D C]
          exact (hdU p (by simpa only [union_comm D C] using hp)).le)
  have hDir : d false + d true = 43 := by
    change directionEdges C 0 + directionEdges D 0 = 43
    have hCc := direction_edge_count (d := 3) C hrC hc 0
    have hDc := direction_edge_count (d := 3) D hrD hd 0
    omega
  refine unique_opposite_edge_false_of_counts hP edge chosen opposite F d hPureChoice ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ hCross ?_ hFree hFive ?_ (fun s => (hTotals s).1) (fun s => (hTotals s).2) hOrder hDir
  · simpa only [hnAdd] using hBound
  · simpa only [hnAdd, n] using hSum b
  · simpa only [hmAdd, m] using hSum (!b)
  · simpa only [hnAdd, hmAdd] using h17
  · simpa only [hnAdd, hmAdd] using hCap
  · simpa only [hnAdd, hmAdd] using hCut
  · simpa only [hnAdd] using hMixed
  · intro p hp h
    change chosen false p + chosen true p = 6 at h
    rw [hnAdd] at h
    exact hShape p hp h
  · simpa only [hnAdd] using hExpose
  · simpa only [hnAdd] using hExposedFree

open Classical in
/-- All adjacent occupied pure fibres have the same colour. -/
theorem no_opposite_pure_edges {C D : Finset (Q 9)} (b : Bool)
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
    (P : Finset (Q 4)) (hP : P.card = 8) (colour : Q 4 → Bool)
    (hpure : ∀ p ∈ P, if colour p then bank C g b p = ∅ else bank D g b p = ∅)
    (hmixed : ∀ p ∉ P, (bank C g b p).Nonempty ∧ (bank D g b p).Nonempty)
    (hsize : C.card + D.card = 258)
    (hOccupied : ∀ p ∈ P, (bank (C ∪ D) g b p).Nonempty)
    {u v : Q 4} (hu : u ∈ P) (hv : v ∈ P) (huv : hammingDist u v = 1) :
    colour u = colour v := by
  by_contra hUV
  have hOne (p : Q 4) (hp : p ∈ P) {q r : Q 4} (hq : q ∈ P) (hr : r ∈ P)
      (hpq : hammingDist p q = 1) (hpr : hammingDist p r = 1)
      (hcq : colour p ≠ colour q) (hcr : colour p ≠ colour r) : q = r := by
    have hsmall := opposite_neighbour_card_le_one b g e hcover hsep hinside hc hd hrC hrD
      hj hk hjk hmissing P hP colour hpure hmixed hsize hp (hOccupied p hp)
    obtain ⟨i, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip (show (hypercube 4).Adj p q from hpq)
    obtain ⟨j, rfl⟩ := BalancedCubeGirth.adjacent_exists_flip (show (hypercube 4).Adj p r from hpr)
    apply congrArg (flip p)
    exact Finset.card_le_one.mp hsmall i (mem_filter.mpr ⟨mem_univ _, hq, hcq⟩)
      j (mem_filter.mpr ⟨mem_univ _, hr, hcr⟩)
  apply unique_opposite_edge_false b g e hcover hsep hinside hc hd hrC hrD hj hk hjk hmissing
    P hP colour hpure hmixed hsize
  refine ⟨hu, hv, huv, hUV, ?_⟩
  intro p q hp hq hpq hPQ
  have hvu := (hammingDist_comm v u).trans huv
  have hqp := (hammingDist_comm q p).trans hpq
  by_cases hpu : p = u
  · subst p
    exact Or.inl ⟨rfl, hOne u hu hq hv hpq huv hPQ hUV⟩
  by_cases hpv : p = v
  · subst p
    exact Or.inr ⟨rfl, hOne v hv hq hu hpq hvu hPQ (Ne.symm hUV)⟩
  by_cases hqu : q = u
  · subst q
    exact Or.inr ⟨hOne u hu hp hv hqp huv hPQ.symm hUV, rfl⟩
  by_cases hqv : q = v
  · subst q
    exact Or.inl ⟨hOne v hv hp hu hqp hvu hPQ.symm (Ne.symm hUV), rfl⟩
  exfalso
  apply no_disjoint_edges_of_geometry b g e hcover hsep hinside hc hd hrC hrD hj hk hjk
    hmissing P hP colour hpure hmixed hsize hu hv hp hq huv hpq hUV hPQ
  apply disjoint_left.mpr
  intro w hw hw'
  simp only [mem_insert, mem_singleton] at hw hw'
  rcases hw with rfl | rfl <;> rcases hw' with h | h
  · exact hpu h.symm
  · exact hqu h.symm
  · exact hpv h.symm
  · exact hqv h.symm

#print axioms no_opposite_pure_edges

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9EightPureOppositeEdges
