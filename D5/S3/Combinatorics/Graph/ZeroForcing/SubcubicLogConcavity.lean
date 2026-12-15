/- GID: D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/ZeroForcing/SubcubicLogConcavity
   mirror-E: none
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Finite]
   utility: none
   digest: The ordinary zero-forcing counts can fail log-concavity at order thirty-five. -/

import D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree

/-! # White-set enumeration and the first strict witness -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicLogConcavity

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (Black IsZeroForcing)
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def whiteSets (G : SimpleGraph V) (j : ℕ) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard j).filter fun W => IsZeroForcing G (Wᶜ : Finset V)

/-- The number of ordinary zero-forcing sets with exactly `j` initially white vertices. -/
noncomputable def whiteCoefficient (G : SimpleGraph V) (j : ℕ) : ℕ :=
  (whiteSets G j).card

private theorem mem_whiteSets {G : SimpleGraph V} {k : ℕ} {W : Finset V} :
    W ∈ whiteSets G k ↔ W.card = k ∧ IsZeroForcing G (Wᶜ : Finset V) := by
  classical
  simp [whiteSets]

private theorem firstForce {G : SimpleGraph V} {W : Finset V} (hW : W.Nonempty)
    (h : IsZeroForcing G (Wᶜ : Finset V)) :
    ∃ u w, u ∉ W ∧ w ∈ W ∧ G.Adj u w ∧
      ∀ x ∈ W.erase w, ¬ G.Adj u x := by
  obtain ⟨v, hv⟩ := hW
  obtain ⟨u, w, hu, hw, ha, hr⟩ := (h v).exists_initial_force (by simpa using hv)
  refine ⟨u, w, by simpa using hu, by simpa using hw, ha, ?_⟩
  intro x hx hadj
  exact (show x ∉ W by simpa using hr x hadj (mem_erase.mp hx).1) (mem_erase.mp hx).2

private theorem erase_forces {G : SimpleGraph V} {W : Finset V} (w : V)
    (h : IsZeroForcing G (Wᶜ : Finset V)) :
    IsZeroForcing G ((W.erase w)ᶜ : Finset V) := by
  intro x
  apply Black.mono _ (h x)
  simpa only [coe_compl, Set.compl_subset_compl] using
    (show (↑(W.erase w) : Set V) ⊆ W from erase_subset w W)

private theorem forces_insert {G : SimpleGraph V} {W : Finset V} {u w : V}
    (hu : u ∉ W) (ha : G.Adj u w) (hr : ∀ x ∈ W, ¬ G.Adj u x)
    (h : IsZeroForcing G (Wᶜ : Finset V)) :
    IsZeroForcing G ((insert w W)ᶜ : Finset V) := by
  have hsource : Black G ((insert w W)ᶜ : Finset V) u := .init (by
    simp [hu, ha.ne])
  have htarget : Black G ((insert w W)ᶜ : Finset V) w :=
    .force hsource ha fun x hux hxw => .init (by simpa [hxw] using (show x ∉ W from fun hx => hr x hx hux))
  intro x
  apply Black.bind _ (h x)
  intro y hy
  by_cases hyw : y = w
  · simpa [hyw] using htarget
  · exact .init (by simpa [hyw] using hy)

omit [DecidableEq V] in
private theorem complementContains {H : SimpleGraph V} [DecidableRel H.Adj]
    {W : Finset V} {u : V} (hu : u ∉ W) :
    (∀ x ∈ W, ¬ Hᶜ.Adj u x) ↔ W ⊆ H.neighborFinset u := by
  simp only [Finset.subset_iff, SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
  exact forall₂_congr fun x hx => by
    have hne : u ≠ x := fun h => hu (h ▸ hx)
    simp [hne]

private def families (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ → Finset (Finset V)
  | 0 => {∅}
  | k + 1 => univ.biUnion fun u =>
      (((H.neighborFinset u).powersetCard k).filter (· ∈ families H k)).biUnion fun W =>
        (Hᶜ.neighborFinset u).image fun w => insert w W

private theorem mem_families (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ) (W : Finset V) :
    W ∈ families H k ↔ W.card = k ∧ IsZeroForcing Hᶜ (Wᶜ : Finset V) := by
  induction k generalizing W with
  | zero =>
    simp only [families, mem_singleton, card_eq_zero]
    exact ⟨fun h => ⟨h, fun x => .init (by simp [h])⟩, And.left⟩
  | succ k ih =>
    simp only [families, mem_biUnion, mem_univ, true_and, mem_filter, mem_powersetCard,
      ih, mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨u, S, ⟨⟨hsub, hcard⟩, _, hz⟩, w, hw, rfl⟩
      have hu : u ∉ S := fun h => H.irrefl ((SimpleGraph.mem_neighborFinset _ _ _).mp (hsub h))
      have hr := (complementContains hu).2 hsub
      exact ⟨by rw [card_insert_of_notMem (fun h => hr w h hw), hcard],
        forces_insert hu hw hr hz⟩
    · rintro ⟨hcard, hz⟩
      have hnonempty : W.Nonempty := card_pos.mp (by omega)
      obtain ⟨u, w, hu, hw, hadj, hrest⟩ := firstForce hnonempty hz
      have hsub := (complementContains (H := H) (notMem_mono (erase_subset w W) hu)).1 hrest
      have hsize : (W.erase w).card = k := by rw [card_erase_of_mem hw, hcard]; omega
      exact ⟨u, W.erase w, ⟨⟨hsub, hsize⟩, hsize, erase_forces w hz⟩, w, hadj, insert_erase hw⟩

private def encode {n : ℕ} (W : Finset (Fin n)) : ℕ :=
  W.fold (· ||| ·) 0 fun x => 2 ^ x.val

private theorem encode_insert {n : ℕ} (w : Fin n) (W : Finset (Fin n)) (hw : w ∉ W) :
    encode (insert w W) = 2 ^ w.val ||| encode W := by
  simp [encode, fold_insert, hw]

private theorem encode_bit {n : ℕ} (W : Finset (Fin n)) (v : Fin n) :
    (encode W).testBit v.val = true ↔ v ∈ W := by
  induction W using Finset.induction_on with
  | empty => simp [encode]
  | @insert w W hw ih =>
    rw [encode_insert w W hw]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      Fin.val_inj, ih, mem_insert]
    exact or_congr eq_comm Iff.rfl

private theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B h
  ext v
  rw [← encode_bit, ← encode_bit, h]

private def encodedFamilies {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => univ.biUnion fun u =>
      (((H.neighborFinset u).powersetCard k).filter
        fun W => encode W ∈ encodedFamilies H k).biUnion fun W =>
        (Hᶜ.neighborFinset u).image fun w => 2 ^ w.val ||| encode W

private theorem encodedFamilies_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (k : ℕ) : encodedFamilies H k = (families H k).image encode := by
  induction k with
  | zero => simp [encodedFamilies, families, encode]
  | succ k ih =>
    rw [encodedFamilies, families, ih]
    ext m
    simp only [mem_biUnion, mem_filter, mem_image, mem_univ, true_and]
    have he (u : Fin n) (W : Finset (Fin n)) (w : Fin n)
        (hW : W ∈ (H.neighborFinset u).powersetCard k) (hw : w ∈ Hᶜ.neighborFinset u) :
        encode (insert w W) = 2 ^ w.val ||| encode W := by
      apply encode_insert
      intro h
      have hH := (SimpleGraph.mem_neighborFinset _ _ _).mp ((mem_powersetCard.mp hW).1 h)
      exact ((SimpleGraph.compl_adj _ _ _).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)).2 hH
    constructor
    · rintro ⟨u, W, ⟨hW, S, hS, hencode⟩, w, hw, rfl⟩
      have hWS : S = W := encode_injective hencode
      exact ⟨insert w W, ⟨u, W, ⟨hW, hWS ▸ hS⟩, w, hw, rfl⟩, he u W w hW hw⟩
    · rintro ⟨_, ⟨u, W, ⟨hW, hS⟩, w, hw, rfl⟩, rfl⟩
      exact ⟨u, W, ⟨hW, W, hS, rfl⟩, w, hw, (he u W w hW hw).symm⟩

private def neighborList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (G.Adj u v)

private theorem neighborList_mem {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : v ∈ neighborList G u ↔ v ∈ G.neighborFinset u := by
  simp [neighborList, List.mem_finRange]

private theorem subsetList_iff {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) (W : Finset (Fin n)) :
    (∃ L ∈ (neighborList G u).sublistsLen k, L.toFinset = W) ↔
      W ∈ (G.neighborFinset u).powersetCard k := by
  have hnd : (neighborList G u).Nodup := (List.nodup_finRange _).filter _
  rw [mem_powersetCard]
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hL
    exact ⟨fun v hv => (neighborList_mem G u v).mp (hsub.subset (List.mem_toFinset.mp hv)),
      (List.toFinset_card_of_nodup (hnd.sublist hsub)).trans hlen⟩
  · rintro ⟨hsub, hcard⟩
    let L := (neighborList G u).filter fun v => decide (v ∈ W)
    have hl : L.toFinset = W := by
      ext v
      simp only [L, List.mem_toFinset, List.mem_filter, neighborList_mem, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hsub h, h⟩⟩
    refine ⟨L, List.mem_sublistsLen.mpr ⟨List.filter_sublist, ?_⟩, hl⟩
    rw [← List.toFinset_card_of_nodup (hnd.filter _), hl, hcard]

private def uniqueMasks (L : List ℕ) : List ℕ :=
  L.mergeSort.destutter (· ≠ ·)

private theorem uniqueMasks_eq {L : List ℕ} :
    uniqueMasks L = L.mergeSort.dedup := by
  exact (List.pairwise_mergeSort' (· ≤ ·) L).destutter_eq_dedup

private theorem mem_uniqueMasks {L : List ℕ} {x : ℕ} :
    x ∈ uniqueMasks L ↔ x ∈ L := by
  simp [uniqueMasks_eq]

private def nextMasks {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (k : ℕ) (prev : List ℕ) : List ℕ :=
  uniqueMasks ((List.finRange n).flatMap fun u =>
    ((neighborList H u).sublistsLen k).flatMap fun L =>
      let m := encode L.toFinset
      if prev.contains m then (neighborList Hᶜ u).map fun w => 2 ^ w.val ||| m else [])

private def masks {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => nextMasks H k (masks H k)

private theorem mem_if_list {a : ℕ} {P : Prop} [Decidable P] {L : List ℕ} :
    a ∈ (if P then L else []) ↔ P ∧ a ∈ L := by
  by_cases h : P <;> simp [h]

private theorem masks_eq {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (k : ℕ) :
    (masks H k).toFinset = encodedFamilies H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm (v : ℕ) : v ∈ masks H k ↔ v ∈ encodedFamilies H k := by
      rw [← List.mem_toFinset, ih]
    ext m
    simp only [masks, nextMasks, encodedFamilies, List.mem_toFinset, mem_uniqueMasks,
      List.mem_flatMap, List.mem_finRange, true_and, mem_if_list, List.contains_iff_mem,
      hm, List.mem_map, neighborList_mem, mem_biUnion,
      mem_univ, mem_filter, mem_image]
    constructor
    · rintro ⟨u, L, hL, hprev, w, hw, hwm⟩
      exact ⟨u, L.toFinset, ⟨(subsetList_iff H u _).mp ⟨L, hL, rfl⟩, hprev⟩, w, hw, hwm⟩
    · rintro ⟨u, W, ⟨hW, hprev⟩, w, hw, hwm⟩
      obtain ⟨L, hL, rfl⟩ := (subsetList_iff H u W).mpr hW
      exact ⟨u, L, hL, hprev, w, hw, hwm⟩

private theorem masks_nodup {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (k : ℕ) : (masks H k).Nodup := by
  cases k with
  | zero => simp [masks]
  | succ k =>
    rw [masks, nextMasks, uniqueMasks_eq]
    exact List.nodup_dedup _

private theorem coefficient_eq_families {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (k : ℕ) : whiteCoefficient Hᶜ k = (masks H k).length := by
  rw [← List.toFinset_card_of_nodup (masks_nodup H k), masks_eq, encodedFamilies_eq, card_image_of_injective _ encode_injective]
  classical
  unfold whiteCoefficient
  congr 1
  ext W
  rw [mem_whiteSets, mem_families]

private theorem coefficient_eq_zero_of_degree (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) {k : ℕ} (hk : 5 ≤ k) :
    whiteCoefficient Hᶜ k = 0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro W hW
  have ⟨hcard, hz⟩ : W.card = k ∧ IsZeroForcing Hᶜ (Wᶜ : Finset V) := mem_whiteSets.mp hW
  obtain ⟨u, w, hu, hw, _, hr⟩ := firstForce (card_pos.mp (by omega)) hz
  have hbound := card_le_card ((complementContains (H := H)
    (notMem_mono (erase_subset w W) hu)).1 hr)
  rw [card_erase_of_mem hw, hcard] at hbound
  have := hH u
  omega

private theorem success_mono {G : SimpleGraph V} {S W : Finset V} (hSW : S ⊆ W)
    (h : IsZeroForcing G (Wᶜ : Finset V)) : IsZeroForcing G (Sᶜ : Finset V) := by
  intro v
  apply Black.mono _ (h v)
  simpa only [coe_compl, Set.compl_subset_compl] using
    (show (S : Set V) ⊆ W from hSW)

private theorem rank_one (G : SimpleGraph V) :
    whiteCoefficient G 0 * whiteCoefficient G 2 ≤ whiteCoefficient G 1 ^ 2 := by
  classical
  let A := (univ : Finset V).filter fun v => {v} ∈ whiteSets G 1
  have h0 : whiteSets G 0 = {∅} := by
    ext W
    simp only [mem_whiteSets, card_eq_zero, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, fun v => .init (by simp [h])⟩⟩
  have h1 : whiteSets G 1 = A.image (fun v => {v}) := by
    ext W
    rw [mem_image]
    constructor
    · intro hW
      obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_whiteSets.mp hW).1
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hW⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (mem_filter.mp hv).2
  have h2 : whiteSets G 2 ⊆ A.powersetCard 2 := by
    intro W hW
    obtain ⟨hcard, hz⟩ := mem_whiteSets.mp hW
    refine mem_powersetCard.mpr ⟨fun v hv => ?_, hcard⟩
    exact mem_filter.mpr ⟨mem_univ _, mem_whiteSets.mpr
      ⟨card_singleton _, success_mono (singleton_subset_iff.mpr hv) hz⟩⟩
  have bound := card_le_card h2
  rw [card_powersetCard] at bound
  rw [whiteCoefficient, whiteCoefficient, whiteCoefficient, h0, h1,
    card_singleton, one_mul, card_image_of_injective _ singleton_injective]
  exact bound.trans (Nat.choose_le_pow _ _)

/-- A strict log-concavity failure for a subcubic complement is at white rank two or three. -/
theorem failure_rank (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH : ∀ u, (H.neighborFinset u).card ≤ 3) (i : ℕ)
    (h : whiteCoefficient Hᶜ (i + 1) ^ 2 <
      whiteCoefficient Hᶜ i * whiteCoefficient Hᶜ (i + 2)) :
    i = 1 ∨ i = 2 := by
  by_cases h0 : i = 0
  · subst i
    exact (Nat.not_lt_of_ge (rank_one Hᶜ) h).elim
  by_cases h3 : 3 ≤ i
  · rw [coefficient_eq_zero_of_degree H hH (k := i + 2) (by omega), Nat.mul_zero] at h
    exact (Nat.not_lt_zero _ h).elim
  omega

#print axioms failure_rank

private noncomputable def inComponent (H : SimpleGraph V) (C : H.ConnectedComponent)
    (W : Finset V) : Finset V := by
  classical
  exact W.filter fun v => H.connectedComponentMk v = C

private noncomputable def componentFamily (H : SimpleGraph V) (k : ℕ)
    (C : H.ConnectedComponent) : Finset (Finset V) := by
  classical
  exact (whiteSets Hᶜ k).filter fun W => k - 1 ≤ (inComponent H C W).card

/-- Successful white sets of rank three or four with all but at most one vertex in a component. -/
noncomputable def componentCount (H : SimpleGraph V) (k : ℕ)
    (C : H.ConnectedComponent) : ℕ := (componentFamily H k C).card

private noncomputable def componentsOf (H : SimpleGraph V) : Finset H.ConnectedComponent :=
  open Classical in (univ : Finset V).image H.connectedComponentMk

private theorem component_sum (H : SimpleGraph V) [DecidableRel H.Adj] {k : ℕ} (hk : 3 ≤ k) :
    ∑ C ∈ componentsOf H, componentCount H k C =
      whiteCoefficient Hᶜ k := by
  classical
  let components := componentsOf H
  let F := componentFamily H k
  have hf : (components : Set H.ConnectedComponent).PairwiseDisjoint F := by
    intro C hC D hD hne
    change Disjoint (F C) (F D)
    rw [Finset.disjoint_left]
    intro W hWC hWD
    obtain ⟨hW, hCcard⟩ := Finset.mem_filter.mp hWC
    have hDcard := (Finset.mem_filter.mp hWD).2
    have hWcard := (mem_whiteSets.mp hW).1
    have hd : Disjoint (inComponent H C W) (inComponent H D W) := by
      rw [Finset.disjoint_left]
      intro v hc hd
      exact hne ((mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2)
    have hu : inComponent H C W ∪ inComponent H D W ⊆ W :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have hcard := card_le_card hu
    rw [card_union_of_disjoint hd, hWcard] at hcard
    omega
  have hcover : components.biUnion F = whiteSets Hᶜ k := by
    ext W
    rw [mem_whiteSets, mem_biUnion]
    constructor
    · rintro ⟨C, _, hC⟩
      exact mem_whiteSets.mp (mem_filter.mp hC).1
    · rintro ⟨hcard, hz⟩
      obtain ⟨u, w, hu, hw, _, hr⟩ := firstForce (card_pos.mp (by omega)) hz
      have hN := (complementContains (H := H) (notMem_mono (erase_subset w W) hu)).1 hr
      have huC : H.connectedComponentMk u ∈ components :=
        mem_image_of_mem _ (mem_univ _)
      refine ⟨H.connectedComponentMk u, huC, mem_filter.mpr ⟨mem_whiteSets.mpr ⟨hcard, hz⟩, ?_⟩⟩
      have hsub : W.erase w ⊆ inComponent H (H.connectedComponentMk u) W := by
        intro v hv
        have ha := (SimpleGraph.mem_neighborFinset _ _ _).mp (hN hv)
        exact mem_filter.mpr ⟨(mem_erase.mp hv).2, SimpleGraph.ConnectedComponent.eq.mpr
          ha.symm.reachable⟩
      have hc := card_le_card hsub
      rwa [card_erase_of_mem hw, hcard] at hc
  change (∑ C ∈ components, (F C).card) = (whiteSets Hᶜ k).card
  rw [← card_biUnion hf, hcover]

/-- A componentwise bound with the full number of pairs suffices at white rank three. -/
theorem component_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (h : ∀ C : H.ConnectedComponent,
      (Fintype.card V).choose 2 * componentCount H 4 C ≤ componentCount H 3 C ^ 2) :
    whiteCoefficient Hᶜ 2 * whiteCoefficient Hᶜ 4 ≤ whiteCoefficient Hᶜ 3 ^ 2 := by
  classical
  let components := componentsOf H
  have hpairs : whiteCoefficient Hᶜ 2 ≤ (Fintype.card V).choose 2 := by
    simpa only [whiteCoefficient, whiteSets, card_powersetCard, card_univ] using
      card_le_card (filter_subset _ (univ.powersetCard 2) : whiteSets Hᶜ 2 ⊆ _)
  have h3 := component_sum H (k := 3) (by decide)
  have h4 := component_sum H (k := 4) (by decide)
  calc
    _ ≤ (Fintype.card V).choose 2 * whiteCoefficient Hᶜ 4 :=
      Nat.mul_le_mul_right _ hpairs
    _ = ∑ C ∈ components, (Fintype.card V).choose 2 * componentCount H 4 C := by
      rw [← h4, mul_sum]
    _ ≤ ∑ C ∈ components, componentCount H 3 C ^ 2 := sum_le_sum fun C _ => h C
    _ ≤ _ := by
      rw [← h3]
      exact sum_sq_le_sq_sum_of_nonneg fun _ _ => Nat.zero_le _

-- Upper-triangular rows of the four-cycle with leaves at 0 and 1,
-- nine copies of P₃, and one edge.
private def witnessRows : Array ℕ :=
  #[26, 36, 8, 0, 0, 0, 128,
    256, 0, 1024, 2048, 0, 8192, 16384,
    0, 65536, 131072, 0, 524288, 1048576, 0,
    4194304, 8388608, 0, 33554432, 67108864, 0, 268435456,
    536870912, 0, 2147483648, 4294967296, 0, 17179869184, 0]

private def witnessAdj (u v : Fin 35) : Prop :=
  u ≠ v ∧ (witnessRows[min u.val v.val]!).testBit (max u.val v.val) = true

private def witness : SimpleGraph (Fin 35) where
  Adj := witnessAdj
  symm := ⟨fun {u v} h => by
    rcases h with ⟨hne, hbit⟩
    exact ⟨hne.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using hbit⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel witness.Adj := fun u v =>
  inferInstanceAs (Decidable
    (u ≠ v ∧ (witnessRows[min u.val v.val]!).testBit (max u.val v.val) = true))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 1200000 in
/-- An exact order-thirty-five witness for failure at white rank three. -/
theorem order35_exists :
    ∃ (H : SimpleGraph (Fin 35)) (_ : DecidableRel H.Adj),
      (∀ u, (H.neighborFinset u).card ≤ 3) ∧
      whiteCoefficient Hᶜ 0 = 1 ∧ whiteCoefficient Hᶜ 1 = 35 ∧
      whiteCoefficient Hᶜ 2 = 585 ∧ whiteCoefficient Hᶜ 3 = 190 ∧
      whiteCoefficient Hᶜ 4 = 62 ∧ (∀ k ≥ 5, whiteCoefficient Hᶜ k = 0) ∧
      whiteCoefficient Hᶜ 3 ^ 2 < whiteCoefficient Hᶜ 2 * whiteCoefficient Hᶜ 4 := by
  have hdegree : ∀ u, (witness.neighborFinset u).card ≤ 3 := by decide_cbv
  have h0 : whiteCoefficient witnessᶜ 0 = 1 :=
    (coefficient_eq_families _ _).trans (by decide_cbv)
  have h1 : whiteCoefficient witnessᶜ 1 = 35 :=
    (coefficient_eq_families _ _).trans (by decide_cbv)
  have h2 : whiteCoefficient witnessᶜ 2 = 585 :=
    (coefficient_eq_families _ _).trans (by decide_cbv)
  have h3 : whiteCoefficient witnessᶜ 3 = 190 :=
    (coefficient_eq_families _ _).trans (by decide_cbv)
  have h4 : whiteCoefficient witnessᶜ 4 = 62 :=
    (coefficient_eq_families _ _).trans (by decide_cbv)
  exact ⟨witness, inferInstance, hdegree, h0, h1, h2, h3, h4,
    fun _ hk => coefficient_eq_zero_of_degree witness hdegree hk, by rw [h2, h3, h4]; decide⟩

#print axioms order35_exists
#print axioms component_bound

end D5.S3.Combinatorics.Graph.ZeroForcing.SubcubicLogConcavity
