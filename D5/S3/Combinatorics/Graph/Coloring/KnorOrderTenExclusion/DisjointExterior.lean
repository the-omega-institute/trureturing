/- GID: D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/DisjointExterior
   generality: G
   mirror-B: none(waiver:covered-by-knor-order-ten-exclusion-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion.survivor_fin14_colorable; instance=D5/S3/Combinatorics/Graph/Coloring/KnorOrderTenExclusion/DisjointExterior.survivor_fin14_of_disjoint_exterior_cycle
   digest: Color six-lists with disjoint consecutive exterior lists. -/

import D5.S3.Combinatorics.Graph.Coloring.KnorSurvivorLists

/-! Color six-lists with disjoint consecutive exterior lists. -/

namespace D5.S3.Combinatorics.Graph.Coloring.Knor
namespace DisjointCycleLists

open Finset
open scoped BigOperators

variable {C : Type*} [DecidableEq C]

-- The omitted index determines which pair is merged.
private def rotate : Fin 3 → Fin 3 → Fin 3 :=
  ![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]

private theorem rotate_exh : ∀ k i, i = rotate k 0 ∨ i = rotate k 1 ∨ i = k := by decide

private theorem rotate_ne : ∀ k, rotate k 0 ≠ k ∧ rotate k 1 ≠ k := by decide

private theorem otherPair : ∀ i j : Fin 3, i ≠ j → ∃ k,
    (rotate k 0 = i ∧ rotate k 1 = j) ∨ (rotate k 0 = j ∧ rotate k 1 = i) := by decide

private def pair (A : Fin 3 → Finset C) (k : Fin 3) : Finset C :=
  A (rotate k 0) ∩ A (rotate k 1)

private def twoLists (A : Fin 3 → Finset C) (k : Fin 3) : Finset C :=
  pair A k ∪ A k

private theorem mem_pair {A : Fin 3 → Finset C} {k : Fin 3} {c : C} :
    c ∈ pair A k ↔ ∀ i, i ≠ k → c ∈ A i := by
  change c ∈ A (rotate k 0) ∩ A (rotate k 1) ↔ _
  rw [Finset.mem_inter]
  constructor
  · rintro ⟨h₀, h₁⟩ i hi
    rcases rotate_exh k i with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact (hi rfl).elim
  · intro h
    exact ⟨h _ (rotate_ne k).1, h _ (rotate_ne k).2⟩

private theorem pair_disjoint_list (A : Fin 3 → Finset C)
    (h : ¬ ∃ c, ∀ i, c ∈ A i) (k : Fin 3) :
    Disjoint (pair A k) (A k) := by
  rw [Finset.disjoint_left]
  intro c hc hk
  exact h ⟨c, fun i => if hi : i = k then hi ▸ hk else mem_pair.mp hc i hi⟩

private theorem pairs_disjoint (A : Fin 3 → Finset C)
    (h : ¬ ∃ c, ∀ i, c ∈ A i) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (pair A i) (pair A j) :=
  (pair_disjoint_list A h i).mono_right (fun _ hc => mem_pair.mp hc i hij)

private theorem triangle_pair_mass (A : Fin 3 → Finset C)
    (hsize : ∀ i, (A i).card = 6) (hpot : ((A 0 ∪ A 1) ∪ A 2).card ≤ 14)
    (h : ¬ ∃ c, ∀ i, c ∈ A i) :
    4 ≤ ∑ k, (pair A k).card := by
  have hab := Finset.card_union_add_card_inter (A 0) (A 1)
  have hc := Finset.card_union_add_card_inter (A 0 ∪ A 1) (A 2)
  have heq : (A 0 ∪ A 1) ∩ A 2 = pair A 0 ∪ pair A 1 := by
    change (A 0 ∪ A 1) ∩ A 2 = (A 1 ∩ A 2) ∪ (A 2 ∩ A 0)
    ext c
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  rw [heq, Finset.card_union_of_disjoint (pairs_disjoint A h (by decide)),
    hsize 2] at hc
  rw [hsize 0, hsize 1] at hab
  change (A 0 ∪ A 1).card + (pair A 2).card = _ at hab
  rw [Fin.sum_univ_three]
  omega

private theorem twoLists_card (A : Fin 3 → Finset C)
    (hsize : ∀ i, (A i).card = 6) (h : ¬ ∃ c, ∀ i, c ∈ A i) (k : Fin 3) :
    (twoLists A k).card = 6 + (pair A k).card := by
  rw [twoLists, Finset.card_union_of_disjoint (pair_disjoint_list A h k), hsize, Nat.add_comm]

/-- A different leftover list supplies at least two colors outside the old two-list union
when all three intersections have size at most two. -/
private theorem switch_card (A : Fin 3 → Finset C)
    (hsize : ∀ i, (A i).card = 6) (hcap : ∀ i, (pair A i).card ≤ 2)
    {i j : Fin 3} (hij : i ≠ j) :
    (twoLists A i).card + 2 ≤ (twoLists A i ∪ twoLists A j).card := by
  obtain ⟨k, hk⟩ := otherPair i j hij
  have hinter : A i ∩ A j = pair A k := by
    unfold pair
    rcases hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, Finset.inter_comm]
  have hsub : twoLists A i ∩ A j ⊆ pair A i ∪ pair A k := by
    intro c hc
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hc
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Finset.mem_union_left _ hi
    · exact Finset.mem_union_right _ (hinter ▸ Finset.mem_inter.mpr ⟨hi, hj⟩)
  have hoverlap := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsum := Finset.card_union_add_card_inter (twoLists A i) (A j)
  have hle := Finset.card_le_card
    (Finset.union_subset_union (Subset.refl _) (Finset.subset_union_right : A j ⊆ twoLists A j) :
      twoLists A i ∪ A j ⊆ twoLists A i ∪ twoLists A j)
  have hi := hcap i
  have hk := hcap k
  rw [hsize] at hsum
  omega

private theorem list_subset_total {I : Type*} [Fintype I] [DecidableEq I]
    (L : I → Finset C) (i : I) : L i ⊆ univ.biUnion L :=
  fun _ hc => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩

private theorem distinct_two_union {S T : Finset C} (hS : S.card = 2) (hT : T.card = 2)
    (hne : S ≠ T) : 3 ≤ (S ∪ T).card := by
  by_contra! h
  have hs := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : S ⊆ S ∪ T)
    (by omega)
  have ht := Finset.eq_of_subset_of_card_le (Finset.subset_union_right : T ⊆ S ∪ T)
    (by omega)
  exact hne (hs.trans ht.symm)

private theorem threeSubsets : ∀ S : Finset (Fin 3), S = ∅ ∨
    (∃ i, S = {i}) ∨ (∃ i j, i ≠ j ∧ S = {i, j}) ∨ S = univ := by decide

private theorem merged_sdr (M : Fin 3 → Finset C)
    (hn : ∀ i, 1 ≤ (M i).card)
    (hs : ∀ i j, i ≠ j → 2 ≤ (M i).card ∨ 2 ≤ (M j).card)
    (hu : 3 ≤ (univ.biUnion M).card) :
    ∃ f : Fin 3 → C, Function.Injective f ∧ ∀ i, f i ∈ M i := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' M).mp
  intro S
  rcases threeSubsets S with rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | rfl
  · simp
  · simpa using hn i
  · rw [Finset.card_insert_of_notMem (by simpa using hij), Finset.card_singleton,
      Finset.biUnion_insert, Finset.singleton_biUnion]
    rcases hs i j hij with h | h
    · exact h.trans (Finset.card_le_card Finset.subset_union_left)
    · exact h.trans (Finset.card_le_card Finset.subset_union_right)
  · simpa using hu

private def chosen (A : Fin 3 → Fin 3 → Finset C) (p : Fin 3 → Fin 3) (t : Fin 3) :=
  pair (A t) (p t)

private def combined (A : Fin 3 → Fin 3 → Finset C) (p : Fin 3 → Fin 3) (t : Fin 3) :=
  twoLists (A t) (p t)

private theorem mem_total_three (L : Fin 3 → Finset C) (c : C) :
    c ∈ univ.biUnion L ↔ c ∈ L 0 ∨ c ∈ L 1 ∨ c ∈ L 2 := by
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

private theorem alternate_pair (A : Fin 3 → Finset C)
    (hmass : 4 ≤ ∑ i, (pair A i).card) (k : Fin 3) (hk : (pair A k).card ≤ 2) :
    ∃ j, j ≠ k ∧ 1 ≤ (pair A j).card := by
  by_contra! h
  rw [Fin.sum_univ_three] at hmass
  fin_cases k
  · have h₁ := h 1 (by decide)
    have h₂ := h 2 (by decide)
    change (pair A 0).card ≤ 2 at hk
    omega
  · have h₀ := h 0 (by decide)
    have h₂ := h 2 (by decide)
    change (pair A 1).card ≤ 2 at hk
    omega
  · have h₀ := h 0 (by decide)
    have h₁ := h 1 (by decide)
    change (pair A 2).card ≤ 2 at hk
    omega

/-- If a different triangle already has an eight-color union, it retains all old
colors when the designated triangle switches. -/
private theorem switch_raises (A : Fin 3 → Fin 3 → Finset C)
    (hsize : ∀ t i, (A t i).card = 6) (hno : ∀ t, ¬ ∃ c, ∀ i, c ∈ A t i)
    (p : Fin 3 → Fin 3) {t r j : Fin 3} (hrt : r ≠ t) (hjp : j ≠ p t)
    (hn : 1 ≤ (chosen A p t).card) (hr : 2 ≤ (chosen A p r).card)
    (hcap : ∀ k, (pair (A t) k).card ≤ 2)
    (hsmall : (univ.biUnion (combined A p)).card < 9) :
    9 ≤ (univ.biUnion (combined A (Function.update p t j))).card := by
  classical
  have hretain : combined A p r = univ.biUnion (combined A p) := by
    apply Finset.eq_of_subset_of_card_le (list_subset_total _ _)
    have hc := twoLists_card (A r) (hsize r) (hno r) (p r)
    change (combined A p r).card = 6 + (chosen A p r).card at hc
    omega
  let q := Function.update p t j
  have h₁ : combined A p t ⊆ univ.biUnion (combined A q) := by
    calc
      combined A p t ⊆ univ.biUnion (combined A p) := list_subset_total _ _
      _ = combined A q r := by rw [← hretain]; simp [combined, q, Function.update_of_ne hrt]
      _ ⊆ univ.biUnion (combined A q) := list_subset_total _ _
  have h₂ : twoLists (A t) j ⊆ univ.biUnion (combined A q) := by
    simpa [combined, q] using list_subset_total (combined A q) t
  have hadd := switch_card (A t) (hsize t) hcap hjp.symm
  have hold := twoLists_card (A t) (hsize t) (hno t) (p t)
  have hbound := Finset.card_le_card (Finset.union_subset h₁ h₂)
  change (twoLists (A t) (p t) ∪ twoLists (A t) j).card ≤ _ at hbound
  change 1 ≤ (pair (A t) (p t)).card at hn
  change 9 ≤ (univ.biUnion (combined A q)).card
  omega

private theorem repair_strong (A : Fin 3 → Fin 3 → Finset C)
    (hsize : ∀ t i, (A t i).card = 6) (hno : ∀ t, ¬ ∃ c, ∀ i, c ∈ A t i)
    (hmass : ∀ t, 4 ≤ ∑ i, (pair (A t) i).card) (p : Fin 3 → Fin 3)
    (hs : ∀ t, 2 ≤ (chosen A p t).card) (hu : 3 ≤ (univ.biUnion (chosen A p)).card)
    (hcap : (univ.biUnion (combined A p)).card < 9 → ∀ t k, (pair (A t) k).card ≤ 2) :
    ∃ q, (∀ t, 1 ≤ (chosen A q t).card) ∧
      (∀ t r, t ≠ r → 2 ≤ (chosen A q t).card ∨ 2 ≤ (chosen A q r).card) ∧
      3 ≤ (univ.biUnion (chosen A q)).card ∧
      9 ≤ (univ.biUnion (combined A q)).card := by
  by_cases h9 : 9 ≤ (univ.biUnion (combined A p)).card
  · exact ⟨p, fun t => (by decide : 1 ≤ 2).trans (hs t), fun t _ _ => Or.inl (hs t), hu, h9⟩
  have hsmall := Nat.lt_of_not_ge h9
  have htwo (t : Fin 3) : (chosen A p t).card = 2 :=
    Nat.le_antisymm (hcap hsmall t (p t)) (hs t)
  have hdistinct : ∃ t, chosen A p (rotate t 0) ≠ chosen A p (rotate t 1) := by
    by_cases h12 : chosen A p 1 = chosen A p 2
    · by_cases h20 : chosen A p 2 = chosen A p 0
      · have he : univ.biUnion (chosen A p) = chosen A p 0 := by
          ext c
          rw [mem_total_three, h12, h20]
          simp
        rw [he, htwo] at hu
        omega
      · exact ⟨1, h20⟩
    · exact ⟨0, h12⟩
  obtain ⟨t, ht⟩ := hdistinct
  obtain ⟨j, hj, hjCard⟩ := alternate_pair (A t) (hmass t) (p t) (hcap hsmall t (p t))
  let q := Function.update p t j
  have keeptwo (r : Fin 3) (hr : r ≠ t) : chosen A q r = chosen A p r := by
    simp [chosen, q, Function.update_of_ne hr]
  have hn (r : Fin 3) : 1 ≤ (chosen A q r).card := by
    by_cases hr : r = t
    · subst r
      simpa [chosen, q] using hjCard
    · rw [keeptwo _ hr, htwo]
      decide
  refine ⟨q, hn, ?_, ?_, ?_⟩
  · intro r s hrs
    by_cases hr : r = t
    · exact Or.inr (by rw [keeptwo _ (fun he => hrs (hr.trans he.symm)), htwo])
    · exact Or.inl (by rw [keeptwo _ hr, htwo])
  · have he := distinct_two_union (htwo _) (htwo _) ht
    rw [← keeptwo _ (rotate_ne t).1, ← keeptwo _ (rotate_ne t).2] at he
    exact he.trans (Finset.card_le_card
      (Finset.union_subset (list_subset_total _ _) (list_subset_total _ _)))
  · exact switch_raises A hsize hno p (rotate_ne t).1 hj
      ((by decide : 1 ≤ 2).trans (hs t)) (hs _) (hcap hsmall t) hsmall

private theorem rotate_sum (f : Fin 3 → ℕ) (k : Fin 3) :
    ∑ i, f i = f (rotate k 0) + f (rotate k 1) + f k := by
  rw [Fin.sum_univ_three]
  fin_cases k
  · change f 0 + f 1 + f 2 = f 1 + f 2 + f 0
    omega
  · change f 0 + f 1 + f 2 = f 2 + f 0 + f 1
    omega
  · rfl

private theorem select_pairs (A : Fin 3 → Fin 3 → Finset C)
    (hsize : ∀ t i, (A t i).card = 6)
    (hpot : ∀ t, ((A t 0 ∪ A t 1) ∪ A t 2).card ≤ 14)
    (hno : ∀ t, ¬ ∃ c, ∀ i, c ∈ A t i) :
    ∃ p, (∀ t, 1 ≤ (chosen A p t).card) ∧
      (∀ t r, t ≠ r → 2 ≤ (chosen A p t).card ∨ 2 ≤ (chosen A p r).card) ∧
      3 ≤ (univ.biUnion (chosen A p)).card ∧
      9 ≤ (univ.biUnion (combined A p)).card := by
  classical
  have hmass t := triangle_pair_mass (A t) (hsize t) (hpot t) (hno t)
  have hchoose (t : Fin 3) : ∃ k, ∀ j, (pair (A t) j).card ≤ (pair (A t) k).card := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image (univ : Finset (Fin 3))
      (fun i => (pair (A t) i).card) Finset.univ_nonempty
    exact ⟨k, fun j => hk j (Finset.mem_univ _)⟩
  choose p hmax using hchoose
  have hs (t : Fin 3) : 2 ≤ (chosen A p t).card := by
    have hm := hmass t
    rw [Fin.sum_univ_three] at hm
    have h₀ := hmax t 0
    have h₁ := hmax t 1
    have h₂ := hmax t 2
    change 2 ≤ (pair (A t) (p t)).card
    omega
  by_cases hu : 3 ≤ (univ.biUnion (chosen A p)).card
  · apply repair_strong A hsize hno hmass p hs hu
    intro hsmall t k
    have hc := twoLists_card (A t) (hsize t) (hno t) (p t)
    have hsub := Finset.card_le_card (list_subset_total (combined A p) t)
    change (twoLists (A t) (p t)).card ≤ _ at hsub
    have hle := hmax t k
    omega
  have hsame (t : Fin 3) : chosen A p t = univ.biUnion (chosen A p) :=
    Finset.eq_of_subset_of_card_le (list_subset_total _ _) (by have := hs t; omega)
  have htwo (t : Fin 3) : (chosen A p t).card = 2 := by
    have := hs t
    rw [hsame] at this ⊢
    omega
  have hcap (t k : Fin 3) : (pair (A t) k).card ≤ 2 :=
    (hmax t k).trans (htwo t).le
  have hnew (t j r : Fin 3) (hj : j ≠ p t) (hr : r ≠ t) :
      Disjoint (chosen A (Function.update p t j) t) (chosen A (Function.update p t j) r) := by
    have he : chosen A p r = chosen A p t := (hsame r).trans (hsame t).symm
    simpa [chosen, Function.update_of_ne hr, he] using
      (show Disjoint (pair (A t) j) (chosen A p r) from
        he.symm ▸ pairs_disjoint (A t) (hno t) hj)
  by_cases hstrong : ∃ t j, j ≠ p t ∧ 2 ≤ (pair (A t) j).card
  · obtain ⟨t, j, hj, hjcard⟩ := hstrong
    let q := Function.update p t j
    have hqs (r : Fin 3) : 2 ≤ (chosen A q r).card := by
      by_cases hr : r = t
      · subst r
        simpa [chosen, q] using hjcard
      · simpa [chosen, q, Function.update_of_ne hr] using hs r
    have hqu : 3 ≤ (univ.biUnion (chosen A q)).card := by
      let r := rotate t 0
      have hc := Finset.card_le_card (Finset.union_subset
        (list_subset_total (chosen A q) t) (list_subset_total (chosen A q) r))
      rw [Finset.card_union_of_disjoint (hnew t j r hj (rotate_ne t).1)] at hc
      change (chosen A q t).card + (chosen A q r).card ≤ _ at hc
      have h₁ := hqs t
      have h₂ := hqs r
      omega
    exact repair_strong A hsize hno hmass q hqs hqu (fun _ => hcap)
  -- Both alternatives in triangle 0 must be singletons.
  let t : Fin 3 := 0
  let j := rotate (p t) 0
  let k := rotate (p t) 1
  have hj : j ≠ p t := (rotate_ne (p t)).1
  have hk : k ≠ p t := (rotate_ne (p t)).2
  have hjk : k ≠ j := (by decide : ∀ i, rotate i 1 ≠ rotate i 0) (p t)
  have hweak (i : Fin 3) (hi : i ≠ p t) : (pair (A t) i).card ≤ 1 := by
    by_contra! hb
    exact hstrong ⟨t, i, hi, hb⟩
  have hm := hmass t
  rw [rotate_sum _ (p t)] at hm
  change 4 ≤ (pair (A t) j).card + (pair (A t) k).card + (chosen A p t).card at hm
  have hjcard : 1 ≤ (pair (A t) j).card := by
    have := hweak k hk
    have := htwo t
    omega
  have hkcard : 1 ≤ (pair (A t) k).card := by
    have := hweak j hj
    have := htwo t
    omega
  have hvalid (i : Fin 3) (hi : i ≠ p t) (hic : 1 ≤ (pair (A t) i).card)
      (h9 : 9 ≤ (univ.biUnion (combined A (Function.update p t i))).card) :
      ∃ q, (∀ r, 1 ≤ (chosen A q r).card) ∧
        (∀ r s, r ≠ s → 2 ≤ (chosen A q r).card ∨ 2 ≤ (chosen A q s).card) ∧
        3 ≤ (univ.biUnion (chosen A q)).card ∧
        9 ≤ (univ.biUnion (combined A q)).card := by
    let q := Function.update p t i
    have hstronger (r : Fin 3) (hr : r ≠ t) : 2 ≤ (chosen A q r).card := by
      simpa [chosen, q, Function.update_of_ne hr] using hs r
    have hqcard : 1 ≤ (chosen A q t).card := by simpa [chosen, q] using hic
    refine ⟨q, ?_, ?_, ?_, h9⟩
    · intro r
      by_cases hr : r = t
      · exact hr ▸ hqcard
      · exact (by decide : 1 ≤ 2).trans (hstronger r hr)
    · intro r s hrs
      by_cases hr : r = t
      · exact Or.inr (hstronger s (fun he => hrs (hr.trans he.symm)))
      · exact Or.inl (hstronger r hr)
    · have h₁ := hstronger 1 (by decide)
      have hc := Finset.card_le_card (Finset.union_subset
        (list_subset_total (chosen A q) t) (list_subset_total (chosen A q) 1))
      rw [Finset.card_union_of_disjoint (hnew t i 1 hi (by decide))] at hc
      change (chosen A q t).card + (chosen A q 1).card ≤ _ at hc
      omega
  let q := Function.update p t j
  by_cases h9 : 9 ≤ (univ.biUnion (combined A q)).card
  · exact hvalid j hj hjcard h9
  have hqcard : 1 ≤ (chosen A q t).card := by simpa [chosen, q] using hjcard
  have hqstrong : 2 ≤ (chosen A q 1).card := by
    have hne : (1 : Fin 3) ≠ t := by decide
    simpa [chosen, q, Function.update_of_ne hne] using hs 1
  have hdifferent : k ≠ q t := by simpa [q] using hjk
  have h9' := switch_raises A hsize hno q (r := 1) (by decide) hdifferent
      hqcard hqstrong (hcap t) (Nat.lt_of_not_ge h9)
  apply hvalid k hk hkcard
  have he : Function.update q t k = Function.update p t k := by
    funext r
    by_cases hr : r = t
    · subst r
      simp
    · simp [q, Function.update_of_ne hr]
  exact he ▸ h9'

private def mergedSlot : Fin 3 → Fin 12 := ![0, 1, 2]
private def leftoverSlot : Fin 3 → Fin 12 := ![3, 4, 5]
private def leftSlot : Fin 3 → Fin 12 := ![6, 8, 10]
private def rightSlot : Fin 3 → Fin 12 := ![7, 9, 11]

private def full (S : Finset (Fin 12)) (t : Fin 3) : Prop :=
  mergedSlot t ∈ S ∧ leftoverSlot t ∈ S

private instance (S : Finset (Fin 12)) (t : Fin 3) : Decidable (full S t) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def slotCount {I : Type*} [DecidableEq I] (S : Finset I) (i : I) : ℕ :=
  if i ∈ S then 1 else 0

private theorem card_eq_slotCount {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I) :
    S.card = ∑ i, slotCount S i := by
  unfold slotCount
  rw [← Finset.sum_filter]
  have h : univ.filter (fun i => i ∈ S) = S := by ext i; simp
  rw [h]
  simp

private theorem count_triangle (S : Finset (Fin 12)) (t : Fin 3) :
    slotCount S (mergedSlot t) + slotCount S (leftoverSlot t) ≤
      1 + (if full S t then 1 else 0) := by
  by_cases hm : mergedSlot t ∈ S <;> by_cases hl : leftoverSlot t ∈ S <;>
    simp [slotCount, full, hm, hl]

private theorem count_exterior (S : Finset (Fin 12)) (t : Fin 3)
    (h : ¬ (leftSlot t ∈ S ∧ rightSlot t ∈ S)) :
    slotCount S (leftSlot t) + slotCount S (rightSlot t) ≤ 1 := by
  by_cases hl : leftSlot t ∈ S <;> by_cases hr : rightSlot t ∈ S <;>
    simp_all [slotCount]

private theorem count_slots (S : Finset (Fin 12)) :
    S.card =
      (slotCount S (mergedSlot 0) + slotCount S (leftoverSlot 0)) +
      (slotCount S (mergedSlot 1) + slotCount S (leftoverSlot 1)) +
      (slotCount S (mergedSlot 2) + slotCount S (leftoverSlot 2)) +
      (slotCount S (leftSlot 0) + slotCount S (rightSlot 0)) +
      (slotCount S (leftSlot 1) + slotCount S (rightSlot 1)) +
      (slotCount S (leftSlot 2) + slotCount S (rightSlot 2)) := by
  rw [card_eq_slotCount]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  change slotCount S 0 + (slotCount S 1 + (slotCount S 2 + (slotCount S 3 +
    (slotCount S 4 + (slotCount S 5 + (slotCount S 6 + (slotCount S 7 +
    (slotCount S 8 + (slotCount S 9 + (slotCount S 10 + (slotCount S 11 + 0))))))))))) =
    (slotCount S 0 + slotCount S 3) + (slotCount S 1 + slotCount S 4) +
    (slotCount S 2 + slotCount S 5) + (slotCount S 6 + slotCount S 7) +
    (slotCount S 8 + slotCount S 9) + (slotCount S 10 + slotCount S 11)
  omega

private theorem hallSubsets (S : Finset (Fin 12)) :
    (∃ k, leftSlot k ∈ S ∧ rightSlot k ∈ S) ∨ S.card ≤ 6 ∨
    (S.card = 7 ∧ ∃ t, full S t) ∨
    (S.card = 8 ∧ ∃ t r, t ≠ r ∧ full S t ∧ full S r) ∨
    (S.card = 9 ∧ ∀ t, full S t) := by
  by_cases he : ∃ k, leftSlot k ∈ S ∧ rightSlot k ∈ S
  · exact Or.inl he
  right
  by_cases h6 : S.card ≤ 6
  · exact Or.inl h6
  right
  let T := (univ : Finset (Fin 3)).filter (full S)
  have ht : T.card = (if full S 0 then 1 else 0) + (if full S 1 then 1 else 0) +
      (if full S 2 then 1 else 0) := by
    rw [card_eq_slotCount, Fin.sum_univ_three]
    simp [T, slotCount]
  have hcount : S.card ≤ 6 + T.card := by
    have h0 := count_triangle S 0
    have h1 := count_triangle S 1
    have h2 := count_triangle S 2
    have e0 := count_exterior S 0 (fun h => he ⟨0, h⟩)
    have e1 := count_exterior S 1 (fun h => he ⟨1, h⟩)
    have e2 := count_exterior S 2 (fun h => he ⟨2, h⟩)
    have hc := count_slots S
    omega
  have hT : T.card ≤ 3 := by simpa using Finset.card_le_univ T
  have hmin : 7 ≤ S.card := by omega
  have hmax : S.card ≤ 9 := by omega
  have hmem (t : Fin 3) : t ∈ T ↔ full S t := by simp [T]
  have hcard : S.card = 7 ∨ S.card = 8 ∨ S.card = 9 := by omega
  rcases hcard with hcard | hcard | hcard
  · obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    exact Or.inl ⟨hcard, t, (hmem t).mp ht⟩
  · obtain ⟨t, ht, r, hr, htr⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
    exact Or.inr (Or.inl ⟨hcard, t, r, htr, (hmem t).mp ht, (hmem r).mp hr⟩)
  · have hU : T = univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ T)
      (by
        have hc : (univ : Finset (Fin 3)).card = 3 := by decide
        omega)
    exact Or.inr (Or.inr ⟨hcard, fun t => (hmem t).mp (hU.symm ▸ Finset.mem_univ t)⟩)


private def slotLists (M N L R : Fin 3 → Finset C) : Fin 12 → Finset C :=
  ![M 0, M 1, M 2, N 0, N 1, N 2, L 0, R 0, L 1, R 1, L 2, R 2]

omit [DecidableEq C] in
private theorem slotLists_merged (M N L R : Fin 3 → Finset C) (t : Fin 3) :
    slotLists M N L R (mergedSlot t) = M t := by fin_cases t <;> rfl

omit [DecidableEq C] in
private theorem slotLists_leftover (M N L R : Fin 3 → Finset C) (t : Fin 3) :
    slotLists M N L R (leftoverSlot t) = N t := by fin_cases t <;> rfl

omit [DecidableEq C] in
private theorem slotLists_left (M N L R : Fin 3 → Finset C) (t : Fin 3) :
    slotLists M N L R (leftSlot t) = L t := by fin_cases t <;> rfl

omit [DecidableEq C] in
private theorem slotLists_right (M N L R : Fin 3 → Finset C) (t : Fin 3) :
    slotLists M N L R (rightSlot t) = R t := by fin_cases t <;> rfl

private theorem slot_exhaustive : ∀ i,
    (∃ t, mergedSlot t = i) ∨ (∃ t, leftoverSlot t = i) ∨
    (∃ t, leftSlot t = i) ∨ (∃ t, rightSlot t = i) := by decide

private theorem twelve_slot_sdr (M N L R : Fin 3 → Finset C)
    (hm : ∃ f : Fin 3 → C, Function.Injective f ∧ ∀ t, f t ∈ M t)
    (hn : ∀ t, (N t).card = 6) (hl : ∀ t, (L t).card = 6) (hr : ∀ t, (R t).card = 6)
    (hdisj : ∀ t, Disjoint (L t) (R t))
    (htwo : ∀ t, 7 ≤ (M t ∪ N t).card)
    (hstrong : ∀ t r, t ≠ r → 8 ≤ (M t ∪ N t).card ∨ 8 ≤ (M r ∪ N r).card)
    (h9 : 9 ≤ (univ.biUnion (fun t => M t ∪ N t)).card) :
    ∃ f : Fin 12 → C, Function.Injective f ∧ ∀ i, f i ∈ slotLists M N L R i := by
  let F := slotLists M N L R
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' F).mp
  intro S
  let U := S.biUnion F
  have hsub {i : Fin 12} (hi : i ∈ S) : F i ⊆ U :=
    fun _ hc => Finset.mem_biUnion.mpr ⟨i, hi, hc⟩
  have htri (t : Fin 3) (ht : full S t) : M t ∪ N t ⊆ U := by
    unfold full at ht
    have h := Finset.union_subset (hsub ht.1) (hsub ht.2)
    simpa only [F, slotLists_merged, slotLists_leftover] using h
  change S.card ≤ U.card
  rcases hallSubsets S with ⟨k, hk₁, hk₂⟩ | h6 | ⟨h7, t, ht⟩ |
      ⟨h8, t, r, htr, ht, hrt⟩ | ⟨h9S, hall⟩
  · have h := Finset.card_le_card (Finset.union_subset (hsub hk₁) (hsub hk₂))
    simp only [F, slotLists_left, slotLists_right, Finset.card_union_of_disjoint (hdisj k),
      hl, hr] at h
    exact (by simpa using Finset.card_le_univ S : S.card ≤ 12).trans h
  · by_cases h : ∃ i ∈ S, (F i).card = 6
    · obtain ⟨i, hi, hc⟩ := h
      exact h6.trans (hc.symm.le.trans (Finset.card_le_card (hsub hi)))
    · obtain ⟨g, hginj, hgm⟩ := hm
      let I := (univ : Finset (Fin 3)).filter fun t => mergedSlot t ∈ S
      have hSI : S ⊆ I.image mergedSlot := by
        intro i hi
        rcases slot_exhaustive i with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact Finset.mem_image.mpr ⟨t, by simpa [I], rfl⟩
        · exact (h ⟨_, hi, by simp [F, slotLists_leftover, hn]⟩).elim
        · exact (h ⟨_, hi, by simp [F, slotLists_left, hl]⟩).elim
        · exact (h ⟨_, hi, by simp [F, slotLists_right, hr]⟩).elim
      have hIU : I.image g ⊆ U := by
        intro c hc
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
        have htS := (Finset.mem_filter.mp ht).2
        have hcF : g t ∈ F (mergedSlot t) := by simpa only [F, slotLists_merged] using hgm t
        exact hsub htS hcF
      calc
        S.card ≤ (I.image mergedSlot).card := Finset.card_le_card hSI
        _ ≤ I.card := Finset.card_image_le
        _ = (I.image g).card := (Finset.card_image_of_injective I hginj).symm
        _ ≤ U.card := Finset.card_le_card hIU
  · exact h7.le.trans ((htwo t).trans (Finset.card_le_card (htri t ht)))
  · rcases hstrong t r htr with h | h
    · exact h8.le.trans (h.trans (Finset.card_le_card (htri t ht)))
    · exact h8.le.trans (h.trans (Finset.card_le_card (htri r hrt)))
  · apply h9S.le.trans (h9.trans (Finset.card_le_card ?_))
    intro c hc
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hc
    exact htri t (hall t) ht

/-- The independent triangles in the survivor's published edge order. -/
def triangleVertex : Fin 3 → Fin 3 → Fin 15 := ![![0, 3, 6], ![1, 8, 12], ![9, 11, 14]]

private def cycleLeft : Fin 3 → Fin 15 := ![2, 4, 7]
private def cycleRight : Fin 3 → Fin 15 := ![5, 13, 10]

private def edgeSlot (p : Fin 3 → Fin 3) : Fin 15 → Fin 12 :=
  ![if p 0 = 0 then 3 else 0, if p 1 = 0 then 4 else 1, 6,
    if p 0 = 1 then 3 else 0, 8, 7, if p 0 = 2 then 3 else 0, 10,
    if p 1 = 1 then 4 else 1, if p 2 = 0 then 5 else 2, 11,
    if p 2 = 1 then 5 else 2, if p 1 = 2 then 4 else 1, 9, if p 2 = 2 then 5 else 2]

private def edgeClass : Fin 15 → Fin 9 := ![0, 1, 3, 0, 5, 4, 0, 7, 1, 2, 8, 2, 1, 6, 2]

private def slotClass : Fin 12 → Fin 9 := ![0, 1, 2, 0, 1, 2, 3, 4, 5, 6, 7, 8]

private theorem edgeClass_proper : ∀ u v,
    (representativeConflict 7).Adj u v → edgeClass u ≠ edgeClass v := by decide +kernel

private theorem class_of_slot : ∀ p v, slotClass (edgeSlot p v) = edgeClass v := by
  decide +kernel

private theorem edgeSlot_proper (p : Fin 3 → Fin 3) (u v : Fin 15)
    (h : (representativeConflict 7).Adj u v) : edgeSlot p u ≠ edgeSlot p v := by
  intro he
  exact edgeClass_proper u v h (by rw [← class_of_slot p u, ← class_of_slot p v, he])

private theorem edgeSlot_triangle : ∀ (p : Fin 3 → Fin 3) t i,
    edgeSlot p (triangleVertex t i) = if p t = i then leftoverSlot t else mergedSlot t := by
  decide +kernel

private theorem edgeSlot_left : ∀ (p : Fin 3 → Fin 3) t,
    edgeSlot p (cycleLeft t) = leftSlot t := by decide

private theorem edgeSlot_right : ∀ (p : Fin 3 → Fin 3) t,
    edgeSlot p (cycleRight t) = rightSlot t := by decide

private theorem edge_exhaustive : ∀ v,
    (∃ t i, triangleVertex t i = v) ∨ (∃ t, cycleLeft t = v) ∨ (∃ t, cycleRight t = v) := by
  decide

/-- Exact six-lists on the order-ten survivor admit a proper coloring when
the palette has at most fourteen colors, each independent triangle has empty
common intersection, and the three specified exterior pairs have disjoint lists. -/
private theorem survivor_color_of_disjoint_cycle_lists (L : Fin 15 → Finset C)
    (hsize : ∀ v, (L v).card = 6) (hpot : (univ.biUnion L).card ≤ 14)
    (hno : ∀ t, ¬ ∃ c, ∀ i, c ∈ L (triangleVertex t i))
    (h₂₅ : Disjoint (L 2) (L 5)) (h₄₁₃ : Disjoint (L 4) (L 13))
    (h₇₁₀ : Disjoint (L 7) (L 10)) :
    ∃ x : Fin 15 → C, (∀ v, x v ∈ L v) ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  let A (t i : Fin 3) := L (triangleVertex t i)
  have hA (t : Fin 3) : ((A t 0 ∪ A t 1) ∪ A t 2).card ≤ 14 :=
    (Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (list_subset_total L _) (list_subset_total L _))
      (list_subset_total L _))).trans hpot
  obtain ⟨p, hp, hs, hu, h9⟩ := select_pairs A (fun t i => hsize (triangleVertex t i)) hA hno
  let M := chosen A p
  let N (t : Fin 3) := A t (p t)
  let B := L ∘ cycleLeft
  let D := L ∘ cycleRight
  have hBD (t : Fin 3) : Disjoint (B t) (D t) := by
    fin_cases t
    · exact h₂₅
    · exact h₄₁₃
    · exact h₇₁₀
  have ht (t : Fin 3) : (M t ∪ N t).card = 6 + (M t).card :=
    twoLists_card (A t) (fun i => hsize (triangleVertex t i)) (hno t) (p t)
  have h7 (t : Fin 3) : 7 ≤ (M t ∪ N t).card := by
    have h := hp t
    change 1 ≤ (M t).card at h
    have ht' := ht t
    omega
  have h8 (t r : Fin 3) (htr : t ≠ r) : 8 ≤ (M t ∪ N t).card ∨ 8 ≤ (M r ∪ N r).card := by
    have ht' := ht t
    have hr' := ht r
    have h : 2 ≤ (M t).card ∨ 2 ≤ (M r).card := hs t r htr
    omega
  obtain ⟨x, hinj, hx⟩ :=
    twelve_slot_sdr M N B D (merged_sdr M hp hs hu)
      (fun t => hsize (triangleVertex t (p t))) (fun t => hsize (cycleLeft t))
      (fun t => hsize (cycleRight t)) hBD h7 h8 h9
  refine ⟨x ∘ edgeSlot p, ?_, fun u v huv => hinj.ne (edgeSlot_proper p u v huv)⟩
  intro v
  rcases edge_exhaustive v with ⟨t, i, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · change x (edgeSlot p (triangleVertex t i)) ∈ A t i
    rw [edgeSlot_triangle]
    split_ifs with hi
    · subst i
      simpa only [slotLists_leftover] using hx (leftoverSlot t)
    · have hm : x (mergedSlot t) ∈ pair (A t) (p t) := by
        simpa only [slotLists_merged, M, chosen] using hx (mergedSlot t)
      exact mem_pair.mp hm i (Ne.symm hi)
  · change x (edgeSlot p (cycleLeft t)) ∈ B t
    rw [edgeSlot_left]
    simpa only [slotLists_left] using hx (leftSlot t)
  · change x (edgeSlot p (cycleRight t)) ∈ D t
    rw [edgeSlot_right]
    simpa only [slotLists_right] using hx (rightSlot t)

end DisjointCycleLists
end D5.S3.Combinatorics.Graph.Coloring.Knor

namespace D5.S3.Combinatorics.Graph.Coloring.Knor
namespace DisjointCycleLists

open Finset

/-- The cyclic order of the six exterior edge labels in the compatibility graph. -/
def exteriorCycleEdge : Fin 6 → Fin 15 := ![2, 5, 10, 7, 4, 13]

private theorem exterior_cycle_exact : ∀ i j,
    (exteriorCycleEdge i ≠ exteriorCycleEdge j ∧
      ¬ (representativeConflict 7).Adj (exteriorCycleEdge i) (exteriorCycleEdge j)) ↔
        j = i + 1 ∨ i = j + 1 := by
  decide +kernel

/-- Exact-six Small Pot input on the pinned survivor, with the full cycle hypothesis. -/
theorem survivor_fin14_of_disjoint_exterior_cycle (L : Fin 15 → Finset (Fin 14))
    (hsize : ∀ v, (L v).card = 6)
    (hno : ∀ t, (L (triangleVertex t 0) ∩ L (triangleVertex t 1) ∩
      L (triangleVertex t 2)) = ∅)
    (hcycle : ∀ i, Disjoint (L (exteriorCycleEdge i)) (L (exteriorCycleEdge (i + 1)))) :
    ∃ x : Fin 15 → Fin 14, (∀ v, x v ∈ L v) ∧
      ∀ u v, (representativeConflict 7).Adj u v → x u ≠ x v := by
  have hpot : (univ.biUnion L).card ≤ 14 := by
    simpa using Finset.card_le_univ (univ.biUnion L)
  apply survivor_color_of_disjoint_cycle_lists L hsize hpot
  · rintro t ⟨c, hc⟩
    have hm := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hc 0, hc 1⟩, hc 2⟩
    rw [hno t] at hm
    exact Finset.notMem_empty c hm
  · exact hcycle 0
  · exact hcycle 4
  · exact (hcycle 2).symm

end DisjointCycleLists
end D5.S3.Combinatorics.Graph.Coloring.Knor
