/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibility
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibility
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: [lit/cicerone2026faultvisibility]
   utility: none
   digest: Original Kneser shortest paths and active triples for fault-tolerant visibility. -/

import D5.S3.Combinatorics.Graph.Kneser.Distance

/-! Omega original.

For distinct nonadjacent pairs in the two-element Kneser graph, the union of the
endpoints is a triple and every shortest path has one middle vertex. The middle
vertices are pairs in the complement of that triple. The outer and mutual
conditions differ only in the number of selected pairs needed to activate a triple.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset

/-- A pair of ground points, viewed as a vertex of the Kneser graph. -/
abbrev Edge (n : ℕ) := Kneser.Vertex n 2
abbrev host (n : ℕ) := Kneser.graph (n := n) (k := 2) (by decide)

variable {n : ℕ}

/-- The two-element subsets of a set, with their original Kneser carrier. -/
def pairs (T : Finset (Fin n)) : Finset (Edge n) :=
  (T.powersetCard 2).attach.map
    ⟨fun (e : ↥(T.powersetCard 2)) => ⟨e.val, (mem_powersetCard.mp e.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun b : Edge n => b.val) h)⟩

@[simp] theorem mem_pairs {T : Finset (Fin n)} {e : Edge n} :
    e ∈ pairs T ↔ e.val ⊆ T := by
  simp only [pairs, mem_map, mem_attach, true_and]
  constructor
  · rintro ⟨a, h⟩
    exact (congrArg (fun b : Edge n => b.val) h) ▸ (mem_powersetCard.mp a.property).1
  · intro he
    exact ⟨⟨e.val, mem_powersetCard.mpr ⟨he, e.property⟩⟩, Subtype.ext rfl⟩

@[simp] theorem card_pairs (T : Finset (Fin n)) :
    (pairs T).card = T.card.choose 2 := by
  simp [pairs]

private theorem union_card_three {a b : Edge n} (hab : a ≠ b) :
    ¬ (host n).Adj a b ↔ (a.val ∪ b.val).card = 3 := by
  change ¬ Disjoint a.val b.val ↔ _
  have hu := card_union_add_card_inter a.val b.val
  have hi : (a.val ∩ b.val).card < 2 := by
    have hs : a.val ∩ b.val ⊂ a.val := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
      intro h
      have hh : a.val ⊆ b.val := h ▸ inter_subset_right
      exact hab (Subtype.ext (eq_of_subset_of_card_le hh (by rw [a.property, b.property])))
    simpa only [a.property] using card_lt_card hs
  rw [a.property, b.property] at hu
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  omega

private theorem endpoint_union_eq {a b : Edge n} {T : Finset (Fin n)}
    (hT : T.card = 3) (ha : a.val ⊆ T) (hb : b.val ⊆ T) (hne : a ≠ b) :
    a.val ∪ b.val = T := by
  have hh := union_subset ha hb
  have hc : 2 < (a.val ∪ b.val).card := by
    have hs : a.val ⊂ a.val ∪ b.val := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, ?_⟩
      intro h
      have hsub : b.val ⊆ a.val := h ▸ (subset_union_right (s₁ := a.val) (s₂ := b.val))
      exact hne (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [a.property, b.property])).symm)
    simpa only [a.property] using card_lt_card hs
  exact eq_of_subset_of_card_le hh (by omega)

private theorem mutual_activation (X : Finset (Edge n)) {T : Finset (Fin n)} (hT : T.card = 3) :
    2 ≤ (X.filter (fun e => e.val ⊆ T)).card ↔
      ∃ a b : Edge n, (a ∈ X ∧ b ∈ X) ∧ a ≠ b ∧ a.val ∪ b.val = T := by
  rw [Nat.succ_le_iff, one_lt_card]
  constructor
  · rintro ⟨a, ha, b, hb, hne⟩
    obtain ⟨ha, haT⟩ := mem_filter.mp ha
    obtain ⟨hb, hbT⟩ := mem_filter.mp hb
    exact ⟨a, b, ⟨ha, hb⟩, hne, endpoint_union_eq hT haT hbT hne⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, hne, rfl⟩
    exact ⟨a, mem_filter.mpr ⟨ha, subset_union_left⟩,
      b, mem_filter.mpr ⟨hb, subset_union_right⟩, hne⟩

private theorem outer_activation (X : Finset (Edge n)) {T : Finset (Fin n)} (hT : T.card = 3) :
    1 ≤ (X.filter (fun e => e.val ⊆ T)).card ↔
      ∃ a b : Edge n, (a ∈ X ∨ b ∈ X) ∧ a ≠ b ∧ a.val ∪ b.val = T := by
  rw [Nat.succ_le_iff, card_pos]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨ha, haT⟩ := mem_filter.mp ha
    have hc : (pairs T).card = 3 := by rw [card_pairs, hT]; decide
    have hx : (pairs T \ {a}).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr (mem_pairs.mpr haT)), hc, card_singleton]
      decide
    obtain ⟨b, hb⟩ := hx
    obtain ⟨hb, hne⟩ := mem_sdiff.mp hb
    have hne : a ≠ b := by simpa [ne_comm] using hne
    exact ⟨a, b, Or.inl ha, hne, endpoint_union_eq hT haT (mem_pairs.mp hb) hne⟩
  · rintro ⟨a, b, hs, _, rfl⟩
    exact hs.elim (fun ha => ⟨a, mem_filter.mpr ⟨ha, subset_union_left⟩⟩)
      (fun hb => ⟨b, mem_filter.mpr ⟨hb, subset_union_right⟩⟩)

private def commonOutside (X : Finset (Edge n)) (a b : Edge n) : Finset (Edge n) :=
  (pairs (Kneser.outside a b)) \ X

@[simp] private theorem mem_commonOutside {X : Finset (Edge n)} {a b w : Edge n} :
    w ∈ commonOutside X a b ↔ (host n).Adj a w ∧ (host n).Adj w b ∧ w ∉ X := by
  rw [commonOutside, mem_sdiff, mem_pairs]
  change (w.val ⊆ univ \ (a.val ∪ b.val) ∧ w ∉ X) ↔
    Disjoint a.val w.val ∧ Disjoint w.val b.val ∧ w ∉ X
  simp only [Finset.subset_iff, mem_sdiff, mem_univ, true_and, mem_union, not_or,
    Finset.disjoint_left]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨fun x ha hw => (h hw).1 ha, fun x hw hb => (h hw).2 hb, hx⟩
  · rintro ⟨ha, hb, hx⟩
    exact ⟨fun x hw => ⟨fun h => ha h hw, hb hw⟩, hx⟩

/-- Number of common neighbors of distinct nonadjacent vertices of the two-element Kneser graph. -/
def commonNeighborCount (n : ℕ) : ℕ := (n - 3).choose 2

/-- The members of the selected family wholly outside a specified ground set. -/
abbrev residual (X : Finset (Edge n)) (T : Finset (Fin n)) : Finset (Edge n) :=
  X.filter fun e => Disjoint e.val T

/-- Every triple containing at least `threshold` selected pairs leaves at most `r`
selected pairs in its complement. -/
def TripleFeasible (X : Finset (Edge n)) (threshold r : ℕ) : Prop :=
  ∀ T : Finset (Fin n), T.card = 3 →
    threshold ≤ (X.filter (fun e => e.val ⊆ T)).card →
    (residual X T).card ≤ r

private theorem common_count (X : Finset (Edge n)) {a b : Edge n}
    (h : (a.val ∪ b.val).card = 3) :
    (commonOutside X a b).card + (X.filter (fun e => Disjoint e.val (a.val ∪ b.val))).card
      = commonNeighborCount n := by
  have hi : pairs (Kneser.outside a b) ∩ X =
      X.filter (fun e => Disjoint e.val (a.val ∪ b.val)) := by
    ext e
    rw [mem_inter, mem_pairs, mem_filter, and_comm]
    simp [Kneser.outside, subset_iff, Finset.disjoint_left]
  have hs := card_sdiff_add_card_inter (pairs (Kneser.outside a b)) X
  rwa [hi, card_pairs, Kneser.outside, card_sdiff_of_subset (subset_univ _), card_univ,
    Fintype.card_fin, h] at hs

private def CommonClear (X : Finset (Edge n)) (k : ℕ) (a b : Edge n) : Prop :=
  k + 1 ≤ (commonOutside X a b).card

private theorem nonadjacent_dist_two (hn : 5 ≤ n) {a b : Edge n}
    (hab : a ≠ b) (hna : ¬ (host n).Adj a b) : (host n).dist a b = 2 := by
  have hT := (union_card_three hab).mp hna
  have hc := common_count (∅ : Finset (Edge n)) hT
  simp only [filter_empty, card_empty, Nat.add_zero] at hc
  have hp : 0 < commonNeighborCount n := Nat.choose_pos (by omega)
  have hpos : 0 < (commonOutside ∅ a b).card := hc ▸ hp
  obtain ⟨w, hw⟩ := card_pos.mp hpos
  obtain ⟨haw, hwb, _⟩ := mem_commonOutside.mp hw
  have hd := SimpleGraph.edist_eq_two_iff.mpr
    ⟨hab, hna,⟨w,((host n).mem_commonNeighbors).mpr ⟨haw, hwb.symm⟩⟩⟩
  simp [SimpleGraph.dist, hd]

/-- The witness family uses the same support convention as ordinary visibility. -/
def ShortestClear (X : Finset (Edge n)) (k : ℕ) (a b : Edge n) : Prop :=
  ∃ p : Fin (k + 1) → (host n).Path a b,
    (∀ i, (p i).val.length = (host n).dist a b) ∧
    (∀ i z, z ∈ (p i).val.support → z ∈ X → z = a ∨ z = b) ∧
    (∀ i j, i ≠ j → ∀ z, z ∈ (p i).val.support → z ∈ (p j).val.support → z = a ∨ z = b)

private theorem two_step_support {a b : Edge n} (p : (host n).Walk a b)
    (hp : p.length = 2) :
    ∃ w, (host n).Adj a w ∧ (host n).Adj w b ∧ p.support = [a, w, b] := by
  cases p with
  | nil => simp at hp
  | cons h p =>
    cases p with
    | nil => simp at hp
    | cons h' p =>
      cases p with
      | nil => exact ⟨_, h, h', rfl⟩
      | cons h'' p => simp at hp

private theorem shortest_clear_iff (hn : 5 ≤ n) (X : Finset (Edge n)) (k : ℕ)
    {a b : Edge n} (hab : a ≠ b) (hna : ¬ (host n).Adj a b) :
    ShortestClear X k a b ↔ CommonClear X k a b := by
  classical
  have hd := nonadjacent_dist_two hn hab hna
  constructor
  · rintro ⟨p, hp, hX, hdis⟩
    have hmid (i) := two_step_support (p i).val ((hp i).trans hd)
    choose w haw hwb hsup using hmid
    have hwa (i) : w i ≠ a := (haw i).ne.symm
    have hwb' (i) : w i ≠ b := (hwb i).ne
    have hmem (i) : w i ∈ (p i).val.support := by rw [hsup]; simp
    have hY (i) : w i ∈ commonOutside X a b := by
      apply mem_commonOutside.mpr ⟨haw i, hwb i, ?_⟩
      intro h
      exact (hX i _ (hmem i) h).elim (hwa i) (hwb' i)
    let f (i : Fin (k+1)) : ↥(commonOutside X a b) := ⟨w i, hY i⟩
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hw : w i = w j := congrArg Subtype.val hij
      have he := hdis i j hne (w i) (hmem i) (hw ▸ hmem j)
      exact he.elim (hwa i) (hwb' i)
    have hcard := Fintype.card_le_of_injective f hf
    simpa only [Fintype.card_fin, Fintype.card_coe, CommonClear] using hcard
  · intro hc
    obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hc
    let e : ↥Y ≃ Fin (k+1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hYc])
    let w (i : Fin (k+1)) : Edge n := (e.symm i).val
    have hwIn (i) : w i ∈ commonOutside X a b := hY (e.symm i).property
    have hw (i) := mem_commonOutside.mp (hwIn i)
    let walk (i) : (host n).Walk a b := .cons (hw i).1 (.cons (hw i).2.1 .nil)
    have hlength (i) : (walk i).length = (host n).dist a b := hd.symm
    let p (i) : (host n).Path a b := ⟨walk i, (walk i).isPath_of_length_eq_dist (hlength i)⟩
    have hsup (i) : (p i).val.support = [a, w i, b] := rfl
    refine ⟨p, hlength, ?_, ?_⟩
    · intro i z hz hzX
      rw [hsup] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact ((hw i).2.2 hzX).elim
      · exact Or.inr rfl
    · intro i j hne z hi hj
      by_contra! hh
      have zi : z = w i := by simpa [hsup, hh.1, hh.2] using hi
      have zj : z = w j := by simpa [hsup, hh.1, hh.2] using hj
      exact hne (e.symm.injective (Subtype.ext (zi.symm.trans zj)))


/-- Every distinct nonadjacent pair with at least one endpoint selected is `k`-clear. -/
def OuterShortest (X : Finset (Edge n)) (k : ℕ) : Prop :=
  ∀ a b : Edge n, (a ∈ X ∨ b ∈ X) → a ≠ b → ¬ (host n).Adj a b → ShortestClear X k a b

/-- Every distinct nonadjacent pair with both endpoints selected is `k`-clear. -/
def MutualShortest (X : Finset (Edge n)) (k : ℕ) : Prop :=
  ∀ a b : Edge n, (a ∈ X ∧ b ∈ X) → a ≠ b → ¬ (host n).Adj a b → ShortestClear X k a b


/-- Count the available middle vertices once for either rule for selecting endpoints. -/
private theorem shortest_bridge (X : Finset (Edge n)) {k r threshold : ℕ}
    (hkr : k + 1 + r = commonNeighborCount n)
    (accept : Edge n → Edge n → Prop)
    (activation : ∀ T : Finset (Fin n), T.card = 3 →
      (threshold ≤ (X.filter fun e => e.val ⊆ T).card ↔
        ∃ a b, accept a b ∧ a ≠ b ∧ a.val ∪ b.val = T)) :
    (∀ a b, accept a b → a ≠ b → ¬ (host n).Adj a b → ShortestClear X k a b) ↔
      TripleFeasible X threshold r := by
  have hn : 5 ≤ n := by
    by_contra! hn
    rw [commonNeighborCount, Nat.choose_eq_zero_of_lt (by omega : n - 3 < 2)] at hkr
    omega
  constructor
  · intro h T hT hactive
    obtain ⟨a, b, hab, hne, rfl⟩ := (activation T hT).mp hactive
    have hna := (union_card_three hne).mpr hT
    have hclear := (shortest_clear_iff hn X k hne hna).mp (h a b hab hne hna)
    have hcount := common_count X hT
    unfold CommonClear at hclear
    change (X.filter fun e => Disjoint e.val (a.val ∪ b.val)).card ≤ r
    omega
  · intro h a b hab hne hna
    have hT := (union_card_three hne).mp hna
    have hbound := h _ hT ((activation _ hT).mpr ⟨a, b, hab, hne, rfl⟩)
    have hcount := common_count X hT
    apply (shortest_clear_iff hn X k hne hna).mpr
    unfold CommonClear
    change (X.filter fun e => Disjoint e.val (a.val ∪ b.val)).card ≤ r at hbound
    omega

/-- Outer visibility activates a triple as soon as it contains one selected pair. -/
theorem outer_shortest_bridge (X : Finset (Edge n)) {k r : ℕ}
    (hkr : k + 1 + r = commonNeighborCount n) :
    OuterShortest X k ↔ TripleFeasible X 1 r :=
  shortest_bridge X hkr (fun a b => a ∈ X ∨ b ∈ X) (fun _ hT => outer_activation X hT)

/-- Mutual visibility activates a triple if it contains two selected pairs. -/
theorem mutual_shortest_bridge (X : Finset (Edge n)) {k r : ℕ}
    (hkr : k + 1 + r = commonNeighborCount n) :
    MutualShortest X k ↔ TripleFeasible X 2 r :=
  shortest_bridge X hkr (fun a b => a ∈ X ∧ b ∈ X) (fun _ hT => mutual_activation X hT)

/-- In the high-fault range, the residual budget defines an admissible fault count
for Cicerone's Problem 1. -/
theorem high_fault_parameters {r : ℕ} (hn : 7 ≤ n) (hvr : 2 * r + 3 ≤ n) :
    let k := commonNeighborCount n - 1 - r
    k + 1 + r = commonNeighborCount n ∧ 1 ≤ k ∧ n ≤ 2 * k + 5 ∧ k < commonNeighborCount n := by
  have hB : n - 3 ≤ commonNeighborCount n := by
    unfold commonNeighborCount
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left (n - 3) (show 2 ≤ n - 3 - 1 by omega)
    rw [Nat.mul_two] at h
    omega
  dsimp only
  omega

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
