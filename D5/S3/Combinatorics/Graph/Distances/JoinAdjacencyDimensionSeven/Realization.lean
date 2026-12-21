/- GID: D5/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/JoinAdjacencyDimensionSeven/Realization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A family of five-point blocks yields a feasible join whose generators must contain every block vertex. -/

module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum

public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.Seven

abbrev GadgetVertex := Fin 7 × Fin 6

/-- The row-column graph with one distinguished column and `c` other columns. -/
def rowColumnGraph (r c : ℕ) : SimpleGraph (Fin r × Fin (c + 1)) where
  Adj v w := v.1 ≠ w.1 ∧ (v.2 ≠ w.2 ∨ (v.2 = 0 ∧ w.2 = 0))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun hc => Or.inl hc.symm)
    (fun hc => Or.inr ⟨hc.2, hc.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (r c : ℕ) : DecidableRel (rowColumnGraph r c).Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 ≠ w.1 ∧ (v.2 ≠ w.2 ∨ (v.2 = 0 ∧ w.2 = 0))))

/-- Vertices in different rows are adjacent unless they share a nonzero column. -/
def H77 : SimpleGraph GadgetVertex := rowColumnGraph 7 5

instance : DecidableRel H77.Adj := inferInstanceAs (DecidableRel (rowColumnGraph 7 5).Adj)

section

variable {r c : ℕ}

private theorem rowColumn_outside_card (x : Fin r × Fin (c + 1)) :
    c + 1 ≤ (outside (rowColumnGraph r c) Finset.univ x).card := by
  let row : Fin (c + 1) ↪ Fin r × Fin (c + 1) := ⟨(x.1, ·), fun _ _ h => congrArg Prod.snd h⟩
  have h : Finset.univ.map row ⊆ outside (rowColumnGraph r c) Finset.univ x := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => h.1 rfl⟩
  simpa using Finset.card_le_card h

private theorem rowColumn_distinguishers_comm (x y : Fin r × Fin (c + 1)) :
    distinguishers (rowColumnGraph r c) Finset.univ x y =
      distinguishers (rowColumnGraph r c) Finset.univ y x := by
  ext z
  simp [distinguishers, ne_comm]

private theorem same_row_distinguishers (x y : Fin r × Fin (c + 1))
    (hne : x ≠ y) (hrow : x.1 = y.1) (hy : y.2 ≠ 0) :
    r + 1 ≤ (distinguishers (rowColumnGraph r c) Finset.univ x y).card := by
  have hcol : x.2 ≠ y.2 := fun h => hne (Prod.ext hrow h)
  let col : Fin r ↪ Fin r × Fin (c + 1) := ⟨(·, y.2), fun _ _ h => congrArg Prod.fst h⟩
  let C := (Finset.univ.erase x.1).map col
  have hxC : x ∉ C := by
    intro hx
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_erase.mp hi).1 (congrArg Prod.fst he)
  have hyC : y ∉ C := by
    intro hy'
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hy'
    exact (Finset.mem_erase.mp hi).1 ((congrArg Prod.fst he).trans hrow.symm)
  have hsub : insert x (insert y C) ⊆ distinguishers (rowColumnGraph r c) Finset.univ x y := by
    intro z hz
    rw [mem_distinguishers_iff (rowColumnGraph r c) hne]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    rcases Finset.mem_insert.mp hz with rfl | hz
    · simp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hz
    have hir := (Finset.mem_erase.mp hi).1
    exact Or.inr (Or.inl ⟨⟨Ne.symm hir, Or.inl hcol⟩, fun h => hy (h.2.resolve_left (fun hn => hn rfl)).1⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa [hne] using hxC),
    Finset.card_insert_of_notMem hyC] at hcard
  have hc : C.card = r - 1 := by simp [C, Finset.card_erase_of_mem]
  rw [hc] at hcard
  have hr : 0 < r := Nat.zero_lt_of_lt x.1.isLt
  omega

private theorem different_row_distinguishers (x y : Fin r × Fin (c + 1))
    (hrow : x.1 ≠ y.1) :
    2 * c ≤ (distinguishers (rowColumnGraph r c) Finset.univ x y).card := by
  let row (i : Fin r) : Fin (c + 1) ↪ Fin r × Fin (c + 1) :=
    ⟨(i, ·), fun _ _ h => congrArg Prod.snd h⟩
  let side (u v : Fin r × Fin (c + 1)) := (Finset.univ.erase v.2).map (row u.1)
  have hcard (u v : Fin r × Fin (c + 1)) : (side u v).card = c := by
    simp [side, Finset.card_erase_of_mem]
  have hside (u v : Fin r × Fin (c + 1)) (huv : u.1 ≠ v.1) :
      side u v ⊆ distinguishers (rowColumnGraph r c) Finset.univ u v := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hz
    have hc := (Finset.mem_erase.mp hj).1
    rw [mem_distinguishers_iff (rowColumnGraph r c) (fun h => huv (congrArg Prod.fst h))]
    exact ⟨Finset.mem_univ _, Or.inr (Or.inr
      ⟨⟨huv.symm, Or.inl hc.symm⟩, fun h => h.1 rfl⟩)⟩
  have hdis : Disjoint (side x y) (side y x) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hz'
    have he : row x.1 i = row y.1 j := hi.trans hj.symm
    have hs := congrArg Prod.fst he
    exact hrow hs
  have hsub : side x y ∪ side y x ⊆ distinguishers (rowColumnGraph r c) Finset.univ x y := by
    rw [Finset.union_subset_iff]
    exact ⟨hside x y hrow, (rowColumn_distinguishers_comm y x) ▸ hside y x hrow.symm⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, hcard, hcard] at h
  omega

/-- The same-row witnesses are the endpoints and the other rows in a nonzero column.
For different rows, each endpoint row supplies all columns except the opposite endpoint's. -/
private theorem rowColumn_distinguishers_card (x y : Fin r × Fin (c + 1)) (hne : x ≠ y) :
    min (r + 1) (2 * c) ≤ (distinguishers (rowColumnGraph r c) Finset.univ x y).card := by
  by_cases hr : x.1 = y.1
  · by_cases hy : y.2 = 0
    · have hx : x.2 ≠ 0 := fun h => hne (Prod.ext hr (h.trans hy.symm))
      rw [rowColumn_distinguishers_comm]
      exact (min_le_left _ _).trans (same_row_distinguishers y x hne.symm hr.symm hx)
    · exact (min_le_left _ _).trans (same_row_distinguishers x y hne hr hy)
  · exact (min_le_right _ _).trans (different_row_distinguishers x y hr)

end

abbrev Point (m : ℕ) := Fin m × GadgetVertex
abbrev Vertex (m : ℕ) (B : Type*) := Point m ⊕ B

variable {m : ℕ} {B : Type*}

private def edge (blocks : B → Finset (Point m)) : Vertex m B → Vertex m B → Prop
  | .inl p, .inl q => p.1 ≠ q.1 ∨ H77.Adj p.2 q.2
  | .inl p, .inr b => p ∉ blocks b
  | .inr b, .inl p => p ∉ blocks b
  | .inr b, .inr c => b ≠ c

/-- Completely join the gadgets on the left, and add a clique indexed by the blocks on the right. -/
def realization (blocks : B → Finset (Point m)) : SimpleGraph (Vertex m B) where
  Adj := edge blocks
  symm := ⟨by
    intro v w h
    cases v <;> cases w
    · exact h.elim (fun hn => Or.inl hn.symm) (fun ha => Or.inr (H77.adj_symm ha))
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro v h
    cases v
    · exact h.elim (fun hn => hn rfl) (fun ha => H77.irrefl ha)
    · exact h rfl⟩

instance [DecidableEq B] (blocks : B → Finset (Point m)) : DecidableRel (realization blocks).Adj
  | .inl p, .inl q => inferInstanceAs (Decidable (p.1 ≠ q.1 ∨ H77.Adj p.2 q.2))
  | .inl p, .inr b => inferInstanceAs (Decidable (p ∉ blocks b))
  | .inr b, .inl p => inferInstanceAs (Decidable (p ∉ blocks b))
  | .inr b, .inr c => inferInstanceAs (Decidable (b ≠ c))

@[simp] private theorem adj_point_point (blocks : B → Finset (Point m)) (p q : Point m) :
    (realization blocks).Adj (.inl p) (.inl q) ↔ p.1 ≠ q.1 ∨ H77.Adj p.2 q.2 := Iff.rfl

@[simp] private theorem adj_point_block (blocks : B → Finset (Point m)) (p : Point m) (b : B) :
    (realization blocks).Adj (.inl p) (.inr b) ↔ p ∉ blocks b := Iff.rfl

@[simp] private theorem adj_block_block (blocks : B → Finset (Point m)) (b c : B) :
    (realization blocks).Adj (.inr b) (.inr c) ↔ b ≠ c := Iff.rfl

/-- All the gadget vertices. -/
def basis (m : ℕ) (B : Type*) : Finset (Vertex m B) :=
  Finset.univ.map Function.Embedding.inl

@[simp] private theorem basis_card : (basis m B).card = 42 * m := by
  simp [basis, Fintype.card_prod, Nat.mul_comm]

@[simp] private theorem point_mem_basis (p : Point m) : Sum.inl p ∈ basis m B := by
  simp [basis]

@[simp] private theorem block_notMem_basis (b : B) : Sum.inr b ∉ basis m B := by
  simp [basis]

/-- There are five points per block, at most one common point per pair of distinct
blocks, and at most one point of each block in each gadget. -/
structure BlockConditions (blocks : B → Finset (Point m)) : Prop where
  card_eq (b : B) : (blocks b).card = 5
  inter_card_le (b c : B) (hne : b ≠ c) : (blocks b ∩ blocks c).card ≤ 1
  at_most_one_per_gadget (b : B) {p q : Point m}
      (hp : p ∈ blocks b) (hq : q ∈ blocks b) (hs : p.1 = q.1) : p = q

private def copy (i : Fin m) : GadgetVertex ↪ Vertex m B where
  toFun v := .inl (i, v)
  inj' := by
    intro v w h
    simpa using h

private theorem copy_mem_map_iff {i j : Fin m} {v : GadgetVertex} {S : Finset GadgetVertex} :
    Sum.inl ((j, v) : Point m) ∈ S.map (copy (B := B) i) ↔ j = i ∧ v ∈ S := by
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp h
    have hp : (i, w) = (j, v) := Sum.inl.inj heq
    have he : w = v := congrArg Prod.snd hp
    exact ⟨(congrArg Prod.fst hp).symm, he ▸ hw⟩
  · rintro ⟨rfl, hv⟩
    exact Finset.mem_map.mpr ⟨v, hv, rfl⟩

variable [DecidableEq B] (blocks : B → Finset (Point m))

private theorem distance_copy (i : Fin m) (p q : GadgetVertex) :
    adjDistance (realization blocks) (Sum.inl (i, p)) (Sum.inl (i, q)) =
      adjDistance H77 p q := by
  simp [adjDistance]

private theorem outside_basis_point (i : Fin m) (v : GadgetVertex) :
    outside (realization blocks) (basis m B) (.inl (i, v)) =
      (outside H77 Finset.univ v).map (copy i) := by
  ext z
  cases z with
  | inl p =>
    obtain ⟨j, w⟩ := p
    rw [copy_mem_map_iff]
    simp [outside]
  | inr b =>
    simp [outside, Finset.mem_map, copy]

private theorem outside_basis_block (b : B) :
    outside (realization blocks) (basis m B) (.inr b) =
      (blocks b).map Function.Embedding.inl := by
  ext z
  cases z <;> simp [outside]

private theorem min_outside_basis_point (i : Fin m) (v : GadgetVertex) :
    6 ≤ (outside (realization blocks) (basis m B) (.inl (i, v))).card := by
  rw [outside_basis_point, Finset.card_map]
  exact rowColumn_outside_card v

private theorem outside_basis_block_card (h : BlockConditions blocks) (b : B) :
    (outside (realization blocks) (basis m B) (.inr b)).card = 5 := by
  rw [outside_basis_block, Finset.card_map, h.card_eq b]

private theorem outside_point_index {i : Fin m} {p : Point m} {v : GadgetVertex}
    (hp : Sum.inl p ∈ outside (realization blocks) (basis m B) (.inl (i, v))) :
    p.1 = i := by
  by_contra hn
  exact (Finset.mem_filter.mp hp).2 (Or.inl hn)

private theorem outside_point_disjoint {i j : Fin m} (p q : GadgetVertex) (hne : i ≠ j) :
    Disjoint (outside (realization blocks) (basis m B) (.inl (i, p)))
      (outside (realization blocks) (basis m B) (.inl (j, q))) := by
  rw [Finset.disjoint_left]
  intro z hz hw
  cases z with
  | inl a =>
    exact hne ((outside_point_index blocks hz).symm.trans (outside_point_index blocks hw))
  | inr b => exact block_notMem_basis b (Finset.mem_filter.mp hz).1

private theorem outside_inter_point_block (h : BlockConditions blocks)
    (i : Fin m) (v : GadgetVertex) (b : B) :
    (outside (realization blocks) (basis m B) (.inl (i, v)) ∩
      outside (realization blocks) (basis m B) (.inr b)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro x hx y hy
  obtain ⟨hx, hx'⟩ := Finset.mem_inter.mp hx
  obtain ⟨hy, hy'⟩ := Finset.mem_inter.mp hy
  cases x with
  | inr c => exact (block_notMem_basis c (Finset.mem_filter.mp hx).1).elim
  | inl p =>
    cases y with
    | inr c => exact (block_notMem_basis c (Finset.mem_filter.mp hy).1).elim
    | inl q =>
      exact congrArg Sum.inl (h.at_most_one_per_gadget b
        (by simpa [outside_basis_block] using hx')
        (by simpa [outside_basis_block] using hy')
        ((outside_point_index blocks hx).trans (outside_point_index blocks hy).symm))

private theorem outside_inter_blocks (h : BlockConditions blocks) (b c : B) (hne : b ≠ c) :
    (outside (realization blocks) (basis m B) (.inr b) ∩
      outside (realization blocks) (basis m B) (.inr c)).card ≤ 1 := by
  have heq : outside (realization blocks) (basis m B) (.inr b) ∩
        outside (realization blocks) (basis m B) (.inr c) =
      (blocks b ∩ blocks c).map Function.Embedding.inl := by
    ext z
    cases z <;> simp [outside_basis_block]
  simpa [heq] using h.inter_card_le b c hne

private theorem card_distinguishers_ge_of_outside {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x y : V) :
    (outside G S x).card + (outside G S y).card ≤
      (distinguishers G S x y).card + 2 * (outside G S x ∩ outside G S y).card := by
  let X := outside G S x
  let Y := outside G S y
  have hd : ∀ u v z, z ∈ outside G S u \ outside G S v →
      adjDistance G z u ≠ adjDistance G z v := by
    intro u v z hz
    obtain ⟨hzu, hzv⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzS, hnu⟩ := Finset.mem_filter.mp hzu
    have ha : G.Adj z v := by
      by_contra hn
      exact hzv (Finset.mem_filter.mpr ⟨hzS, hn⟩)
    have hv : adjDistance G z v = 1 := by simp [adjDistance, ha, ha.ne]
    rw [hv]
    by_cases h : z = u <;> simp [adjDistance, h, hnu]
  have hsub : (X \ Y) ∪ (Y \ X) ⊆ distinguishers G S x y := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1, hd x y z hz⟩
    · exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).1, (hd y x z hz).symm⟩
  have hdis : Disjoint (X \ Y) (Y \ X) := by
    exact Finset.disjoint_left.mpr fun z hzx hzy =>
      (Finset.mem_sdiff.mp hzx).2 (Finset.mem_sdiff.mp hzy).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hc
  have hx := Finset.card_sdiff_add_card_inter X Y
  have hy := Finset.card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at hy
  change X.card + Y.card ≤ _ + 2 * (X ∩ Y).card
  omega

private theorem same_gadget_distinguishers (i : Fin m) (x y : GadgetVertex) (hne : x ≠ y) :
    7 ≤ (distinguishers (realization blocks) (basis m B) (.inl (i, x)) (.inl (i, y))).card := by
  have hsub : (distinguishers H77 Finset.univ x y).map (copy (B := B) i) ⊆
      distinguishers (realization blocks) (basis m B) (.inl (i, x)) (.inl (i, y)) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
    have hd := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨point_mem_basis (i, p), ?_⟩
    change adjDistance (realization blocks) (.inl (i, p)) (.inl (i, x)) ≠
      adjDistance (realization blocks) (.inl (i, p)) (.inl (i, y))
    simpa only [distance_copy] using hd
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map] at hc
  have hseed : 8 ≤ (distinguishers H77 Finset.univ x y).card :=
    rowColumn_distinguishers_card x y hne
  exact (show 7 ≤ 8 by omega).trans (hseed.trans hc)

private theorem basis_generator (h : BlockConditions blocks) :
    Generator (realization blocks) 7 (basis m B) := by
  intro x y hne
  have hcount := card_distinguishers_ge_of_outside (realization blocks) (basis m B) x y
  cases x with
  | inl p =>
    obtain ⟨i, v⟩ := p
    have hv := min_outside_basis_point blocks i v
    cases y with
    | inl q =>
      obtain ⟨j, w⟩ := q
      by_cases hij : i = j
      · subst j
        exact same_gadget_distinguishers blocks i v w (by
          intro heq
          exact hne (by rw [heq]))
      · have hw := min_outside_basis_point blocks j w
        rw [Finset.disjoint_iff_inter_eq_empty.mp (outside_point_disjoint blocks v w hij),
          Finset.card_empty] at hcount
        omega
    | inr b =>
      have hi := outside_inter_point_block blocks h i v b
      have hb := outside_basis_block_card blocks h b
      omega
  | inr b =>
    have hb := outside_basis_block_card blocks h b
    cases y with
    | inl p =>
      obtain ⟨i, v⟩ := p
      have hv := min_outside_basis_point blocks i v
      have hi := outside_inter_point_block blocks h i v b
      rw [Finset.inter_comm] at hcount
      omega
    | inr c =>
      have hi := outside_inter_blocks blocks h b c (fun he => hne (congrArg Sum.inr he))
      have hc := outside_basis_block_card blocks h c
      omega

section FiniteBlocks

variable [Fintype B]

private theorem outside_full_block (b : B) :
    outside (realization blocks) Finset.univ (.inr b) =
      insert (.inr b) ((blocks b).map Function.Embedding.inl) := by
  ext z
  cases z <;> simp [outside]

private theorem outside_full_block_card (h : BlockConditions blocks) (b : B) :
    (outside (realization blocks) Finset.univ (.inr b)).card = 6 := by
  rw [outside_full_block, Finset.card_insert_of_notMem (by simp), Finset.card_map, h.card_eq b]

/-- All original vertices together with the apex give a 7-generator of the join. -/
theorem join_generator (h : BlockConditions blocks) :
    Generator (joinOne (realization blocks)) 7
      (Finset.univ : Finset (Vertex m B)).insertNone := by
  apply (generator_join_iff (realization blocks)).mpr
  refine ⟨fun x y hxy => (basis_generator blocks h x y hxy).trans
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))), ?_⟩
  intro x
  cases x with
  | inl p =>
    obtain ⟨i, v⟩ := p
    have hlo := min_outside_basis_point blocks i v
    have hle := Finset.card_le_card
      (Finset.filter_subset_filter (fun z => ¬ (realization blocks).Adj z (.inl (i, v)))
        (Finset.subset_univ (basis m B)))
    change (outside (realization blocks) (basis m B) (.inl (i, v))).card ≤
      (outside (realization blocks) Finset.univ (.inl (i, v))).card at hle
    omega
  | inr b =>
    rw [outside_full_block_card blocks h b]

open D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin (completeJoin)

private theorem full_apex_distinguishers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    distinguishers (joinOne G) Finset.univ none (some x) =
      (outside G Finset.univ x).insertNone := by
  have hna : ∀ z : V, (joinOne G).Adj none (some z) := by
    intro z
    simp [joinOne, completeJoin, completeBipartiteGraph]
  have hs : ∀ z : V, (joinOne G).Adj (some z) (some x) ↔ G.Adj z x := by
    intro z
    simp [joinOne, completeJoin, completeBipartiteGraph]
  ext z
  simp only [distinguishers, Finset.mem_filter, Finset.mem_univ, true_and]
  cases z with
  | none => simp [adjDistance, hna x]
  | some z =>
    have hzn := (joinOne G).adj_symm (hna z)
    simp only [Finset.some_mem_insertNone, outside, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases heq : z = x
    · subst z
      simp [adjDistance, hzn]
    · by_cases ha : G.Adj z x <;> simp [adjDistance, hzn, heq, hs z, ha]

/-- The apex and the block vertex, together with its five block points,
are precisely the vertices distinguishing the apex from that block vertex. -/
private theorem designated_distinguishers (b : B) :
    distinguishers (joinOne (realization blocks)) Finset.univ none (some (.inr b)) =
      (insert (.inr b) ((blocks b).map Function.Embedding.inl)).insertNone := by
  rw [full_apex_distinguishers, outside_full_block]

private theorem designated_distinguishers_card (h : BlockConditions blocks) (b : B) :
    (distinguishers (joinOne (realization blocks)) Finset.univ none (some (.inr b))).card = 7 := by
  rw [full_apex_distinguishers, Finset.card_insertNone, outside_full_block_card blocks h b]

/-- Since there are exactly seven, every one of the designated distinguishers is forced. -/
private theorem designated_subset (h : BlockConditions blocks) (b : B)
    {T : Finset (Option (Vertex m B))} (hT : Generator (joinOne (realization blocks)) 7 T) :
    (insert (.inr b) ((blocks b).map Function.Embedding.inl)).insertNone ⊆ T := by
  have hsub := Finset.filter_subset_filter
    (fun z => adjDistance (joinOne (realization blocks)) z none ≠
      adjDistance (joinOne (realization blocks)) z (some (.inr b)))
    (Finset.subset_univ T)
  change distinguishers (joinOne (realization blocks)) T none (some (.inr b)) ⊆
    distinguishers (joinOne (realization blocks)) Finset.univ none (some (.inr b)) at hsub
  have hsize := hT none (some (.inr b)) (by simp)
  have heq := Finset.eq_of_subset_of_card_le hsub
    ((designated_distinguishers_card blocks h b).le.trans hsize)
  rw [← designated_distinguishers blocks b, ← heq]
  exact Finset.filter_subset _ _

private theorem block_vertex_forced (h : BlockConditions blocks) (b : B)
    {T : Finset (Option (Vertex m B))} (hT : Generator (joinOne (realization blocks)) 7 T) :
    some (.inr b) ∈ T :=
  designated_subset blocks h b hT (by simp)

private theorem apex_forced [Nonempty B] (h : BlockConditions blocks)
    {T : Finset (Option (Vertex m B))} (hT : Generator (joinOne (realization blocks)) 7 T) :
    none ∈ T := by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact designated_subset blocks h b hT (by simp)

private def blockEmbedding (m : ℕ) (B : Type*) : B ↪ Vertex m B :=
  Function.Embedding.inr

private theorem join_generator_card_lower [Nonempty B] (h : BlockConditions blocks)
    {T : Finset (Option (Vertex m B))} (hT : Generator (joinOne (realization blocks)) 7 T) :
    Fintype.card B + 1 ≤ T.card := by
  have hsub : ((Finset.univ : Finset B).map (blockEmbedding m B)).insertNone ⊆ T := by
    intro z hz
    cases z with
    | none => exact apex_forced blocks h hT
    | some z =>
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp (Finset.some_mem_insertNone.mp hz)
      exact block_vertex_forced blocks h b hT
  simpa using Finset.card_le_card hsub

omit [Fintype B] in
theorem adim_base_le (h : BlockConditions blocks) :
    adim (realization blocks) 7 ≤ ((42 * m : ℕ) : ℕ∞) := by
  simpa using adim_le_card (realization blocks) (basis_generator blocks h)

/-- A nonempty family of blocks gives the finite lower bound for join excess. -/
theorem adim_excess_ge [Nonempty B] (h : BlockConditions blocks) :
    ((Fintype.card B + 1 - 42 * m : ℕ) : ℕ∞) ≤
      adim (joinOne (realization blocks)) 7 - adim (realization blocks) 7 := by
  obtain ⟨S, hS, hs⟩ := exists_basis (realization blocks) ⟨basis m B, basis_generator blocks h⟩
  obtain ⟨T, hT, ht⟩ := exists_basis (joinOne (realization blocks))
    ⟨Finset.univ.insertNone, join_generator blocks h⟩
  have hbase : S.card ≤ 42 * m := by
    have hle := adim_base_le blocks h
    rw [hs] at hle
    exact_mod_cast hle
  have hjoin := join_generator_card_lower blocks h hT
  rw [hs, ht, ← ENat.natCast_sub]
  exact_mod_cast (show Fintype.card B + 1 - 42 * m ≤ T.card - S.card by omega)

end FiniteBlocks

instance (F : Finset (Finset (Point m))) : DecidableEq (↥F) :=
  fun b c => decidable_of_iff (b.val = c.val) Subtype.ext_iff.symm

/-- Membership supplies one outside vertex per distinct block of the input family. -/
abbrev familyBlocks (F : Finset (Finset (Point m))) (b : ↥F) : Finset (Point m) := b.val

theorem family_blocks_conditions (F : Finset (Finset (Point m)))
    (hcard : ∀ L ∈ F, L.card = 5)
    (hinter : ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).card ≤ 1)
    (hgadget : ∀ L ∈ F, ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q) :
    BlockConditions (familyBlocks F) := by
  exact ⟨fun b => hcard b.val b.property,
    fun b c hne => hinter b.val b.property c.val c.property (hne ∘ Subtype.ext),
    fun b p q hp hq hij => hgadget b.val b.property p hp q hq hij⟩

end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension.Seven
