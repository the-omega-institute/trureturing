module

public import D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimensionExactFour
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Exact excess at adjacency dimension four for budgets of at least eight

For the uniform range of Remark 7.4 (Khan, Hayat and Haidar,
arXiv:2612.29991v1), the join repair bound is attained by the graph family
from Theorem 7.2.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
namespace ExactFour

open Finset

abbrev Vertex (r : ℕ) := Fin r × Fin 3

/-- The graph H₄,ᵣ of Theorem 7.2. Column zero consists of its row vertices xᵢ. -/
def H4r (r : ℕ) : SimpleGraph (Vertex r) where
  Adj v w := v.1 ≠ w.1 ∧ (v.2 ≠ w.2 ∨ (v.2 = 0 ∧ w.2 = 0))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun hc => Or.inl hc.symm)
    (fun hc => Or.inr ⟨hc.2, hc.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (r : ℕ) : DecidableRel (H4r r).Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 ≠ w.1 ∧ (v.2 ≠ w.2 ∨ (v.2 = 0 ∧ w.2 = 0))))

private def cols : Finset (Fin 3) := univ.erase 0

private theorem mem_cols (c : Fin 3) : c ∈ cols ↔ c ≠ 0 := by simp [cols]

private theorem cols_card : cols.card = 2 := by decide

/-- The two nonzero columns used as a 4-adjacency generator. -/
private def H4rSet (r : ℕ) : Finset (Vertex r) := univ ×ˢ cols

private theorem H4rSet_card (r : ℕ) : (H4rSet r).card = 2 * r := by
  rw [H4rSet, card_product, cols_card, card_univ, Fintype.card_fin, Nat.mul_comm]

private theorem distance_on_column {r : ℕ} {k i : Fin r} {c a : Fin 3} (hc : c ≠ 0) :
    adjDistance (H4r r) (k, c) (i, a) =
      if k = i ∧ c = a then 0 else if k ≠ i ∧ c ≠ a then 1 else 2 := by
  simp [adjDistance, H4r, Prod.mk.injEq, hc]

private theorem mem_basis {r : ℕ} (k : Fin r) (c : Fin 3) :
    (k, c) ∈ H4rSet r ↔ c ≠ 0 := by
  simp [H4rSet, mem_cols]

private theorem mem_basis_distinguishers {r : ℕ} {k i j : Fin r} {c a b : Fin 3} :
    (k, c) ∈ distinguishers (H4r r) (H4rSet r) (i, a) (j, b) ↔
      c ≠ 0 ∧ (adjDistance (H4r r) (k, c) (i, a) ≠
        adjDistance (H4r r) (k, c) (j, b)) := by
  rw [distinguishers, mem_filter, mem_basis]

private theorem card_two_rows {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    (({i, j} : Finset (Fin r)) ×ˢ cols).card = 4 := by
  rw [card_product, card_insert_of_notMem (by simpa using hij), card_singleton, cols_card]

/-- Exactly one column distinguishes a basis vertex from its row's column-zero vertex. -/
private theorem H4r_basis_apex_same_row_count {r : ℕ} {i : Fin r} {a : Fin 3} (ha : a ≠ 0) :
    (distinguishers (H4r r) (H4rSet r) (i, a) (i, 0)).card = r := by
  suffices h : distinguishers (H4r r) (H4rSet r) (i, a) (i, 0) =
      univ ×ˢ {a} by rw [h, card_product, card_singleton, Nat.mul_one, card_univ, Fintype.card_fin]
  ext ⟨k, c⟩
  rw [mem_basis_distinguishers, mem_product]
  by_cases hc : c = 0
  · simp [hc, ha.symm]
  · rw [distance_on_column hc, distance_on_column hc]
    by_cases hki : k = i <;> by_cases hca : c = a <;> simp [hc, hki, hca, ha]

/-- A basis vertex and a column-zero vertex in distinct rows have r + 1 distinguishers. -/
private theorem H4r_basis_apex_distinct_rows_count {r : ℕ} {i j : Fin r} {a : Fin 3}
    (ha : a ≠ 0) (hij : i ≠ j) :
    (distinguishers (H4r r) (H4rSet r) (i, a) (j, 0)).card = r + 1 := by
  let sameColumn := (univ.erase j) ×ˢ ({a} : Finset (Fin 3))
  let otherColumn := ({i, j} : Finset (Fin r)) ×ˢ (cols.erase a)
  have h : distinguishers (H4r r) (H4rSet r) (i, a) (j, 0) =
      sameColumn ∪ otherColumn := by
    ext ⟨k, c⟩
    simp only [sameColumn, otherColumn, mem_union, mem_product, mem_erase, mem_univ,
      and_true, mem_singleton, mem_insert, mem_cols, mem_basis_distinguishers]
    by_cases hc : c = 0
    · simp [hc, ha.symm]
    · rw [distance_on_column hc, distance_on_column hc]
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        by_cases hca : c = a <;> simp_all
  have hdisj : Disjoint sameColumn otherColumn := by
    rw [disjoint_left]
    rintro ⟨k, c⟩ hk hk'
    exact (mem_erase.mp (mem_product.mp hk').2).1 (mem_singleton.mp (mem_product.mp hk).2)
  have hp : a ∈ cols := (mem_cols a).mpr ha
  rw [h, card_union_of_disjoint hdisj]
  simp only [sameColumn, otherColumn, card_product, card_erase_of_mem (mem_univ j),
    card_erase_of_mem hp, cols_card, card_univ, Fintype.card_fin, card_singleton, Nat.mul_one,
    card_insert_of_notMem (show i ∉ ({j} : Finset (Fin r)) by simpa using hij)]
  have := j.isLt
  omega

private theorem column_eq_or_eq {a b c : Fin 3} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hc : c ≠ 0) : c = a ∨ c = b := by
  revert a b c
  decide

/-- Two basis vertices in the same row and different columns are distinguished by all of S. -/
private theorem H4r_basis_basis_same_row_count {r : ℕ} {i : Fin r} {a b : Fin 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    (distinguishers (H4r r) (H4rSet r) (i, a) (i, b)).card = 2 * r := by
  suffices h : distinguishers (H4r r) (H4rSet r) (i, a) (i, b) = H4rSet r by
    rw [h, H4rSet_card]
  ext ⟨k, c⟩
  rw [mem_basis_distinguishers, mem_basis, and_iff_left_iff_imp]
  intro hc
  rw [distance_on_column hc, distance_on_column hc]
  rcases column_eq_or_eq ha hb hab hc with hca | hcb
  · subst c
    by_cases hki : k = i <;> simp [hki, hab]
  · subst c
    by_cases hki : k = i <;> simp [hki, hab.symm]

/-- Two vertices in the same column are distinguished by the two nonzero vertices in each row. -/
private theorem H4r_same_column_count {r : ℕ} {i j : Fin r} {a : Fin 3}
    (hij : i ≠ j) :
    (distinguishers (H4r r) (H4rSet r) (i, a) (j, a)).card = 4 := by
  suffices h : distinguishers (H4r r) (H4rSet r) (i, a) (j, a) =
      {i, j} ×ˢ cols by rw [h, card_two_rows hij]
  ext ⟨k, c⟩
  simp only [mem_basis_distinguishers, mem_product, mem_cols]
  by_cases hc : c = 0
  · simp [hc]
  · rw [distance_on_column hc, distance_on_column hc]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hca : c = a <;> simp_all

/-- With distinct rows and columns, each column contributes all but the other endpoint's row. -/
private theorem H4r_basis_basis_distinct_count {r : ℕ} {i j : Fin r} {a b : Fin 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hij : i ≠ j) (hab : a ≠ b) :
    (distinguishers (H4r r) (H4rSet r) (i, a) (j, b)).card = 2 * (r - 1) := by
  let leftColumn := (univ.erase j) ×ˢ ({a} : Finset (Fin 3))
  let rightColumn := (univ.erase i) ×ˢ ({b} : Finset (Fin 3))
  have h : distinguishers (H4r r) (H4rSet r) (i, a) (j, b) =
      leftColumn ∪ rightColumn := by
    ext ⟨k, c⟩
    simp only [leftColumn, rightColumn, mem_union, mem_product, mem_erase, mem_univ,
      and_true, mem_singleton, mem_basis_distinguishers]
    by_cases hc : c = 0
    · simp [hc, ha.symm, hb.symm]
    · rw [distance_on_column hc, distance_on_column hc]
      rcases column_eq_or_eq ha hb hab hc with hca | hcb
      · subst c
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
      · subst c
        have hba := hab.symm
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
  have hdisj : Disjoint leftColumn rightColumn := by
    rw [disjoint_left]
    rintro ⟨k, c⟩ hk hk'
    exact hab ((mem_singleton.mp (mem_product.mp hk).2).symm.trans
      (mem_singleton.mp (mem_product.mp hk').2))
  rw [h, card_union_of_disjoint hdisj]
  simp [leftColumn, rightColumn, two_mul]

private theorem distinguishers_comm {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) (x y : V) :
    distinguishers G T x y = distinguishers G T y x := by
  ext v
  simp only [distinguishers, mem_filter]
  exact and_congr_right fun _ => ne_comm

/-- The article's two nonzero columns form a 4-adjacency generator. -/
private theorem H4rSet_generator {r : ℕ} (hr : 4 ≤ r) : Generator (H4r r) 4 (H4rSet r) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hne
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hij : i ≠ j := fun h => hne (by rw [h])
      rw [H4r_same_column_count hij]
    · rw [distinguishers_comm (H4r r) (H4rSet r) (i, 0) (j, b)]
      by_cases hij : j = i
      · subst j
        rw [H4r_basis_apex_same_row_count hb]
        exact hr
      · rw [H4r_basis_apex_distinct_rows_count hb hij]
        omega
  · by_cases hb : b = 0
    · subst b
      by_cases hij : i = j
      · subst j
        rw [H4r_basis_apex_same_row_count ha]
        exact hr
      · rw [H4r_basis_apex_distinct_rows_count ha hij]
        omega
    · by_cases hij : i = j
      · subst j
        have hab : a ≠ b := fun h => hne (by rw [h])
        rw [H4r_basis_basis_same_row_count ha hb hab]
        omega
      · by_cases hab : a = b
        · subst b
          rw [H4r_same_column_count hij]
        · rw [H4r_basis_basis_distinct_count ha hb hij hab]
          omega

/-- Every vertex has at least three vertices outside its open neighborhood. -/
private theorem H4r_outside_card {r : ℕ} (hr : 4 ≤ r) (v : Vertex r) :
    3 ≤ (outside (H4r r) univ v).card := by
  rcases v with ⟨i, a⟩
  by_cases ha : a = 0
  · subst a
    let row : Finset (Vertex r) := {i} ×ˢ univ
    have hsub : row ⊆ outside (H4r r) univ (i, 0) := by
      rintro ⟨k, c⟩ hk
      have hki : k = i := (mem_singleton.mp (mem_product.mp hk).1)
      simp [outside, H4r, hki]
    have hc : row.card = 3 := by simp [row]
    exact hc.ge.trans (card_le_card hsub)
  · let col : Finset (Vertex r) := univ ×ˢ {a}
    have hsub : col ⊆ outside (H4r r) univ (i, a) := by
      rintro ⟨k, c⟩ hc
      have hca : c = a := (mem_singleton.mp (mem_product.mp hc).2)
      simp [outside, H4r, hca, ha]
    have hc : col.card = r := by simp [col]
    have h := card_le_card hsub
    omega

theorem H4r_join_generator {r : ℕ} (hr : 4 ≤ r) :
    Generator (joinOne (H4r r)) 4 univ := by
  rw [univ_option, generator_join_iff]
  constructor
  · intro x y hxy
    exact (H4rSet_generator hr x y hxy).trans
      (card_le_card (filter_subset_filter _ (subset_univ _)))
  · intro v
    have h := H4r_outside_card hr v
    omega

open D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin (completeJoin)

private theorem join_adj_some_some {V : Type*} (G : SimpleGraph V) (x y : V) :
    (joinOne G).Adj (some x) (some y) ↔ G.Adj x y := by
  simp [joinOne, completeJoin, completeBipartiteGraph]

private theorem join_adj_some_none {V : Type*} (G : SimpleGraph V) (x : V) :
    (joinOne G).Adj (some x) none := by
  simp [joinOne, completeJoin, completeBipartiteGraph]

/-- For the new universal vertex and xᵢ, precisely the new vertex and row i distinguish. -/
private theorem H4r_apex_row_distinguishers {r : ℕ} (i : Fin r) :
    distinguishers (joinOne (H4r r)) univ none (some (i, 0)) =
      (({i} : Finset (Fin r)) ×ˢ (univ : Finset (Fin 3))).insertNone := by
  ext z
  cases z with
  | none =>
    simp only [distinguishers, mem_filter, mem_univ, true_and, none_mem_insertNone, iff_true]
    simp [adjDistance]
  | some z =>
    rcases z with ⟨k, c⟩
    simp only [distinguishers, mem_filter, mem_univ, true_and, some_mem_insertNone,
      mem_product, mem_singleton, and_true]
    rw [show adjDistance (joinOne (H4r r)) (some (k, c)) none = 1 by
      simp [adjDistance, join_adj_some_none]]
    simp only [adjDistance, Option.some.injEq, Prod.mk.injEq, join_adj_some_some]
    change (1 ≠ (if k = i ∧ c = 0 then 0 else
      if k ≠ i ∧ (c ≠ 0 ∨ c = 0 ∧ (0 : Fin 3) = 0) then 1 else 2)) ↔ k = i
    by_cases hki : k = i <;> by_cases hc : c = 0 <;> simp [hki, hc]

private theorem H4r_apex_row_count {r : ℕ} (i : Fin r) :
    (distinguishers (joinOne (H4r r)) univ none (some (i, 0))).card = 4 := by
  rw [H4r_apex_row_distinguishers i, card_insertNone, card_product, card_singleton,
    card_univ, Fintype.card_fin]

/-- Every feasible generator of the join contains every vertex, forced row by row. -/
theorem H4r_join_generator_eq_univ {r : ℕ} (hr : 4 ≤ r) {T : Finset (Option (Vertex r))}
    (hT : Generator (joinOne (H4r r)) 4 T) : T = univ := by
  have hrow (i : Fin r) :
      distinguishers (joinOne (H4r r)) univ none (some (i, 0)) ⊆ T := by
    have hsub : distinguishers (joinOne (H4r r)) T none (some (i, 0)) ⊆
        distinguishers (joinOne (H4r r)) univ none (some (i, 0)) :=
      filter_subset_filter _ (subset_univ T)
    have hcard := hT none (some (i, 0)) (by simp)
    have hcompare := (H4r_apex_row_count i).le.trans hcard
    rw [← eq_of_subset_of_card_le hsub hcompare]
    exact filter_subset _ _
  refine eq_univ_of_forall fun z => ?_
  cases z with
  | none =>
    let i : Fin r := ⟨0, by omega⟩
    apply hrow i
    rw [H4r_apex_row_distinguishers]
    simp
  | some v =>
    apply hrow v.1
    rw [H4r_apex_row_distinguishers]
    simp

theorem H4r_join_adim {r : ℕ} (hr : 4 ≤ r) :
    adim (joinOne (H4r r)) 4 = ((3 * r + 1 : ℕ) : ℕ∞) := by
  have he := adim_eq_card (joinOne (H4r r)) (H4r_join_generator hr)
    (fun T hT => card_le_card (H4r_join_generator_eq_univ hr hT).symm.le)
  simpa [Fintype.card_prod, Nat.mul_comm] using he

theorem H4r_adim {r : ℕ} (hr : 4 ≤ r) :
    adim (H4r r) 4 = ((2 * r : ℕ) : ℕ∞) := by
  have hle := adim_le_card (H4r r) (H4rSet_generator hr)
  rw [H4rSet_card] at hle
  obtain ⟨t, u, ht, hu, hb⟩ := adim_join_four_size (H4r r) ⟨univ, H4r_join_generator hr⟩
  rw [ht] at hle ⊢
  have ht' : t ≤ 2 * r := by exact_mod_cast hle
  have hu' : u = 3 * r + 1 := by
    rw [H4r_join_adim hr] at hu
    exact_mod_cast hu.symm
  rw [hu', max_def] at hb
  have he : t = 2 * r := by
    split at hb <;> omega
  exact_mod_cast he

private theorem H4r_excess {r : ℕ} (hr : 4 ≤ r) :
    adim (joinOne (H4r r)) 4 - adim (H4r r) 4 = ((r + 1 : ℕ) : ℕ∞) := by
  rw [H4r_join_adim hr, H4r_adim hr]
  rw [← ENat.natCast_sub, show 3 * r + 1 - 2 * r = r + 1 by omega]

private theorem uniform_excess_upper {V : Type*} [Finite V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {s : ℕ} (hs : 8 ≤ s) (ht : adim H 4 ≤ (s : ℕ∞))
    (hf : ∃ T, Generator (joinOne H) 4 T) :
    adim (joinOne H) 4 - adim H 4 ≤ ((1 + s / 2 : ℕ) : ℕ∞) := by
  obtain ⟨t, u, ht', hu, hb⟩ := adim_join_four_size H hf
  rw [ht'] at ht
  have hts := ENat.natCast_le_natCast.mp ht
  have hmax : max 4 (1 + t / 2) ≤ 1 + s / 2 := max_le (by omega) (by omega)
  have hbound := hb.trans (Nat.add_le_add_left hmax t)
  rw [ht', hu, ← ENat.natCast_sub]
  exact ENat.natCast_le_natCast.mpr (by omega)

/-- At a budget of at least eight, `H4r (s / 2)` attains the maximum feasible excess. -/
theorem excessValues_isGreatest_uniform {s : ℕ} (hs : 8 ≤ s) :
    IsGreatest (ExcessValues s) ((1 + s / 2 : ℕ) : ℕ∞) := by
  have hr : 4 ≤ s / 2 := by omega
  have hV : Nonempty (Vertex (s / 2)) := ⟨(⟨0, by omega⟩, 0)⟩
  refine ⟨⟨Vertex (s / 2), inferInstance, hV, inferInstance, H4r (s / 2), inferInstance,
    ⟨univ, H4r_join_generator hr⟩, ?_, ?_⟩, ?_⟩
  · rw [H4r_adim hr]
    exact_mod_cast (show 2 * (s / 2) ≤ s by omega)
  · rw [H4r_excess hr]
    congr 1
    omega
  · rintro e ⟨V, _, _, _, H, _, hf, ht, rfl⟩
    exact uniform_excess_upper H hs ht hf

/-- The exact uniform branch of Remark 7.4. -/
theorem E4_uniform {s : ℕ} (hs : 8 ≤ s) :
    E4 s = ((1 + s / 2 : ℕ) : ℕ∞) :=
  (excessValues_isGreatest_uniform hs).csSup_eq

end ExactFour
end D5.S3.Combinatorics.Graph.Distances.JoinAdjacencyDimension
