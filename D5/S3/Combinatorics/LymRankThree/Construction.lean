/- GID: D5/S3/Combinatorics/LymRankThree/Construction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/LymRankThree/Construction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The balanced tripartite maximal antichain supplies the finite upper bound. -/

import D5.S3.Combinatorics.LymRankThree.Family
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Cast

/-! The balanced tripartite maximal antichain supplies the finite upper bound. -/

namespace D5.S3.Combinatorics.LymRankThree

open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- The first two parts are indexed by the summands, and the third is `none`. -/
abbrev TripartiteVertex (a b : ℕ) := Option (Fin a ⊕ Fin b)

private def leftVertex (a b : ℕ) : Fin a ↪ TripartiteVertex a b :=
  Function.Embedding.inl.trans Function.Embedding.some

private def rightVertex (a b : ℕ) : Fin b ↪ TripartiteVertex a b :=
  Function.Embedding.inr.trans Function.Embedding.some

private def partPairs {I : Type*} [Fintype I] (f : I ↪ V) : Finset (Finset V) :=
  (powersetCard 2 (univ : Finset I)).map (mapEmbedding f).toEmbedding

private theorem mem_partPairs_iff {I : Type*} [DecidableEq I] [Fintype I]
    (f : I ↪ V) {s : Finset V} :
    s ∈ partPairs f ↔ ∃ x y : I, x ≠ y ∧ s = {f x, f y} := by
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    exact ⟨x, y, hxy, by simp⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact mem_map.mpr ⟨{x, y},
      mem_powersetCard.mpr ⟨subset_univ _, card_pair_eq_two_iff.mpr hxy⟩, by simp⟩

private theorem card_of_mem_partPairs {I : Type*} [Fintype I]
    (f : I ↪ V) {s : Finset V} (hs : s ∈ partPairs f) : s.card = 2 := by
  obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
  exact (card_map f).trans (mem_powersetCard.mp ht).2

private def transversal {a b : ℕ} (i : Fin a) (j : Fin b) :
    Finset (TripartiteVertex a b) :=
  {none, leftVertex a b i, rightVertex a b j}

@[simp] private theorem left_mem_transversal {a b : ℕ} {i i' : Fin a} {j : Fin b} :
    leftVertex a b i' ∈ transversal i j ↔ i' = i := by
  simp [transversal, leftVertex, rightVertex]

@[simp] private theorem right_mem_transversal {a b : ℕ} {i : Fin a} {j j' : Fin b} :
    rightVertex a b j' ∈ transversal i j ↔ j' = j := by
  simp [transversal, leftVertex, rightVertex]

private theorem card_transversal {a b : ℕ} (i : Fin a) (j : Fin b) :
    (transversal i j).card = 3 := by
  apply card_eq_three.mpr
  refine ⟨none, leftVertex a b i, rightVertex a b j, ?_, ?_, ?_, rfl⟩ <;>
    simp [leftVertex, rightVertex]

private def transversalEmbedding (a b : ℕ) : Fin a × Fin b ↪ Finset (TripartiteVertex a b) where
  toFun p := transversal p.1 p.2
  inj' := by
    intro p q h
    change transversal p.1 p.2 = transversal q.1 q.2 at h
    have hi : leftVertex a b p.1 ∈ transversal p.1 p.2 := left_mem_transversal.mpr rfl
    have hj : rightVertex a b p.2 ∈ transversal p.1 p.2 := right_mem_transversal.mpr rfl
    rw [h] at hi hj
    exact Prod.ext (left_mem_transversal.mp hi) (right_mem_transversal.mp hj)

private def transversals (a b : ℕ) : Finset (Finset (TripartiteVertex a b)) :=
  univ.map (transversalEmbedding a b)

private theorem mem_transversals_iff {a b : ℕ} {s : Finset (TripartiteVertex a b)} :
    s ∈ transversals a b ↔ ∃ (i : Fin a) (j : Fin b), s = transversal i j := by
  constructor
  · intro hs
    obtain ⟨⟨i, j⟩, _, h⟩ := mem_map.mp hs
    exact ⟨i, j, h.symm⟩
  · rintro ⟨i, j, rfl⟩
    exact mem_map.mpr ⟨(i, j), mem_univ _, rfl⟩

private def withinPartPairs (a b : ℕ) : Finset (Finset (TripartiteVertex a b)) :=
  partPairs (leftVertex a b) ∪ partPairs (rightVertex a b)

/-- The within-part pairs and the triples meeting all three parts. -/
private def tripartiteFamily (a b : ℕ) : Finset (Finset (TripartiteVertex a b)) :=
  withinPartPairs a b ∪ transversals a b

private theorem card_of_mem_withinPartPairs {a b : ℕ} {s : Finset (TripartiteVertex a b)}
    (hs : s ∈ withinPartPairs a b) : s.card = 2 := by
  rcases mem_union.mp hs with hl | hr
  · exact card_of_mem_partPairs _ hl
  · exact card_of_mem_partPairs _ hr

private theorem card_of_mem_transversals {a b : ℕ} {s : Finset (TripartiteVertex a b)}
    (hs : s ∈ transversals a b) : s.card = 3 := by
  obtain ⟨i, j, rfl⟩ := mem_transversals_iff.mp hs
  exact card_transversal i j

private theorem withinPartPair_not_subset_transversal {a b : ℕ}
    {s t : Finset (TripartiteVertex a b)}
    (hs : s ∈ withinPartPairs a b) (ht : t ∈ transversals a b) : ¬ s ⊆ t := by
  obtain ⟨i, j, rfl⟩ := mem_transversals_iff.mp ht
  intro hst
  rcases mem_union.mp hs with hl | hr
  · obtain ⟨x, y, hxy, rfl⟩ := (mem_partPairs_iff (leftVertex a b)).mp hl
    have hx : leftVertex a b x ∈ transversal i j := hst (by simp)
    have hy : leftVertex a b y ∈ transversal i j := hst (by simp)
    exact hxy ((left_mem_transversal.mp hx).trans (left_mem_transversal.mp hy).symm)
  · obtain ⟨x, y, hxy, rfl⟩ := (mem_partPairs_iff (rightVertex a b)).mp hr
    have hx : rightVertex a b x ∈ transversal i j := hst (by simp)
    have hy : rightVertex a b y ∈ transversal i j := hst (by simp)
    exact hxy ((right_mem_transversal.mp hx).trans (right_mem_transversal.mp hy).symm)

private theorem exists_part_representative {I : Type*} [DecidableEq I] [Fintype I]
    (f : I ↪ V) (i₀ : I) {s : Finset V}
    (h : ∀ t ∈ partPairs f, ¬ t ⊆ s) :
    ∃ i : I, ∀ j : I, f j ∈ s → j = i := by
  classical
  by_cases hs : ∃ i : I, f i ∈ s
  · obtain ⟨i, hi⟩ := hs
    refine ⟨i, fun j hj => ?_⟩
    by_contra hji
    exact h {f j, f i} ((mem_partPairs_iff f).mpr ⟨j, i, hji, rfl⟩)
      (insert_subset_iff.mpr ⟨hj, singleton_subset_iff.mpr hi⟩)
  · exact ⟨i₀, fun j hj => (hs ⟨j, hj⟩).elim⟩

private theorem tripartiteFamily_rankThreeMaximal {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    RankThreeMaximal (tripartiteFamily a b) where
  antichain := by
    intro s t hs ht hst
    rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp ht with ht | ht
    · exact eq_of_subset_of_card_le hst (by
        rw [card_of_mem_withinPartPairs hs, card_of_mem_withinPartPairs ht])
    · exact (withinPartPair_not_subset_transversal hs ht hst).elim
    · have hle := card_le_card hst
      rw [card_of_mem_transversals hs, card_of_mem_withinPartPairs ht] at hle
      omega
    · exact eq_of_subset_of_card_le hst (by
        rw [card_of_mem_transversals hs, card_of_mem_transversals ht])
  comparable := by
    intro s
    by_cases hPair : ∃ t ∈ withinPartPairs a b, t ⊆ s
    · obtain ⟨t, ht, hts⟩ := hPair
      exact ⟨t, mem_union_left _ ht, Or.inr hts⟩
    · obtain ⟨i, hi⟩ := exists_part_representative (leftVertex a b) ⟨0, ha⟩
        (fun t ht hts => hPair ⟨t, mem_union_left _ ht, hts⟩)
      obtain ⟨j, hj⟩ := exists_part_representative (rightVertex a b) ⟨0, hb⟩
        (fun t ht hts => hPair ⟨t, mem_union_right _ ht, hts⟩)
      refine ⟨transversal i j, mem_union_right _ (mem_transversals_iff.mpr ⟨i, j, rfl⟩),
        Or.inl ?_⟩
      intro v hv
      cases v with
      | none => exact mem_insert_self _ _
      | some v =>
        cases v with
        | inl x => exact left_mem_transversal.mpr (hi x hv)
        | inr y => exact right_mem_transversal.mpr (hj y hv)
  card_le_three := by
    intro s hs
    rcases mem_union.mp hs with hs | hs
    · rw [card_of_mem_withinPartPairs hs]
      decide
    · exact (card_of_mem_transversals hs).le

/-- The two large parts total `n` vertices. The ground set has `n + 1` vertices. -/
def balancedFamily (n : ℕ) : Finset (Finset (TripartiteVertex (n / 2) ((n + 1) / 2))) :=
  tripartiteFamily (n / 2) ((n + 1) / 2)

theorem balancedFamily_rankThreeMaximal {n : ℕ} (hn : 2 ≤ n) :
    RankThreeMaximal (balancedFamily n) :=
  tripartiteFamily_rankThreeMaximal (by omega) (by omega)

private theorem disjoint_leftPairs_rightPairs (a b : ℕ) :
    Disjoint (partPairs (leftVertex a b)) (partPairs (rightVertex a b)) := by
  apply Finset.disjoint_left.mpr
  intro s hl hr
  obtain ⟨i, i', _, rfl⟩ := (mem_partPairs_iff (leftVertex a b)).mp hl
  obtain ⟨j, j', _, h⟩ := (mem_partPairs_iff (rightVertex a b)).mp hr
  have hi : leftVertex a b i ∈ ({leftVertex a b i, leftVertex a b i'} :
      Finset (TripartiteVertex a b)) := by simp
  rw [h] at hi
  simpa [leftVertex, rightVertex] using hi

private theorem disjoint_withinPartPairs_transversals (a b : ℕ) :
    Disjoint (withinPartPairs a b) (transversals a b) :=
  Finset.disjoint_left.mpr fun _ hs ht =>
    withinPartPair_not_subset_transversal hs ht Subset.rfl

private theorem card_withinPartPairs (a b : ℕ) :
    (withinPartPairs a b).card = a.choose 2 + b.choose 2 := by
  rw [withinPartPairs, card_union_of_disjoint (disjoint_leftPairs_rightPairs a b)]
  simp only [partPairs, card_map, card_powersetCard, card_univ, Fintype.card_fin]

private theorem card_transversals (a b : ℕ) : (transversals a b).card = a * b := by
  simp only [transversals, card_map, card_univ, Fintype.card_prod, Fintype.card_fin]

private theorem sum_lym_of_uniform_rank [Fintype V] (H : Finset (Finset V))
    {k : ℕ} (h : ∀ s ∈ H, s.card = k) :
    (∑ s ∈ H, (1 : ℝ) / (Fintype.card V).choose s.card) =
      (H.card : ℝ) / (Fintype.card V).choose k := by
  calc
    _ = ∑ _s ∈ H, (1 : ℝ) / (Fintype.card V).choose k := by
      apply sum_congr rfl
      intro s hs
      rw [h s hs]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one_div]

private theorem tripartiteFamily_lymWeight (a b : ℕ) :
    lymWeight (tripartiteFamily a b) =
      ((a.choose 2 + b.choose 2 : ℕ) : ℝ) / (a + b + 1).choose 2 +
        ((a * b : ℕ) : ℝ) / (a + b + 1).choose 3 := by
  rw [lymWeight, tripartiteFamily, sum_union (disjoint_withinPartPairs_transversals a b),
    sum_lym_of_uniform_rank (withinPartPairs a b) (fun _ => card_of_mem_withinPartPairs),
    sum_lym_of_uniform_rank (transversals a b) (fun _ => card_of_mem_transversals),
    card_withinPartPairs, card_transversals]
  simp only [TripartiteVertex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]

theorem balancedFamily_ground_card (n : ℕ) :
    Fintype.card (TripartiteVertex (n / 2) ((n + 1) / 2)) = n + 1 := by
  simp only [TripartiteVertex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

private theorem cast_succ_choose_three (n : ℕ) :
    ((n + 1).choose 3 : ℝ) = ((n : ℝ) + 1) * n * ((n : ℝ) - 1) / 6 := by
  have h : ((n : ℝ) + 1) * (n.choose 2 : ℝ) = ((n + 1).choose 3 : ℝ) * 3 := by
    exact_mod_cast Nat.add_one_mul_choose_eq n 2
  rw [Nat.cast_choose_two ℝ n] at h
  linear_combination -h / 3

theorem balancedFamily_lymWeight_le {n : ℕ} (hn : 2 ≤ n) :
    lymWeight (balancedFamily n) ≤ 1 / 2 + 3 / ((n : ℝ) - 1) := by
  let a : ℕ := n / 2
  let b : ℕ := (n + 1) / 2
  have hab : a + b = n := by dsimp [a, b]; omega
  have hb₁ : a ≤ b := by dsimp [a, b]; omega
  have hb₂ : b ≤ a + 1 := by dsimp [a, b]; omega
  have hsum : (a : ℝ) + b = n := by exact_mod_cast hab
  have hdiff₀ : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hb₁)
  have hdiff₁ : (b : ℝ) - a ≤ 1 := by
    have h : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hb₂
    linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  have hnp : 0 < (n : ℝ) + 1 := by linarith
  have hprod : 0 < ((n : ℝ) + 1) * n := mul_pos hnp hn₀
  change lymWeight (tripartiteFamily a b) ≤ _
  rw [tripartiteFamily_lymWeight, hab]
  push_cast
  rw [Nat.cast_choose_two ℝ a, Nat.cast_choose_two ℝ b,
    Nat.cast_choose_two ℝ (n + 1), cast_succ_choose_three]
  push_cast
  have hPairs : ((a : ℝ) * ((a : ℝ) - 1) / 2 + (b : ℝ) * ((b : ℝ) - 1) / 2) /
      (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2) ≤ 1 / 2 := by
    have hden : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) / 2 := by
      apply div_pos (mul_pos hnp (by linarith))
      norm_num
    apply (div_le_iff₀ hden).mpr
    have hsq := mul_nonneg hdiff₀ (sub_nonneg.mpr hdiff₁)
    nlinarith [congrArg (fun x : ℝ => x ^ 2) hsum]
  have hTriples : (a : ℝ) * b / (((n : ℝ) + 1) * n * ((n : ℝ) - 1) / 6) ≤
      3 / ((n : ℝ) - 1) := by
    have hnum : (a : ℝ) * b * 6 ≤ 3 * (((n : ℝ) + 1) * n) := by
      nlinarith [sq_nonneg ((a : ℝ) - b), congrArg (fun x : ℝ => x ^ 2) hsum]
    calc
      _ = ((a : ℝ) * b * 6 / (((n : ℝ) + 1) * n)) / ((n : ℝ) - 1) := by
        field_simp [ne_of_gt hnp, ne_of_gt hn₀, ne_of_gt hn₁] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hprod).mpr hnum) hn₁.le
  exact add_le_add hPairs hTriples

end D5.S3.Combinatorics.LymRankThree
