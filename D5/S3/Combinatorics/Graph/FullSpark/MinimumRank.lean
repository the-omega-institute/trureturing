/- GID: D5/S3/Combinatorics/Graph/FullSpark/MinimumRank
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/FullSpark/MinimumRank
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exact minimum rank of a combinatorially symmetric full-spark graph matrix. -/

module

public import D5.S3.Combinatorics.Graph.FullSpark.PatternRealization
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! The graph's full-spark minimum rank is zero for an edgeless graph.
Otherwise subtract the largest degree-bounded block surplus parameter from
the number of vertices. -/

@[expose] public section

open Finset

namespace D5.FullSpark

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (K : Type*) [Field K]

/-- Ranks realized by a full-spark matrix with the exact off-diagonal graph pattern. -/
def feasibleRanks : Set ℕ :=
  {r | ∃ A : Matrix V V K, HasGraphPattern G K A ∧ IsFullSpark K A ∧ A.rank = r}

/-- The degree-bounded parameters satisfying all disjoint block inequalities. -/
noncomputable def admissibleNullities : Finset ℕ := by
  classical
  exact (range (Fintype.card V + 1)).filter fun k =>
    (∀ v, k ≤ G.degree v) ∧ BlockInequalities G k

private theorem zero_mem_admissible : 0 ∈ admissibleNullities G := by
  classical
  unfold admissibleNullities
  apply mem_filter.mpr
  exact ⟨mem_range.mpr (Nat.succ_pos _), fun _ => Nat.zero_le _, fun _ _ _ _ => by simp⟩

/-- The largest admissible parameter, using zero as the always-admissible value. -/
noncomputable def maximumNullity : ℕ :=
  (admissibleNullities G).sup id

/-- The proposed numerical rank, with an explicit edgeless branch. -/
noncomputable def minimumRankFormula : ℕ := by
  classical
  exact if G = ⊥ then 0 else Fintype.card V - maximumNullity G

/-- The minimum of the set of ranks of full-spark graph matrices. -/
noncomputable def minimumRank : ℕ := sInf (feasibleRanks G K)

private theorem maximum_admissible : maximumNullity G ∈ admissibleNullities G := by
  obtain ⟨k, hk, he⟩ := exists_mem_eq_sup (admissibleNullities G)
    ⟨0, zero_mem_admissible G⟩ id
  change maximumNullity G = k at he
  rw [he]
  exact hk

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rank_eq_zero_iff_edgeless : 0 ∈ feasibleRanks G K ↔ G = ⊥ := by
  constructor
  · rintro ⟨A, hA, _, hr⟩
    rw [SimpleGraph.eq_bot_iff_forall_not_adj]
    have hdim := A.rank_eq_finrank_span_cols
    rw [hr] at hdim
    have hzero := Submodule.finrank_eq_zero.mp hdim.symm
    intro i j hadj
    have hm : A.col j ∈ Submodule.span K (Set.range A.col) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [hzero, Submodule.mem_bot] at hm
    exact ((hA i j hadj.ne).mpr hadj) (congrFun hm i)
  · intro hg
    refine ⟨0, ?_, ?_, Matrix.rank_zero⟩
    · intro i j _
      simp [hg]
    · intro C hC
      rw [Matrix.rank_zero, card_eq_zero] at hC
      subst C
      exact linearIndependent_empty_type

private theorem feasibleRanks_isLeast [Infinite K] :
    IsLeast (feasibleRanks G K) (minimumRankFormula G) := by
  classical
  unfold minimumRankFormula
  by_cases hG : G = ⊥
  · rw [ite_eq_left hG]
    exact ⟨(rank_eq_zero_iff_edgeless G K).mpr hG, fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right hG]
  have hm := maximum_admissible G
  have hs : (∀ v, maximumNullity G ≤ G.degree v) ∧
      BlockInequalities G (maximumNullity G) := (mem_filter.mp hm).2
  obtain ⟨v, _, _⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  have hlt := (hs.1 v).trans_lt (G.degree_lt_card_verts v)
  have hpos : 0 < Fintype.card V - maximumNullity G := Nat.sub_pos_of_lt hlt
  have hsize : Fintype.card V - maximumNullity G ≤ Fintype.card V := Nat.sub_le _ _
  have heq : Fintype.card V - (Fintype.card V - maximumNullity G) = maximumNullity G := by
    omega
  constructor
  · apply (exists_full_spark_iff G K _ hpos hsize).mpr
    simpa only [heq] using hs
  · intro r hr
    have hreal := hr
    obtain ⟨A, _, _, hAr⟩ := hreal
    have hrpos : 0 < r := by
      by_contra! hz
      have he : r = 0 := Nat.eq_zero_of_le_zero hz
      exact hG ((rank_eq_zero_iff_edgeless G K).mp (he ▸ hr))
    have hrV : r ≤ Fintype.card V := hAr ▸ A.rank_le_card_width
    have hk := (exists_full_spark_iff G K r hrpos hrV).mp hr
    have hmem : Fintype.card V - r ∈ admissibleNullities G :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)), hk⟩
    have hmax : Fintype.card V - r ≤ maximumNullity G := le_sup (f := id) hmem
    omega

/-- Exact full-spark minimum rank over any infinite field, attained by a matrix.
An edgeless graph has rank zero. For every graph with an edge, the rank is
the number of vertices minus the largest admissible nullity. -/
theorem minimum_rank_eq [Infinite K] :
    minimumRank G K = minimumRankFormula G ∧
      IsLeast (feasibleRanks G K) (minimumRankFormula G) := by
  have h := feasibleRanks_isLeast G K
  exact ⟨h.csInf_eq, h⟩

omit [DecidableEq V] in
/-- With at least one edge and an isolated vertex, the only feasible rank is
the number of vertices. -/
theorem feasible_ranks_eq_singleton_of_isolated [Infinite K] (hG : G ≠ ⊥)
    (hiso : ∃ v, G.degree v = 0) : feasibleRanks G K = {Fintype.card V} := by
  classical
  obtain ⟨v, hv⟩ := hiso
  have hmax : maximumNullity G = 0 := by
    have h := (mem_filter.mp (maximum_admissible G)).2.1 v
    omega
  have h := (minimum_rank_eq G K).2
  simp only [minimumRankFormula, ite_eq_right hG, hmax, Nat.sub_zero] at h
  ext r
  constructor
  · intro hr
    have hreal := hr
    obtain ⟨A, _, _, hAr⟩ := hreal
    have hn := h.2 hr
    have hrV : r ≤ Fintype.card V := hAr ▸ A.rank_le_card_width
    exact le_antisymm hrV hn
  · intro hr
    simpa only [Set.mem_singleton_iff.mp hr] using h.1

end D5.FullSpark
