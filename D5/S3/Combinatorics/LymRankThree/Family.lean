/- GID: D5/S3/Combinatorics/LymRankThree/Family
   generality: G
   mirror-B: D5/B/S3/Combinatorics/LymRankThree/Family
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Maximal antichains of rank at most three, LYM weight, and the graph on active vertices. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Maximal antichains of rank at most three, LYM weight, and the graph on active vertices. -/

namespace D5.S3.Combinatorics.LymRankThree

open Finset

variable {V : Type*} [DecidableEq V]

/-- Maximality is tested against every subset of the ground type. -/
structure RankThreeMaximal (F : Finset (Finset V)) : Prop where
  antichain : ∀ ⦃s t⦄, s ∈ F → t ∈ F → s ⊆ t → s = t
  comparable : ∀ s : Finset V, ∃ t ∈ F, s ⊆ t ∨ t ⊆ s
  card_le_three : ∀ ⦃s⦄, s ∈ F → s.card ≤ 3

variable {F : Finset (Finset V)}

theorem RankThreeMaximal.eq_singleton_empty (hF : RankThreeMaximal F)
    (h : (∅ : Finset V) ∈ F) : F = {∅} := by
  ext s
  rw [mem_singleton]
  constructor
  · intro hs
    exact (hF.antichain h hs (empty_subset s)).symm
  · rintro rfl
    exact h

theorem singleton_empty_rankThreeMaximal :
    RankThreeMaximal ({∅} : Finset (Finset V)) where
  antichain := by
    intro s t hs ht _
    exact (mem_singleton.mp hs).trans (mem_singleton.mp ht).symm
  comparable s := ⟨∅, mem_singleton_self _, Or.inr (empty_subset s)⟩
  card_le_three := by
    intro s hs
    rw [mem_singleton.mp hs, card_empty]
    decide

private theorem RankThreeMaximal.eq_singleton_of_mem_of_singleton_mem
    (hF : RankThreeMaximal F) {s : Finset V} {v : V}
    (hs : s ∈ F) (hv : v ∈ s) (h : ({v} : Finset V) ∈ F) : s = {v} :=
  (hF.antichain h hs (singleton_subset_iff.mpr hv)).symm

theorem RankThreeMaximal.singleton_vertex_not_mem_of_one_lt_card
    (hF : RankThreeMaximal F) {s : Finset V} {v : V}
    (hs : s ∈ F) (hcard : 1 < s.card) (hv : ({v} : Finset V) ∈ F) :
    v ∉ s := by
  intro hvs
  rw [RankThreeMaximal.eq_singleton_of_mem_of_singleton_mem hF hs hvs hv, card_singleton] at hcard
  exact (lt_irrefl 1) hcard

/-- The vertices left after removing the chosen singleton members. -/
def ActiveVertex (F : Finset (Finset V)) := {v : V // ({v} : Finset V) ∉ F}

private theorem pair_subset {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s) :
    ({x, y} : Finset V) ⊆ s :=
  insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩

/-- Edges are the absent pairs of distinct active vertices. -/
def absentPairGraph (F : Finset (Finset V)) : SimpleGraph (ActiveVertex F) where
  Adj x y := x ≠ y ∧ ({x.val, y.val} : Finset V) ∉ F
  symm := ⟨by
    intro x y h
    exact ⟨Ne.symm h.1, by simpa only [Finset.pair_comm y.val x.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem absentPairGraph_adj_iff {x y : ActiveVertex F} (hxy : x ≠ y) :
    (absentPairGraph F).Adj x y ↔ ({x.val, y.val} : Finset V) ∉ F :=
  ⟨And.right, fun h => ⟨hxy, h⟩⟩

theorem RankThreeMaximal.triple_mem_iff_pairs_absent
    (hF : RankThreeMaximal F) (hEmpty : (∅ : Finset V) ∉ F)
    {s : Finset V} (hcard : s.card = 3)
    (hActive : ∀ x ∈ s, ({x} : Finset V) ∉ F) :
    s ∈ F ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ({x, y} : Finset V) ∉ F := by
  constructor
  · intro hs x hx y hy hxy hp
    have heq := hF.antichain hp hs (pair_subset hx hy)
    have hpCard : ({x, y} : Finset V).card = 2 := card_pair_eq_two_iff.mpr hxy
    rw [heq, hcard] at hpCard
    omega
  · intro hPairs
    obtain ⟨t, ht, hst | hts⟩ := hF.comparable s
    · have hle := hF.card_le_three ht
      rw [← hcard] at hle
      simpa only [eq_of_subset_of_card_le hst hle] using ht
    · by_cases heq : s = t
      · simpa only [heq] using ht
      have hlt : t.card < s.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hts, Ne.symm heq⟩)
      rw [hcard] at hlt
      have hcases : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
      rcases hcases with hzero | hone | htwo
      · exact (hEmpty (card_eq_zero.mp hzero ▸ ht)).elim
      · obtain ⟨x, rfl⟩ := card_eq_one.mp hone
        exact (hActive x (hts (mem_singleton_self x)) ht).elim
      · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp htwo
        exact (hPairs x (hts (by simp)) y (hts (by simp)) hxy ht).elim

theorem RankThreeMaximal.triple_mem_iff_graph_triangle
    (hF : RankThreeMaximal F) (hEmpty : (∅ : Finset V) ∉ F)
    {s : Finset V} (hcard : s.card = 3)
    (hActive : ∀ x ∈ s, ({x} : Finset V) ∉ F) :
    s ∈ F ↔ ∀ (x y : ActiveVertex F), x.val ∈ s → y.val ∈ s → x ≠ y →
      (absentPairGraph F).Adj x y := by
  rw [hF.triple_mem_iff_pairs_absent hEmpty hcard hActive]
  constructor
  · intro hp x y hx hy hxy
    exact (absentPairGraph_adj_iff hxy).mpr (hp x.val hx y.val hy
      (fun h => hxy (Subtype.ext h)))
  · intro hg x hx y hy hxy
    let x' : ActiveVertex F := ⟨x, hActive x hx⟩
    let y' : ActiveVertex F := ⟨y, hActive y hy⟩
    have hxy' : x' ≠ y' := fun h => hxy (congrArg Subtype.val h)
    exact (absentPairGraph_adj_iff hxy').mp (hg x' y' hx hy hxy')

def activeVertexEmbedding (F : Finset (Finset V)) : ActiveVertex F ↪ V :=
  Function.Embedding.subtype _

open scoped BigOperators

/-- LYM weight uses the cardinality of the entire ground type. -/
noncomputable def lymWeight [Fintype V] (F : Finset (Finset V)) : ℝ :=
  ∑ s ∈ F, (1 : ℝ) / (Fintype.card V).choose s.card

theorem lymWeight_singleton_empty [Fintype V] :
    lymWeight ({∅} : Finset (Finset V)) = 1 := by
  simp [lymWeight]

end D5.S3.Combinatorics.LymRankThree
