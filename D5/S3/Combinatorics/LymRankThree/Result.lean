/- GID: D5/S3/Combinatorics/LymRankThree/Result
   generality: G
   mirror-B: D5/B/S3/Combinatorics/LymRankThree/Result
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The minimum LYM weight for maximal antichains of rank at most three tends to one half. -/

import D5.S3.Combinatorics.LymRankThree.Construction
import D5.S3.Combinatorics.LymRankThree.LowerBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Powerset

/-! The minimum LYM weight for maximal antichains of rank at most three tends to one half. -/

noncomputable section

namespace D5.S3.Combinatorics.LymRankThree

open Finset
open scoped BigOperators Classical

variable {V : Type*} [DecidableEq V] [Fintype V]
variable {F : Finset (Finset V)}

section Relabel

variable {W : Type*}

omit [DecidableEq V] [Fintype V] in
private theorem rankThreeMaximal_map (hF : RankThreeMaximal F) (e : V ≃ W) :
    RankThreeMaximal (F.map e.finsetCongr.toEmbedding) where
  antichain := by
    intro s t hs ht hst
    obtain ⟨s', hs', rfl⟩ := mem_map.mp hs
    obtain ⟨t', ht', rfl⟩ := mem_map.mp ht
    exact congrArg e.finsetCongr (hF.antichain hs' ht' (map_subset_map.mp hst))
  comparable s := by
    obtain ⟨t, ht, hcomp⟩ := hF.comparable (e.finsetCongr.symm s)
    refine ⟨e.finsetCongr t, mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
    have he : (e.finsetCongr.symm s).map e.toEmbedding = s :=
      e.finsetCongr.apply_symm_apply s
    rcases hcomp with h | h
    · exact Or.inl (he ▸ map_subset_map.mpr h)
    · exact Or.inr (he ▸ map_subset_map.mpr h)
  card_le_three := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hs
    simpa only [Equiv.toEmbedding_apply, Equiv.finsetCongr_apply, card_map] using
      hF.card_le_three ht

omit [DecidableEq V] in
private theorem lymWeight_map [Fintype W] (e : V ≃ W) :
    lymWeight (F.map e.finsetCongr.toEmbedding) = lymWeight F := by
  rw [lymWeight, lymWeight, sum_map, ← Fintype.card_congr e]
  simp only [Equiv.toEmbedding_apply, Equiv.finsetCongr_apply, card_map]

end Relabel

/-- Every maximal antichain on `V` whose members have size at most three. -/
private def rankThreeFamilies (V : Type*) [Fintype V] : Finset (Finset (Finset V)) :=
  univ.filter RankThreeMaximal

omit [DecidableEq V] in
@[simp] private theorem mem_rankThreeFamilies {H : Finset (Finset V)} :
    H ∈ rankThreeFamilies V ↔ RankThreeMaximal H := by
  simp [rankThreeFamilies]

private theorem rankThreeFamilies_nonempty (V : Type*) [Fintype V] :
    (rankThreeFamilies V).Nonempty :=
  ⟨{∅}, mem_rankThreeFamilies.mpr singleton_empty_rankThreeMaximal⟩

/-- The attained minimum LYM weight over all maximal antichains of rank at most three. -/
def minLymWeight (V : Type*) [Fintype V] : ℝ :=
  (rankThreeFamilies V).inf' (rankThreeFamilies_nonempty V) lymWeight

private theorem minLymWeight_attained (V : Type*) [Fintype V] :
    ∃ H : Finset (Finset V), RankThreeMaximal H ∧ minLymWeight V = lymWeight H := by
  obtain ⟨H, hH, hmin⟩ := (rankThreeFamilies V).exists_mem_eq_inf'
    (rankThreeFamilies_nonempty V) lymWeight
  exact ⟨H, mem_rankThreeFamilies.mp hH, hmin⟩

omit [DecidableEq V] in
private theorem minLymWeight_le (hF : RankThreeMaximal F) :
    minLymWeight V ≤ lymWeight F :=
  inf'_le lymWeight (mem_rankThreeFamilies.mpr hF)

private theorem minLymWeight_fin_succ_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / 2 - 1 / ((n : ℝ) + 1) ≤ minLymWeight (Fin (n + 1)) ∧
      minLymWeight (Fin (n + 1)) ≤ 1 / 2 + 3 / ((n : ℝ) - 1) := by
  constructor
  · obtain ⟨H, hH, hmin⟩ := minLymWeight_attained (Fin (n + 1))
    rw [hmin]
    have hN : 3 ≤ Fintype.card (Fin (n + 1)) := by rw [Fintype.card_fin]; omega
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
      lymWeight_ge_half_sub_inv hH hN
  · let e := Fintype.equivFinOfCardEq (balancedFamily_ground_card n)
    have h := rankThreeMaximal_map (balancedFamily_rankThreeMaximal hn) e
    calc
      minLymWeight (Fin (n + 1)) ≤ lymWeight ((balancedFamily n).map e.finsetCongr.toEmbedding) :=
        minLymWeight_le h
      _ = lymWeight (balancedFamily n) := lymWeight_map e
      _ ≤ 1 / 2 + 3 / ((n : ℝ) - 1) := balancedFamily_lymWeight_le hn

open Filter
open scoped Topology

private theorem tendsto_minLymWeight_fin_succ :
    Tendsto (fun n : ℕ => minLymWeight (Fin (n + 1))) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlower :
      Tendsto (fun n : ℕ => (1 : ℝ) / 2 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hden : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have hupper :
      Tendsto (fun n : ℕ => (1 : ℝ) / 2 + 3 / ((n : ℝ) - 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hquot : Tendsto (fun n : ℕ => (3 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [add_zero] using tendsto_const_nhds.add hquot
  exact hlower.squeeze' hupper
    ((eventually_ge_atTop 2).mono fun _ hn => (minLymWeight_fin_succ_bounds hn).1)
    ((eventually_ge_atTop 2).mono fun _ hn => (minLymWeight_fin_succ_bounds hn).2)

/-- The asymptotic minimum LYM weight for maximal antichains of rank at most three. -/
theorem tendsto_minLymWeight_fin :
    Tendsto (fun n : ℕ => minLymWeight (Fin n)) atTop (𝓝 (1 / 2 : ℝ)) :=
  (tendsto_add_atTop_iff_nat 1).mp tendsto_minLymWeight_fin_succ

end D5.S3.Combinatorics.LymRankThree
