/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingSimplexCodes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The rank bound is the least feature dimension exactly for 2^k - 3 <= N <= 2^k cells. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

/-! Simplex-type codes and the least rank of nonnegative marginal readings.

A column map `f` from the cells to the subsets of `Fin d` defines, for every `u ⊆ Fin d`, the
set `S_u` of cells `a` with `|u ∩ f a|` odd. The sets `S_u` form a linear binary code: `S_∅ = ∅`
and `S_u ∆ S_w = S_(u ∆ w)`. The code covers every cell when no column is empty, and `u ↦ S_u`
is injective when every singleton is a column.

Let `M = 2 ^ d - 1` and let the cells `a < N = M + r` with `r ≤ M` take the columns
`col (a % M + 1)`, where `col` enumerates the subsets of `Fin d` with `col 0 = ∅`. Every
nonempty subset is a column once or twice. For `u ≠ ∅` exactly `2 ^ (d - 1)` subsets `v` meet
`u` oddly, which gives `|S_u|`. For `r = 0, 1, M - 1, M` the sum `∑ S ∈ K, 4 ^ |S|` equals
`1 + 2 ^ (N - 1) * rankFactor N`. Hence for every `k ≥ 2` and `2 ^ k - 3 ≤ N ≤ 2 ^ k` this number
is the least dimension of a real Euclidean space carrying a feature map of a nonnegative
marginal reading of `N` unit-quaternion cells. By the equality case of the rank bound these are
the only `N` for which the number is that least dimension. -/

noncomputable section

open scoped InnerProductSpace Quaternion symmDiff

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws

variable {N d : ℕ}

/-- The symmetric difference of two finite sets has odd size exactly when one of the two sizes
is odd and the other even. -/
private theorem odd_card_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    Odd (s ∆ t).card ↔ (Odd s.card ↔ Even t.card) := by
  have h1 := Finset.card_union_add_card_inter s t
  have h2 : (s ∆ t).card + (s ∩ t).card = (s ∪ t).card := by
    rw [symmDiff_eq_sup_sdiff_inf, Finset.sup_eq_union, Finset.inf_eq_inter]
    exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_union
  have h3 : s.card + t.card = (s ∆ t).card + 2 * (s ∩ t).card := by omega
  rw [← Nat.odd_add, h3, Nat.odd_add]
  simp

/-- The indicator `1` or `0` of an odd intersection `|u ∩ v|`. -/
private def meet (u v : Finset (Fin d)) : ℕ := if Odd (u ∩ v).card then 1 else 0

/-- The code word of `u`: the cells whose column meets `u` in an odd number of points. -/
private def word (f : Fin N → Finset (Fin d)) (u : Finset (Fin d)) : Finset (Fin N) :=
  Finset.univ.filter fun a => Odd (u ∩ f a).card

/-- Code words add: the word of `u ∆ w` is the symmetric difference of the words. -/
private theorem word_symmDiff (f : Fin N → Finset (Fin d)) (u w : Finset (Fin d)) :
    word f (u ∆ w) = word f u ∆ word f w := by
  ext a
  simp only [word, Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Finset.inf_eq_inter, inf_symmDiff_distrib_right, Finset.inf_eq_inter,
    Finset.inf_eq_inter, odd_card_symmDiff, ← Nat.not_odd_iff_even]
  tauto

/-- For `u ≠ ∅` exactly `2 ^ (d - 1)` subsets `v` of `Fin d` meet `u` in an odd number of
points. -/
private theorem card_odd_meet {u : Finset (Fin d)} (hu : u ≠ ∅) :
    (Finset.univ.filter fun v => Odd (u ∩ v).card).card = 2 ^ (d - 1) := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hu
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h => (h ▸ i).elim0
  have hflip : ∀ v : Finset (Fin d), Odd (u ∩ (v ∆ {i})).card ↔ ¬ Odd (u ∩ v).card := by
    intro v
    rw [← Finset.inf_eq_inter, inf_symmDiff_distrib_left, Finset.inf_eq_inter,
      Finset.inf_eq_inter, Finset.inter_singleton_of_mem hi, odd_card_symmDiff,
      Finset.card_singleton, ← Nat.not_odd_iff_even]
    simp
  have heq : (Finset.univ.filter fun v : Finset (Fin d) => Odd (u ∩ v).card).card =
      (Finset.univ.filter fun v : Finset (Fin d) => ¬ Odd (u ∩ v).card).card := by
    refine Finset.card_nbij' (· ∆ {i}) (· ∆ {i}) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rw [hflip]
      exact not_not.mpr hv
    · intro v hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      rwa [hflip]
    · intro v _
      exact symmDiff_symmDiff_cancel_right _ _
    · intro v _
      exact symmDiff_symmDiff_cancel_right _ _
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin d)))) fun v => Odd (u ∩ v).card
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, ← heq] at htot
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [pow_succ] at htot
  simp only [Nat.add_sub_cancel]
  omega

/-- A column map with no empty column, in which every singleton is a column, gives a linear
code covering every cell; if every code word of `u ≠ ∅` has size `A` or `B` according to the
parity of `|u ∩ v₀|` for a fixed `v₀ ≠ ∅`, the sum of `4 ^ |S|` over the code is
`1 + 2 ^ (d - 1) * 4 ^ A + (2 ^ (d - 1) - 1) * 4 ^ B`. -/
private theorem exists_code_of_column (f : Fin N → Finset (Fin d)) (hf : ∀ a, f a ≠ ∅)
    (hs : ∀ i, ∃ a, f a = {i}) {v₀ : Finset (Fin d)} (hv₀ : v₀ ≠ ∅) (A B : ℕ)
    (hsize : ∀ u, u ≠ ∅ → (word f u).card = if Odd (u ∩ v₀).card then A else B) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧
        ∑ S ∈ K, 4 ^ S.card = 1 + 2 ^ (d - 1) * 4 ^ A + (2 ^ (d - 1) - 1) * 4 ^ B := by
  have hw0 : word f ∅ = ∅ := by simp [word]
  have hinj : ∀ u w : Finset (Fin d), word f u = word f w → u = w := by
    intro u w huw
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (fun h => hne (symmDiff_eq_bot.mp h))
    obtain ⟨a, ha⟩ := hs i
    have hmem : a ∈ word f (u ∆ w) := by
      simp only [word, Finset.mem_filter, Finset.mem_univ, true_and, ha,
        Finset.inter_singleton_of_mem hi, Finset.card_singleton]
      exact odd_one
    rw [word_symmDiff, huw, symmDiff_self] at hmem
    exact Finset.notMem_empty a hmem
  refine ⟨Finset.univ.image (word f), Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, hw0⟩, ?_, ?_, ?_⟩
  · intro S hS T hT
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨u ∆ w, Finset.mem_univ _, word_symmDiff f u w⟩
  · intro a
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (hf a)
    refine ⟨word f {i}, Finset.mem_image.mpr ⟨{i}, Finset.mem_univ _, rfl⟩, ?_⟩
    simp only [word, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.singleton_inter_of_mem hi, Finset.card_singleton]
    exact odd_one
  · rw [Finset.sum_image fun u _ w _ h => hinj u w h,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ fun u => Odd (u ∩ v₀).card]
    have hne : ∀ u : Finset (Fin d), Odd (u ∩ v₀).card → u ≠ ∅ := by
      rintro u hu rfl
      simp at hu
    have hodd : (Finset.univ.filter fun u : Finset (Fin d) => Odd (u ∩ v₀).card).card =
        2 ^ (d - 1) := by
      simp_rw [Finset.inter_comm _ v₀]
      exact card_odd_meet hv₀
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Finset (Fin d)))) fun u => Odd (u ∩ v₀).card
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, hodd] at htot
    have h0 : ∅ ∈ Finset.univ.filter fun u : Finset (Fin d) => ¬ Odd (u ∩ v₀).card := by
      simp
    rw [Finset.sum_congr rfl fun u hu => by
        rw [hsize u (hne u (Finset.mem_filter.mp hu).2), ite_eq_left (Finset.mem_filter.mp hu).2],
      Finset.sum_const, hodd, smul_eq_mul, ← Finset.add_sum_erase _ _ h0, hw0,
      Finset.sum_congr rfl fun u hu => by
        rw [hsize u (Finset.ne_of_mem_erase hu),
          ite_eq_right (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2],
      Finset.sum_const, Finset.card_erase_of_mem h0, smul_eq_mul]
    have hd : 1 ≤ d := by
      obtain ⟨i, -⟩ := Finset.nonempty_iff_ne_empty.mpr hv₀
      exact Nat.one_le_iff_ne_zero.mpr fun h => (h ▸ i).elim0
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [pow_succ] at htot
    simp only [Nat.add_sub_cancel] at htot ⊢
    rw [show (Finset.univ.filter fun u : Finset (Fin (e + 1)) => ¬ Odd (u ∩ v₀).card).card =
      2 ^ e by omega]
    simp only [Finset.card_empty, pow_zero]
    ring

/-- An enumeration of the subsets of `Fin d` by `Fin (2 ^ d)` that sends `0` to `∅`. -/
private def enum (d : ℕ) : Fin (2 ^ d) ≃ Finset (Fin d) :=
  let e := (Fintype.equivFinOfCardEq (by simp [Fintype.card_finset])).symm
  e.trans (Equiv.swap (e ⟨0, Nat.two_pow_pos d⟩) ∅)

/-- The subset of `Fin d` with index `j`, and `∅` for `j ≥ 2 ^ d`. -/
private def col (d j : ℕ) : Finset (Fin d) := if h : j < 2 ^ d then enum d ⟨j, h⟩ else ∅

/-- The column with index `0` is empty. -/
private theorem col_zero (d : ℕ) : col d 0 = ∅ := by
  rw [col, dite_eq_left (Nat.two_pow_pos d)]
  simp [enum]

/-- The columns with index from `1` to `2 ^ d - 1` are nonempty. -/
private theorem col_ne_empty {j : ℕ} (hj : 1 ≤ j) (hjd : j < 2 ^ d) : col d j ≠ ∅ := by
  intro h
  have h0 := col_zero d
  rw [col, dite_eq_left hjd] at h
  rw [col, dite_eq_left (Nat.two_pow_pos d)] at h0
  have := (enum d).injective (h.trans h0.symm)
  simp only [Fin.mk.injEq] at this
  omega

/-- Every nonempty subset of `Fin d` is the column of an index from `1` to `2 ^ d - 1`. -/
private theorem exists_col_eq {v : Finset (Fin d)} (hv : v ≠ ∅) :
    ∃ j, 1 ≤ j ∧ j < 2 ^ d ∧ col d j = v := by
  have hv' : col d ((enum d).symm v).1 = v := by
    rw [col, dite_eq_left ((enum d).symm v).2]
    simp
  refine ⟨((enum d).symm v).1, Nat.one_le_iff_ne_zero.mpr fun h => hv ?_,
    ((enum d).symm v).2, hv'⟩
  rw [h, col_zero] at hv'
  exact hv'.symm

/-- For `u ≠ ∅` the columns with index from `1` to `2 ^ d - 1` meet `u` oddly exactly
`2 ^ (d - 1)` times. -/
private theorem sum_meet_col {u : Finset (Fin d)} (hu : u ≠ ∅) :
    ∑ a ∈ Finset.range (2 ^ d - 1), meet u (col d (a + 1)) = 2 ^ (d - 1) := by
  have hsum : ∑ j ∈ Finset.range (2 ^ d), meet u (col d j) = ∑ v, meet u v := by
    rw [Finset.sum_range fun j => meet u (col d j)]
    rw [← (enum d).sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [col, dite_eq_left j.2]
  rw [show 2 ^ d = 2 ^ d - 1 + 1 by have := Nat.two_pow_pos d; omega,
    Finset.sum_range_succ', col_zero] at hsum
  have hm0 : meet u ∅ = 0 := by simp [meet]
  rw [hm0, add_zero] at hsum
  rw [hsum, ← card_odd_meet hu, Finset.card_filter]
  rfl

/-- With `M = 2 ^ d - 1`, cells `a < M + r` for `r ≤ M` and columns `col (a % M + 1)`: if
`2 ^ (d - 1)` plus the number of odd meetings of `u` with the first `r` columns is `A` or `B`
according to the parity of `|u ∩ v₀|`, then a covering linear code on these cells has
`∑ S ∈ K, 4 ^ |S| = 1 + 2 ^ (d - 1) * 4 ^ A + (2 ^ (d - 1) - 1) * 4 ^ B`. -/
private theorem exists_code_aux {r : ℕ} (hd : 1 ≤ d) (hr : r ≤ 2 ^ d - 1)
    (hN : N = 2 ^ d - 1 + r) {v₀ : Finset (Fin d)} (hv₀ : v₀ ≠ ∅) (A B : ℕ)
    (hsize : ∀ u, u ≠ ∅ → 2 ^ (d - 1) + ∑ a ∈ Finset.range r, meet u (col d (a + 1)) =
      if Odd (u ∩ v₀).card then A else B) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧
        ∑ S ∈ K, 4 ^ S.card = 1 + 2 ^ (d - 1) * 4 ^ A + (2 ^ (d - 1) - 1) * 4 ^ B := by
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  set M := 2 ^ d - 1 with hM
  have hM1 : 1 ≤ M := by omega
  refine exists_code_of_column (fun a => col d (a.1 % M + 1)) (fun a => ?_) (fun i => ?_)
    hv₀ A B fun u hu => ?_
  · exact col_ne_empty (by omega) (by have := Nat.mod_lt a.1 (by omega : 0 < M); omega)
  · obtain ⟨j, hj1, hjd, hj⟩ := exists_col_eq (Finset.singleton_ne_empty i)
    refine ⟨⟨j - 1, by omega⟩, ?_⟩
    change col d ((j - 1) % M + 1) = {i}
    rw [Nat.mod_eq_of_lt (by omega), Nat.sub_add_cancel hj1, hj]
  · rw [← hsize u hu]
    simp only [word]
    rw [Finset.card_filter]
    change ∑ a : Fin N, meet u (col d (a.1 % M + 1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun a => meet u (col d (a % M + 1))) N]
    subst hN
    rw [Finset.sum_range_add, ← sum_meet_col hu]
    congr 1
    · exact Finset.sum_congr rfl fun a ha => by
        rw [Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]
    · exact Finset.sum_congr rfl fun a ha => by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by have := Finset.mem_range.mp ha; omega)]

/-- Powers of four are powers of two: `4 ^ m = 2 ^ (2 m)`. -/
private theorem four_pow (m : ℕ) : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
  rw [pow_mul]
  norm_num

/-- For every `k ≥ 2` and every number `N` of cells with `2 ^ k - 3 ≤ N ≤ 2 ^ k` there is a
family `K` of sets of cells that contains the empty set, is closed under symmetric difference and
covers every cell, with `∑ S ∈ K, 4 ^ |S| = 1 + 2 ^ (N - 1) * rankFactor N`. -/
theorem exists_code_rank_eq {k N : ℕ} (hk : 2 ≤ k) (hlo : 2 ^ k ≤ N + 3) (hhi : N ≤ 2 ^ k) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧ ∑ S ∈ K, 4 ^ S.card = 1 + 2 ^ (N - 1) * rankFactor N := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hk1 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
  have hk0 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have hg : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hrf : ∀ n : ℕ, N = n → rankFactor N = rankFactor n := fun n h => h ▸ rfl
  rcases (by omega : N + 3 = 2 ^ (j + 2) ∨ N + 2 = 2 ^ (j + 2) ∨ N + 1 = 2 ^ (j + 2) ∨
      N = 2 ^ (j + 2)) with hN | hN | hN | hN
  · -- `N = 2 (2 ^ (j + 1) - 1) - 1`: every nonempty column twice except one.
    obtain ⟨K, h0, hK, hc, hsum⟩ :=
      exists_code_aux (N := N) (d := j + 1) (r := 2 ^ (j + 1) - 2)
      (by omega) (by omega) (by omega) (col_ne_empty (d := j + 1) (j := 2 ^ (j + 1) - 1)
        (by omega) (by omega)) (2 * 2 ^ j - 1) (2 * 2 ^ j) fun u hu => by
          have hs := sum_meet_col hu
          rw [show 2 ^ (j + 1) - 1 = 2 ^ (j + 1) - 2 + 1 by omega,
            Finset.sum_range_succ, show 2 ^ (j + 1) - 2 + 1 = 2 ^ (j + 1) - 1 by omega] at hs
          simp only [meet, Nat.add_sub_cancel] at hs ⊢
          split_ifs at hs ⊢ <;> omega
    refine ⟨K, h0, hK, hc, hsum.trans ?_⟩
    simp only [Nat.add_sub_cancel]
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, by omega⟩
    rw [hn, hrf (4 * n + 1) (by omega), show N - 1 = 4 * n by omega,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.add_sub_cancel]
    rw [show rankFactor (4 * n + 1) = 20 * n + 4 by unfold rankFactor; split_ifs <;> omega]
    simp only [four_pow]
    ring
  · -- `N = 2 (2 ^ (j + 1) - 1)`: every nonempty column twice.
    obtain ⟨K, h0, hK, hc, hsum⟩ :=
      exists_code_aux (N := N) (d := j + 1) (r := 2 ^ (j + 1) - 1)
      (by omega) le_rfl (by omega) (col_ne_empty (d := j + 1) (j := 1) le_rfl (by omega))
      (2 * 2 ^ j) (2 * 2 ^ j) fun u hu => by
        rw [sum_meet_col hu, ite_self]
        simp only [Nat.add_sub_cancel]
        ring
    refine ⟨K, h0, hK, hc, hsum.trans ?_⟩
    simp only [Nat.add_sub_cancel]
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, by omega⟩
    rw [hn, hrf (4 * n + 2) (by omega), show N - 1 = 4 * n + 1 by omega, Nat.add_sub_cancel]
    rw [show rankFactor (4 * n + 2) = 16 * n + 8 by unfold rankFactor; split_ifs <;> omega]
    simp only [four_pow]
    ring
  · -- `N = 2 ^ (j + 2) - 1`: every nonempty column once.
    obtain ⟨K, h0, hK, hc, hsum⟩ :=
      exists_code_aux (N := N) (d := j + 2) (r := 0)
      (by omega) (by omega) (by omega) (col_ne_empty (d := j + 2) (j := 1) le_rfl (by omega))
      (2 ^ (j + 1)) (2 ^ (j + 1)) fun u _ => by simp
    refine ⟨K, h0, hK, hc, hsum.trans ?_⟩
    simp only [show j + 2 - 1 = j + 1 by omega]
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, by omega⟩
    rw [hk0, hn, hrf (4 * n + 3) (by omega), show N - 1 = 4 * n + 2 by omega,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    rw [show rankFactor (4 * n + 3) = 16 * n + 12 by unfold rankFactor; split_ifs <;> omega]
    simp only [four_pow]
    ring
  · -- `N = 2 ^ (j + 2)`: every nonempty column once and one column twice.
    obtain ⟨K, h0, hK, hc, hsum⟩ :=
      exists_code_aux (N := N) (d := j + 2) (r := 1)
      (by omega) (by omega) (by omega) (col_ne_empty (d := j + 2) (j := 1) le_rfl (by omega))
      (2 ^ (j + 1) + 1) (2 ^ (j + 1)) fun u _ => by
        simp only [Finset.sum_range_one, zero_add, meet, show j + 2 - 1 = j + 1 by omega]
        split_ifs <;> rfl
    refine ⟨K, h0, hK, hc, hsum.trans ?_⟩
    simp only [show j + 2 - 1 = j + 1 by omega]
    obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, by omega⟩
    rw [hk0, hn, hrf (4 * n + 4) (by omega), show N - 1 = 4 * n + 3 by omega,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
    rw [show rankFactor (4 * n + 4) = 20 * n + 18 by unfold rankFactor; split_ifs <;> omega]
    simp only [four_pow]
    ring

/-- Equality in the rank bound forces `2 ^ k - 3 ≤ N ≤ 2 ^ k` for some `k ≥ 2`. -/
private theorem window_of_rank_eq (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    (heq : ∑ S with 0 < c S, 4 ^ S.card = 1 + 2 ^ (N - 1) * rankFactor N) :
    ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k := by
  obtain ⟨-, k, -, -, -, -, -, ⟨h0, h1, h2, h3⟩, -⟩ := eq_rank_bound hN hc hf heq
  rcases (by omega : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3) with h | h | h | h
  · have e := h0 h
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num at e <;> omega
    · exact ⟨k, hk, by omega, by omega⟩
  · have e := h1 h
    rcases Nat.lt_or_ge k 1 with hk | hk
    · interval_cases k
      norm_num at e
    · exact ⟨k + 1, by omega, by omega, by omega⟩
  · have e := h2 h
    rcases Nat.lt_or_ge k 1 with hk | hk
    · interval_cases k
      norm_num at e
      omega
    · exact ⟨k + 1, by omega, by omega, by omega⟩
  · have e := h3 h
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> norm_num at e <;> omega
    · exact ⟨k, hk, by omega, by omega⟩

/-- The number `1 + 2 ^ (N - 1) * rankFactor N` is the least dimension of a real Euclidean space
carrying a feature map of a nonnegative marginal reading of `N` unit-quaternion cells exactly
when `2 ^ k - 3 ≤ N ≤ 2 ^ k` for some `k ≥ 2`. For every other `N ≥ 1` the least dimension is
larger. -/
theorem isLeast_feature_dim_iff :
    IsLeast {r : ℕ | ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r), ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ}
      (1 + 2 ^ (N - 1) * rankFactor N) ↔ ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k := by
  constructor
  · rintro ⟨⟨κ, hκ, h0, φ, hφ⟩, hlb⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · -- No cells: the zero reading has a feature map into dimension zero.
      have hz : IsFairLaw fun _ : Finset (Fin 0) => (0 : ℝ) :=
        ⟨fun _ => le_rfl, fun a => a.elim0, fun a => a.elim0⟩
      have h : 1 + 2 ^ (0 - 1) * rankFactor 0 ≤ 0 :=
        hlb ⟨mixture fun _ => 0, hz.isMarginalReading_mixture, fun x y => by simp [mixture],
          fun _ => 0, fun x y => by simp [mixture]⟩
      omega
    · obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
      have hf : ∀ A, 0 ≤ mixture c 1 (signFlip A) := fun A => h0 1 (signFlip A)
      exact window_of_rank_eq hN hc hf (le_antisymm ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)
        (rank_lower_bound hN hc (le_empty hf) (hf Finset.univ)))
  · rintro ⟨k, hk, hlo, hhi⟩
    have hN : 1 ≤ N := by
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    obtain ⟨K, hK0, hK, hcov, hrank⟩ := exists_code_rank_eq hk hlo hhi
    have hc := (isFairLaw_codeLaw_iff hK).mpr hcov
    have hκ := hc.isMarginalReading_mixture
    have hf : ∀ A, 0 ≤ mixture (codeLaw K) 1 (signFlip A) := fun A => by
      rw [mixture_one_flip_codeLaw hK0 hK]
      split_ifs <;> norm_num
    refine ⟨⟨mixture (codeLaw K), hκ, fun x y => (Finset.le_inf' _ _ fun A _ => hf A).trans
      (hκ.isLeast.2 ⟨(x, y), rfl⟩), ?_⟩,
      fun r ⟨κ, hκ, h0, φ, hφ⟩ => rank_lower_bound_dim hN hκ h0 hφ⟩
    have h := (least_feature_rank hc.nonneg).1
    rw [Set.mem_ofPred_eq, rank_codeLaw, hrank] at h
    exact h

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingSimplexCodes
