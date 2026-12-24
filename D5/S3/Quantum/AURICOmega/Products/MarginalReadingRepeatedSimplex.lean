/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingRepeatedSimplex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For N = 3 * 2^p - 3 cells a repeated simplex code exceeds the rank bound by 2^(p+N-1). -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

/-! Repeated simplex codes and the ranks of their code laws.

The simplex code of dimension `d` has one cell for every nonempty `v ⊆ Fin d` and one word for
every `u ⊆ Fin d`, the set of the cells `v` with `|u ∩ v|` odd. Repeating every cell `q` times
gives `N = q * (2 ^ d - 1)` cells, realized here as `a < N` with the column of index
`a % (2 ^ d - 1) + 1`. The code is closed under symmetric difference and covers every cell, and
each of its `2 ^ d - 1` nonempty words has `q * 2 ^ (d - 1)` cells. Hence the uniform law on the
code is fair, has nonnegative flip values, and has rank
`1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`.

For `q = 3` and `d = p ≥ 2` the number of cells is `N = 3 * 2 ^ p - 3`, and the rank is
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`: it exceeds the general lower bound by
`2 ^ p * 2 ^ (N - 1)`. This number is the dimension of a feature map of a nonnegative marginal
reading of `N` unit-quaternion cells. -/

noncomputable section

open scoped InnerProductSpace Quaternion symmDiff

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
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

/-- A function of the residue modulo `M`, summed over `q * M` consecutive numbers from `0`, gives
`q` times its sum over one period. -/
private theorem sum_range_mul_mod (g : ℕ → ℕ) (q M : ℕ) :
    ∑ a ∈ Finset.range (q * M), g (a % M) = q * ∑ a ∈ Finset.range M, g a := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Finset.mem_range.mp ha)]

/-- Repeated simplex code. For `d ≥ 1`, `q ≥ 1` and `N = q * (2 ^ d - 1)` there is a family `K`
of sets of cells that contains the empty set, is closed under symmetric difference and covers
every cell, with `∑ S ∈ K, 4 ^ |S| = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`. -/
theorem exists_code_rank_eq_repeated {d q N : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hN : N = q * (2 ^ d - 1)) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ a, ∃ S ∈ K, a ∈ S) ∧
        ∑ S ∈ K, 4 ^ S.card = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1)) := by
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hMN : 2 ^ d - 1 ≤ N := hN ▸ Nat.le_mul_of_pos_left _ hq
  let f : Fin N → Finset (Fin d) := fun a => col d (a.1 % (2 ^ d - 1) + 1)
  have hf : ∀ a, f a ≠ ∅ := fun a =>
    col_ne_empty (by omega) (by have := Nat.mod_lt a.1 (by omega : 0 < 2 ^ d - 1); omega)
  have hw0 : word f ∅ = ∅ := by simp [word]
  have hcard : ∀ u, u ≠ ∅ → (word f u).card = q * 2 ^ (d - 1) := by
    intro u hu
    rw [word, Finset.card_filter]
    change ∑ a : Fin N, meet u (col d (a.1 % (2 ^ d - 1) + 1)) = _
    rw [Fin.sum_univ_eq_sum_range (fun a => meet u (col d (a % (2 ^ d - 1) + 1))) N, hN,
      sum_range_mul_mod (fun a => meet u (col d (a + 1))), sum_meet_col hu]
  have hinj : ∀ u w : Finset (Fin d), word f u = word f w → u = w := by
    intro u w huw
    by_contra hne
    have h := hcard (u ∆ w) fun h => hne (symmDiff_eq_bot.mp h)
    rw [word_symmDiff, huw, symmDiff_self, Finset.bot_eq_empty, Finset.card_empty] at h
    exact (Nat.mul_pos hq (Nat.two_pow_pos _)).ne h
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
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hw0,
      Finset.sum_congr rfl fun u hu => by rw [hcard u (Finset.ne_of_mem_erase hu)],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, smul_eq_mul, Finset.card_empty, pow_zero]

/-- The code law of a repeated simplex code. For `d ≥ 1`, `q ≥ 1` and `N = q * (2 ^ d - 1)` there
is a family `K` of sets of cells, containing the empty set and closed under symmetric difference,
whose uniform law `codeLaw K` is fair, has nonnegative flip values and has rank
`∑ S with 0 < codeLaw K S, 4 ^ |S| = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1))`. -/
theorem exists_codeLaw_rank_eq_repeated {d q N : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hN : N = q * (2 ^ d - 1)) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      IsFairLaw (codeLaw K) ∧ (∀ A, 0 ≤ mixture (codeLaw K) 1 (signFlip A)) ∧
        ∑ S with 0 < codeLaw K S, 4 ^ S.card = 1 + (2 ^ d - 1) * 4 ^ (q * 2 ^ (d - 1)) := by
  obtain ⟨K, hK0, hK, hcov, hrank⟩ := exists_code_rank_eq_repeated hd hq hN
  refine ⟨K, hK0, hK, (isFairLaw_codeLaw_iff hK).mpr hcov, fun A => ?_,
    (rank_codeLaw K).trans hrank⟩
  rw [mixture_one_flip_codeLaw hK0 hK]
  split_ifs <;> norm_num

/-- For `p ≥ 2` and `N = 3 * 2 ^ p - 3` cells there is a fair law with nonnegative flip values
whose rank `∑ S with 0 < c S, 4 ^ |S|` is
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`. -/
theorem exists_rank_eq_triple {p N : ℕ} (hp : 2 ≤ p) (hN : N = 3 * 2 ^ p - 3) :
    ∃ c : Finset (Fin N) → ℝ, IsFairLaw c ∧ (∀ A, 0 ≤ mixture c 1 (signFlip A)) ∧
      ∑ S with 0 < c S, 4 ^ S.card =
        1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1) := by
  obtain ⟨K, -, -, hc, hf, hrank⟩ :=
    exists_codeLaw_rank_eq_repeated (d := p) (q := 3) (N := N) (by omega) (by norm_num) (by omega)
  refine ⟨codeLaw K, hc, hf, hrank.trans ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 2 := ⟨p - 2, by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ j = n + 1 := ⟨2 ^ j - 1, by have := Nat.two_pow_pos j; omega⟩
  have h1 : 2 ^ (j + 2 - 1) = 2 * n + 2 := by
    rw [show j + 2 - 1 = j + 1 by omega, pow_succ, hn]
    ring
  have h2 : 2 ^ (j + 2) = 4 * n + 4 := by
    rw [pow_add, hn]
    ring
  have h3 : rankFactor N = 60 * n + 44 := by
    unfold rankFactor
    split_ifs <;> omega
  rw [h1, h3, h2, show N - 1 = 12 * n + 8 by omega, show 4 * n + 4 - 1 = 4 * n + 3 by omega,
    show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
    show 2 * (3 * (2 * n + 2)) = 12 * n + 8 + 4 by ring, pow_add 2 (12 * n + 8)]
  ring

/-- For `p ≥ 2` and `N = 3 * 2 ^ p - 3` some nonnegative marginal reading of `N` unit-quaternion
cells has a feature map into the real Euclidean space of dimension
`1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1)`. -/
theorem exists_feature_dim_eq_triple {p N : ℕ} (hp : 2 ≤ p) (hN : N = 3 * 2 ^ p - 3) :
    ∃ κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ,
      IsMarginalReading κ ∧ (∀ x y, 0 ≤ κ x y) ∧
        ∃ φ : (Fin N → unitary ℍ[ℝ]) →
            EuclideanSpace ℝ (Fin (1 + 2 ^ (N - 1) * rankFactor N + 2 ^ p * 2 ^ (N - 1))),
          ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ := by
  obtain ⟨c, hc, hf, hrank⟩ := exists_rank_eq_triple hp hN
  have hκ := hc.isMarginalReading_mixture
  refine ⟨mixture c, hκ, fun x y => (Finset.le_inf' _ _ fun A _ => hf A).trans
    (hκ.isLeast.2 ⟨(x, y), rfl⟩), ?_⟩
  have h := (least_feature_rank hc.nonneg).1
  rw [Set.mem_ofPred_eq, hrank] at h
  exact h

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingRepeatedSimplex
