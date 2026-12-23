/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform laws on linear binary codes: flip values, fairness and rank. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

/-! Uniform laws on linear binary codes: flip values, fairness and rank.

A linear binary code on `N` cells is a family `K` of sets of cells that contains the empty set
and is closed under symmetric difference. Its code law gives weight `1 / |K|` to each member of
`K` and weight zero to every other set. For a linear code the flip value of the code law at a
set `A` is `1` when every member of `K` meets `A` in an even number of cells and `0` otherwise.
For a family closed under symmetric difference the code law is a fair law exactly when every
cell lies in some member. For every family the rank `∑ S with 0 < codeLaw K S, 4 ^ |S|` of the
code law is `∑ S ∈ K, 4 ^ |S|`; by `MarginalReadingFeatureRank.least_feature_rank` this sum is
the least dimension of a real Euclidean space carrying a feature map of the mixture of the code
law. -/

noncomputable section

open scoped symmDiff

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification

variable {N : ℕ}

/-- The code law of a family `K` of sets of cells: weight `1 / |K|` on each member of `K` and
weight zero on every other set. -/
def codeLaw (K : Finset (Finset (Fin N))) (S : Finset (Fin N)) : ℝ :=
  if S ∈ K then 1 / K.card else 0

/-- The sign `(-1) ^ |S ∩ A|` is the product over the cells of `A` of `-1` on the cells of `S`
and `1` elsewhere. -/
private theorem neg_one_pow_card_inter (S A : Finset (Fin N)) :
    (-1 : ℝ) ^ (S ∩ A).card = ∏ a ∈ A, if a ∈ S then -1 else 1 := by
  rw [Finset.prod_ite_mem, Finset.prod_const, Finset.inter_comm]

/-- Adding a set that meets `A` oddly, in the sense of symmetric difference, changes the sign
`(-1) ^ |S ∩ A|`. -/
private theorem neg_one_pow_symmDiff {S₀ A : Finset (Fin N)} (h : Odd (S₀ ∩ A).card)
    (S : Finset (Fin N)) : (-1 : ℝ) ^ ((S ∆ S₀) ∩ A).card = -(-1) ^ (S ∩ A).card := by
  have hS₀ := neg_one_pow_card_inter S₀ A
  rw [h.neg_one_pow] at hS₀
  have hprod : ∏ a ∈ A, (if a ∈ S ∆ S₀ then (-1 : ℝ) else 1) =
      (∏ a ∈ A, if a ∈ S then (-1 : ℝ) else 1) * ∏ a ∈ A, if a ∈ S₀ then (-1 : ℝ) else 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    by_cases ha : a ∈ S <;> by_cases hb : a ∈ S₀ <;> simp [Finset.mem_symmDiff, ha, hb]
  rw [neg_one_pow_card_inter, hprod, ← hS₀, neg_one_pow_card_inter]
  ring

/-- On a family containing the empty set and closed under symmetric difference, the signs
`(-1) ^ |S ∩ A|` add up to `|K|` if every member meets `A` evenly and to `0` otherwise. -/
private theorem sum_sign {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) (A : Finset (Fin N)) :
    ∑ S ∈ K, (-1 : ℝ) ^ (S ∩ A).card =
      if ∀ S ∈ K, Even (S ∩ A).card then (K.card : ℝ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl fun S hS => (h S hS).neg_one_pow]
    simp
  · push Not at h
    obtain ⟨S₀, hS₀, hodd⟩ := h
    have hodd' : Odd (S₀ ∩ A).card := Nat.not_even_iff_odd.mp hodd
    have hswap : ∑ S ∈ K, (-1 : ℝ) ^ (S ∩ A).card = ∑ S ∈ K, -(-1 : ℝ) ^ (S ∩ A).card :=
      Finset.sum_nbij' (· ∆ S₀) (· ∆ S₀) (fun S hS => hK S hS S₀ hS₀)
        (fun S hS => hK S hS S₀ hS₀) (fun S _ => symmDiff_symmDiff_cancel_right _ _)
        (fun S _ => symmDiff_symmDiff_cancel_right _ _) fun S _ => by
          rw [neg_one_pow_symmDiff hodd' S, neg_neg]
    rw [Finset.sum_neg_distrib] at hswap
    linarith

/-- For a family `K` of sets of cells that contains the empty set and is closed under symmetric
difference, the flip value of its code law at a set `A` is `1` if every member of `K` meets `A`
in an even number of cells and `0` otherwise. -/
theorem mixture_one_flip_codeLaw {K : Finset (Finset (Fin N))} (hK0 : ∅ ∈ K)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) (A : Finset (Fin N)) :
    mixture (codeLaw K) 1 (signFlip A) = if ∀ S ∈ K, Even (S ∩ A).card then 1 else 0 := by
  have hcard : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hK0)
  rw [mixture_one_flip]
  simp only [codeLaw, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, sum_sign hK]
  split_ifs
  · field_simp
  · rw [mul_zero]

/-- The sets containing a cell `a` carry the total weight `(flip ∅ - flip {a}) / 2`. -/
private theorem sum_mem_eq (c : Finset (Fin N) → ℝ) (a : Fin N) :
    ∑ S with a ∈ S, c S =
      (mixture c 1 (signFlip ∅) - mixture c 1 (signFlip {a})) / 2 := by
  rw [mixture_one_flip, mixture_one_flip, ← Finset.sum_sub_distrib, Finset.sum_div,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases ha : a ∈ S
  · simp [ha, Finset.inter_singleton_of_mem]
  · simp [ha, Finset.inter_singleton_of_notMem]

/-- The sets not containing a cell `a` carry the total weight `(flip ∅ + flip {a}) / 2`. -/
private theorem sum_notMem_eq (c : Finset (Fin N) → ℝ) (a : Fin N) :
    ∑ S with a ∉ S, c S =
      (mixture c 1 (signFlip ∅) + mixture c 1 (signFlip {a})) / 2 := by
  rw [mixture_one_flip, mixture_one_flip, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases ha : a ∈ S
  · simp [ha, Finset.inter_singleton_of_mem]
  · simp [ha, Finset.inter_singleton_of_notMem]

/-- For a family `K` of sets of cells that is closed under symmetric difference, the code law
of `K` is a fair law exactly when every cell lies in some member of `K`. -/
theorem isFairLaw_codeLaw_iff {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) :
    IsFairLaw (codeLaw K) ↔ ∀ a, ∃ S ∈ K, a ∈ S := by
  have hflip : ∀ a, (∃ S ∈ K, a ∈ S) → mixture (codeLaw K) 1 (signFlip ∅) = 1 ∧
      mixture (codeLaw K) 1 (signFlip {a}) = 0 := by
    rintro a ⟨S, hS, ha⟩
    have hK0 : ∅ ∈ K := by
      have h := hK S hS S hS
      rwa [symmDiff_self, Finset.bot_eq_empty] at h
    refine ⟨?_, ?_⟩
    · rw [mixture_one_flip_codeLaw hK0 hK]
      simp
    · rw [mixture_one_flip_codeLaw hK0 hK]
      split_ifs with h
      · have := h S hS
        rw [Finset.inter_singleton_of_mem ha, Finset.card_singleton] at this
        exact absurd this Nat.not_even_one
      · rfl
  constructor
  · intro hc a
    have h := hc.sum_mem a
    obtain ⟨S, hS, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne (by norm_num))
    refine ⟨S, ?_, (Finset.mem_filter.mp hS).2⟩
    by_contra hSK
    exact hne (by simp [codeLaw, hSK])
  · intro hcov
    refine ⟨fun S => ?_, fun a => ?_, fun a => ?_⟩
    · unfold codeLaw
      split_ifs <;> positivity
    · rw [sum_mem_eq, (hflip a (hcov a)).1, (hflip a (hcov a)).2]
      norm_num
    · rw [sum_notMem_eq, (hflip a (hcov a)).1, (hflip a (hcov a)).2]
      norm_num

/-- The rank of the code law of any family `K` of sets of cells is `∑ S ∈ K, 4 ^ |S|`. -/
theorem rank_codeLaw (K : Finset (Finset (Fin N))) :
    ∑ S with 0 < codeLaw K S, 4 ^ S.card = ∑ S ∈ K, 4 ^ S.card := by
  congr 1
  ext S
  by_cases hS : S ∈ K
  · simpa [codeLaw, hS] using Finset.card_pos.mpr ⟨S, hS⟩
  · simp [codeLaw, hS]

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
