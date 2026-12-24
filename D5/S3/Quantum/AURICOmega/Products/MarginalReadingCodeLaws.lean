/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingCodeLaws
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform laws on linear binary codes: flip values, fairness, rank and rigidity. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

/-! Uniform laws on linear binary codes: flip values, fairness, rank and rigidity.

A linear binary code on `N` cells is a family `K` of sets of cells that contains the empty set
and is closed under symmetric difference. Its code law gives weight `1 / |K|` to each member of
`K` and weight zero to every other set. For a linear code the flip value of the code law at a
set `A` is `1` when every member of `K` meets `A` in an even number of cells and `0` otherwise.
For a family closed under symmetric difference the code law is a fair law exactly when every
cell lies in some member. For every family the rank `∑ S with 0 < codeLaw K S, 4 ^ |S|` of the
code law is `∑ S ∈ K, 4 ^ |S|`; by `MarginalReadingFeatureRank.least_feature_rank` this sum is
the least dimension of a real Euclidean space carrying a feature map of the mixture of the code
law.

Conversely, code laws are the only flat laws with nonnegative flip values. If all flip values
`∑ S, c S * (-1) ^ |S ∩ A|` of weights `c` are nonnegative, every set `S` with `c S = c ∅` is a
period of `c`: `c (S ∆ T) = c T` for every `T`. Hence nonnegative weights of total one with
nonnegative flip values give every set of positive weight the weight of the empty set exactly
when they are the code law of a linear code. -/

noncomputable section

open scoped symmDiff

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds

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

/-- The sign `(-1) ^ |(S ∆ T) ∩ A|` is the product of the signs `(-1) ^ |S ∩ A|` and
`(-1) ^ |T ∩ A|`. -/
private theorem neg_one_pow_symmDiff (S T A : Finset (Fin N)) :
    (-1 : ℝ) ^ ((S ∆ T) ∩ A).card = (-1) ^ (S ∩ A).card * (-1) ^ (T ∩ A).card := by
  simp only [neg_one_pow_card_inter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [Finset.mem_symmDiff, hS, hT]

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
          rw [neg_one_pow_symmDiff, hodd'.neg_one_pow]
          ring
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

/-- If all flip values of weights `c` are nonnegative, every set `S` with `c S = c ∅` is a period
of `c`: `c (S ∆ T) = c T` for every set `T`. -/
theorem apply_symmDiff_of_eq_empty {c : Finset (Fin N) → ℝ}
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) {S : Finset (Fin N)} (hS : c S = c ∅)
    (T : Finset (Fin N)) : c (S ∆ T) = c T := by
  have key : ∀ A, (-1 : ℝ) ^ ((S ∆ T) ∩ A).card * mixture c 1 (signFlip A) =
      (-1) ^ (T ∩ A).card * mixture c 1 (signFlip A) := by
    intro A
    rw [neg_one_pow_symmDiff]
    rcases Nat.even_or_odd (S ∩ A).card with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [(eq_empty_iff hf S).mp hS A ho, mul_zero, mul_zero]
  have h1 := sum_mixture_one_flip c (S ∆ T)
  rw [Finset.sum_congr rfl fun A _ => key A, sum_mixture_one_flip c T] at h1
  exact (mul_left_cancel₀ (by positivity : (2 : ℝ) ^ N ≠ 0) h1).symm

/-- Rigidity of flat laws. Let `c` be nonnegative weights of total one with nonnegative flip
values. Every set of positive weight carries the weight of the empty set exactly when `c` is the
code law of a family `K` that contains the empty set and is closed under symmetric difference.
Each hypothesis is needed. For two cells `a ≠ b` the weights `1 / 3` on `∅`, `{a}`, `{b}` are
flat but have flip value `-1 / 3` at `{a, b}`; for one cell the weights `3 / 2` on `∅` and
`-1 / 2` on the cell have nonnegative flip values; the zero weights have total zero. -/
theorem eq_empty_of_pos_iff_exists_codeLaw {c : Finset (Fin N) → ℝ} (hc0 : ∀ S, 0 ≤ c S)
    (htot : ∑ S, c S = 1) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    (∀ S, 0 < c S → c S = c ∅) ↔
      ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧ c = codeLaw K := by
  constructor
  · intro hflat
    have hp : 0 < c ∅ := by
      by_contra hp
      have h0 : ∀ S, c S = 0 := fun S =>
        le_antisymm ((le_empty hf S).trans (not_lt.mp hp)) (hc0 S)
      simp only [h0, Finset.sum_const_zero] at htot
      norm_num at htot
    set K := (Finset.univ : Finset (Finset (Fin N))).filter fun S => 0 < c S with hK
    have hmem : ∀ S, S ∈ K ↔ 0 < c S := fun S => by simp [hK]
    have hKp : (K.card : ℝ) * c ∅ = 1 := by
      rw [← htot, ← Finset.sum_filter_of_ne (p := fun S => 0 < c S) fun S _ h =>
        lt_of_le_of_ne (hc0 S) (Ne.symm h), ← hK,
        Finset.sum_congr rfl fun S hS => hflat S ((hmem S).mp hS), Finset.sum_const,
        nsmul_eq_mul]
    refine ⟨K, (hmem ∅).mpr hp, fun S hS T hT => ?_, funext fun S => ?_⟩
    · rw [hmem, apply_symmDiff_of_eq_empty hf (hflat S ((hmem S).mp hS))]
      exact (hmem T).mp hT
    · unfold codeLaw
      split_ifs with hS
      · rw [hflat S ((hmem S).mp hS), eq_div_iff (by
          intro h0
          rw [h0, zero_mul] at hKp
          exact zero_ne_one hKp), mul_comm]
        exact hKp
      · exact le_antisymm (not_lt.mp fun h => hS ((hmem S).mpr h)) (hc0 S)
  · rintro ⟨K, hK0, -, rfl⟩ S hS
    unfold codeLaw at hS ⊢
    split_ifs at hS ⊢ with h
    · rfl
    · exact absurd hS (lt_irrefl 0)

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeLaws
