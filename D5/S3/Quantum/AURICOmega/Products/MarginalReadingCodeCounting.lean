/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingCodeCounting
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting in linear binary codes and the exact excess of the rank of a fair law. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

/-! Counting in linear binary codes and the exact excess of the rank of a fair law.

A family `K` of sets of cells that is closed under symmetric difference is a linear binary code.
For every set `A` either no member or exactly half of the members meet `A` in an odd number of
cells. For `A` a single cell this gives the sum of the sizes of the members: twice the sum is
`|K|` times the number of cells lying in some member. For `A` the set of all cells it says that
no member or exactly half of the members have odd size. A nonempty such family has a power of
two members.

For a fair law `c` of `N ≥ 1` cells the rank `∑ S with 0 < c S, 4 ^ |S|`, multiplied by `c ∅`,
equals `c ∅ * (1 + 2 ^ (N - 1) * rankFactor N)` plus a multiple of the flip value at the set of
all cells plus the excesses `4 ^ |S| * c ∅ - dualWeight N |S| * c S` of the nonempty sets of
positive weight. Here `dualWeight N k` is an explicit integer that is at most `4 ^ k`. If no set
carries more weight than the empty set, every excess is nonnegative, so a law whose rank exceeds
the bound by at most `β` has total excess at most `β * c ∅`. The sizes with
`dualWeight N k = 4 ^ k` are `N / 2 + 1`, for `N ≡ 0 (mod 4)` also `N / 2`, and for
`N ≡ 1 (mod 4)` also `N / 2 + 2`. At every other size above `N / 2` the gap is at least
`4 ^ (N / 2 + 1)`, and at every size below `N / 2` the number `dualWeight N k` is at most
`-4 ^ (N / 2 + 1)`. -/

noncomputable section

open scoped symmDiff Finset

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

variable {N : ℕ}

/-! ### Counting in linear binary codes -/

/-- A symmetric difference meets `A` in an odd number of cells exactly when one of the two sets
meets `A` in an odd number of cells and the other does not. -/
private theorem odd_symmDiff_inter (S T A : Finset (Fin N)) :
    Odd ((S ∆ T) ∩ A).card ↔ (Odd (S ∩ A).card ↔ ¬ Odd (T ∩ A).card) := by
  have h1 : ((S ∆ T) ∩ A).card = ((S ∩ A) \ (T ∩ A)).card + ((T ∩ A) \ (S ∩ A)).card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
    congr 1
    ext a
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h2 := Finset.card_sdiff_add_card_inter (S ∩ A) (T ∩ A)
  have h3 := Finset.card_sdiff_add_card_inter (T ∩ A) (S ∩ A)
  rw [Finset.inter_comm (T ∩ A)] at h3
  simp only [Nat.odd_iff]
  omega

/-- In a family `K` of sets of cells closed under symmetric difference, either no member or
exactly half of the members meet a given set `A` in an odd number of cells. -/
theorem two_mul_card_odd_inter {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) (A : Finset (Fin N)) :
    2 * #{S ∈ K | Odd (S ∩ A).card} = if ∃ S ∈ K, Odd (S ∩ A).card then #K else 0 := by
  split_ifs with h
  · obtain ⟨S₀, hS₀, h₀⟩ := h
    have hswap : #{S ∈ K | Odd (S ∩ A).card} = #{S ∈ K | ¬ Odd (S ∩ A).card} := by
      refine Finset.card_nbij' (· ∆ S₀) (· ∆ S₀) (fun S hS => ?_) (fun S hS => ?_)
        (fun S _ => symmDiff_symmDiff_cancel_right _ _)
        (fun S _ => symmDiff_symmDiff_cancel_right _ _) <;>
      · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hS ⊢
        exact ⟨hK S hS.1 S₀ hS₀, by rw [odd_symmDiff_inter]; tauto⟩
    rw [two_mul]
    nth_rw 2 [hswap]
    exact Finset.card_filter_add_card_filter_not _
  · push Not at h
    rw [Finset.filter_false_of_mem h]
    simp

/-- In a family `K` of sets of cells closed under symmetric difference, either no member or
exactly half of the members contain a given cell. -/
theorem two_mul_card_mem {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) (a : Fin N) :
    2 * #{S ∈ K | a ∈ S} = if ∃ S ∈ K, a ∈ S then #K else 0 := by
  have h : ∀ S : Finset (Fin N), Odd (S ∩ {a}).card ↔ a ∈ S := by
    intro S
    by_cases ha : a ∈ S <;> simp [ha]
  simpa only [h] using two_mul_card_odd_inter hK {a}

/-- For a family `K` of sets of cells closed under symmetric difference, twice the sum of the
sizes of the members is `|K|` times the number of cells that lie in some member. -/
theorem two_mul_sum_card {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) :
    2 * ∑ S ∈ K, #S = #K * #{a | ∃ S ∈ K, a ∈ S} := by
  have h : ∑ S ∈ K, #S = ∑ a, #{S ∈ K | a ∈ S} := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  rw [h, Finset.mul_sum, Finset.sum_congr rfl fun a _ => two_mul_card_mem hK a,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- In a family `K` of sets of cells closed under symmetric difference, either no member or
exactly half of the members have odd size. -/
theorem two_mul_card_odd {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) :
    2 * #{S ∈ K | Odd #S} = if ∃ S ∈ K, Odd #S then #K else 0 := by
  simpa only [Finset.inter_univ] using two_mul_card_odd_inter hK Finset.univ

/-- In a family `K` of sets of cells closed under symmetric difference, either all members or
exactly half of the members have even size. -/
theorem two_mul_card_even {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) :
    2 * #{S ∈ K | Even #S} = if ∀ S ∈ K, Even #S then 2 * #K else #K := by
  have h1 := two_mul_card_odd hK
  have h2 := Finset.card_filter_add_card_filter_not (s := K) (fun S => Odd #S)
  simp only [Nat.not_odd_iff_even] at h2
  split_ifs with h
  · rw [Finset.filter_true_of_mem h]
  · simp only [not_forall, Nat.not_even_iff_odd, exists_prop] at h
    rw [ite_eq_left h] at h1
    omega

/-- The members of even size of a family closed under symmetric difference form a family closed
under symmetric difference. -/
theorem symmDiff_mem_filter_even {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) :
    ∀ S ∈ ({S ∈ K | Even #S} : Finset _), ∀ T ∈ ({S ∈ K | Even #S} : Finset _),
      S ∆ T ∈ ({S ∈ K | Even #S} : Finset _) := by
  intro S hS T hT
  rw [Finset.mem_filter] at hS hT ⊢
  have h := odd_symmDiff_inter S T Finset.univ
  simp only [Finset.inter_univ, ← Nat.not_even_iff_odd, hS.2, hT.2] at h
  exact ⟨hK S hS.1 T hT.1, by tauto⟩

/-- A nonempty family of sets of cells closed under symmetric difference has a power of two
members. -/
theorem exists_card_eq_two_pow {K : Finset (Finset (Fin N))} (hne : K.Nonempty)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) : ∃ k, #K = 2 ^ k := by
  have h : ∀ B : Finset (Fin N), ∃ k, #K = 2 ^ k * #{S ∈ K | Disjoint S B} := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a B _ ih =>
      obtain ⟨k, hk⟩ := ih
      set L : Finset (Finset (Fin N)) := {S ∈ K | Disjoint S B} with hL
      have hLcl : ∀ S ∈ L, ∀ T ∈ L, S ∆ T ∈ L := by
        intro S hS T hT
        rw [hL, Finset.mem_filter] at hS hT ⊢
        exact ⟨hK S hS.1 T hT.1, (hS.2.sup_left hT.2).mono_left symmDiff_le_sup⟩
      have hfil : ({S ∈ K | Disjoint S (insert a B)} : Finset _) = {S ∈ L | a ∉ S} := by
        rw [hL, Finset.filter_filter]
        refine Finset.filter_congr fun S _ => ?_
        rw [Finset.disjoint_insert_right, and_comm]
      have h1 := two_mul_card_mem hLcl a
      have h2 := Finset.card_filter_add_card_filter_not (s := L) (fun S => a ∈ S)
      rw [hfil]
      split_ifs at h1
      · exact ⟨k + 1, by rw [hk, pow_succ, mul_assoc]; congr 1; omega⟩
      · exact ⟨k, by rw [hk]; congr 1; omega⟩
  obtain ⟨k, hk⟩ := h Finset.univ
  obtain ⟨S, hS⟩ := hne
  have h0 : ∅ ∈ K := by simpa using hK S hS S hS
  have h1 : ({S ∈ K | Disjoint S Finset.univ} : Finset _) = {∅} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun hT => disjoint_top.mp hT.2
    · rintro rfl
      exact ⟨h0, Finset.disjoint_empty_left _⟩
  exact ⟨k, by rw [hk, h1, Finset.card_singleton, mul_one]⟩

/-! ### The comparison weights -/

/-- The parity coefficient of the comparison weights: `2` if `N ≡ 0 (mod 4)`, `1` if
`N ≡ 1 (mod 4)` and `0` otherwise. -/
def dualParity (N : ℕ) : ℤ := if N % 4 = 0 then 2 else if N % 4 = 1 then 1 else 0

/-- The comparison weight of the sets of size `k`:
`2 ^ (N - 1) * (s * (2 k - N) + dualParity N * (-1) ^ k)` with slope `s = 5` if
`N ≡ 0, 1 (mod 4)` and `s = 4` otherwise. -/
def dualWeight (N k : ℕ) : ℤ :=
  2 ^ (N - 1) * ((if N % 4 = 0 ∨ N % 4 = 1 then 5 else 4) * (2 * (k : ℤ) - N) +
    dualParity N * (-1) ^ k)

/-- The parity coefficient is nonnegative. -/
theorem dualParity_nonneg (N : ℕ) : 0 ≤ dualParity N := by
  unfold dualParity
  split_ifs <;> norm_num

/-- The comparison weight of the empty set is `-2 ^ (N - 1) * rankFactor N`. -/
theorem dualWeight_zero (hN : 1 ≤ N) : dualWeight N 0 = -(2 ^ (N - 1) * (rankFactor N : ℤ)) := by
  rw [dualWeight, ← mul_neg]
  congr 1
  unfold rankFactor dualParity
  split_ifs <;> omega

/-- The powers of four in terms of the excess `j = 2 k - N`. -/
private theorem four_pow_eq (hN : 1 ≤ N) {k j : ℕ} (h : 2 * k = N + j) :
    (4 : ℤ) ^ k = 2 ^ (N - 1) * 2 ^ (j + 1) := by
  rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- The gap `4 ^ (N / 2 + 1)` is `8` or `4` times `2 ^ (N - 1)`. -/
private theorem four_pow_half (hN : 1 ≤ N) :
    (4 : ℤ) ^ (N / 2 + 1) = 2 ^ (N - 1) * if N % 2 = 0 then 8 else 4 := by
  split_ifs with h
  · rw [four_pow_eq hN (j := 2) (by omega)]
    norm_num
  · rw [four_pow_eq hN (j := 1) (by omega)]
    norm_num

/-- At a size below `N / 2` the comparison weight is at most `-4 ^ (N / 2 + 1)`. -/
theorem dualWeight_le_neg {k : ℕ} (hk : 2 * k < N) : dualWeight N k ≤ -4 ^ (N / 2 + 1) := by
  rw [four_pow_half (by omega), dualWeight, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold dualParity
  rcases Nat.even_or_odd k with h | h <;> rw [h.neg_one_pow] <;> obtain ⟨r, hr⟩ := h <;>
    split_ifs <;> omega

/-- `5 j + 10 ≤ 2 ^ (j + 1)` for every `j ≥ 4`. -/
private theorem five_mul_add_ten_le (j : ℕ) (hj : 4 ≤ j) : 5 * j + 10 ≤ 2 ^ (j + 1) := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    omega

/-- At a size `k > N / 2` the comparison weight equals `4 ^ k` if `k = N / 2 + 1` or if
`N ≡ 1 (mod 4)` and `k = N / 2 + 2`; otherwise it is at most `4 ^ k - 4 ^ (N / 2 + 1)`. -/
private theorem dualWeight_high (hN : 1 ≤ N) {k : ℕ} (hk : N < 2 * k) :
    if k = N / 2 + 1 ∨ N % 4 = 1 ∧ k = N / 2 + 2 then dualWeight N k = 4 ^ k
      else dualWeight N k + 4 ^ (N / 2 + 1) ≤ 4 ^ k := by
  obtain ⟨j, hj⟩ : ∃ j, 2 * k = N + j := ⟨2 * k - N, by omega⟩
  have hjz : 2 * (k : ℤ) - N = j := by omega
  rw [four_pow_eq hN hj, four_pow_half hN, dualWeight, hjz, ← mul_add]
  have hP : 4 ≤ j → 5 * (j : ℤ) + 10 ≤ 2 ^ (j + 1) := fun h => by
    exact_mod_cast five_mul_add_ten_le j h
  unfold dualParity
  by_cases hc : k = N / 2 + 1 ∨ N % 4 = 1 ∧ k = N / 2 + 2
  · rw [ite_eq_left hc]
    congr 1
    have hj4 : j < 4 := by omega
    rcases Nat.even_or_odd k with h | h <;> rw [h.neg_one_pow] <;> obtain ⟨r, hr⟩ := h <;>
      interval_cases j <;> norm_num <;> split_ifs <;> omega
  · rw [ite_eq_right hc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_or_gt 4 j with hj4 | hj4
    · have hP' := hP hj4
      generalize (2 : ℤ) ^ (j + 1) = P at hP' ⊢
      rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> split_ifs <;> omega
    · rcases Nat.even_or_odd k with h | h <;> rw [h.neg_one_pow] <;> obtain ⟨r, hr⟩ := h <;>
        interval_cases j <;> norm_num <;> split_ifs <;> omega

/-- At the size `N / 2` the comparison weight is `4 ^ k` if `N ≡ 0 (mod 4)` and zero if
`N ≡ 2 (mod 4)`. -/
private theorem dualWeight_mid (hN : 1 ≤ N) {k : ℕ} (hk : 2 * k = N) :
    dualWeight N k = if N % 4 = 0 then 4 ^ k else 0 := by
  have hkz : 2 * (k : ℤ) - N = 0 := by omega
  rw [four_pow_eq hN (j := 0) (by omega), dualWeight, hkz, dualParity]
  split_ifs with h1 h2 <;> try omega
  · rw [Even.neg_one_pow ⟨k / 2, by omega⟩]
    norm_num

/-- The comparison weights are at most the powers of four. -/
theorem dualWeight_le (hN : 1 ≤ N) (k : ℕ) : dualWeight N k ≤ 4 ^ k := by
  have h4 : (0 : ℤ) < 4 ^ k := by positivity
  have h4' : (0 : ℤ) < 4 ^ (N / 2 + 1) := by positivity
  rcases lt_trichotomy (2 * k) N with h | h | h
  · linarith [dualWeight_le_neg h]
  · rw [dualWeight_mid hN h]
    split_ifs <;> omega
  · have := dualWeight_high hN h
    split_ifs at this <;> omega

/-- The tight sizes. The comparison weight equals `4 ^ k` exactly at `k = N / 2 + 1`, for
`N ≡ 0 (mod 4)` also at `k = N / 2`, and for `N ≡ 1 (mod 4)` also at `k = N / 2 + 2`. -/
theorem dualWeight_eq_iff (hN : 1 ≤ N) (k : ℕ) : dualWeight N k = 4 ^ k ↔
    k = N / 2 + 1 ∨ N % 4 = 0 ∧ k = N / 2 ∨ N % 4 = 1 ∧ k = N / 2 + 2 := by
  have h4 : (0 : ℤ) < 4 ^ k := by positivity
  have h4' : (0 : ℤ) < 4 ^ (N / 2 + 1) := by positivity
  rcases lt_trichotomy (2 * k) N with h | h | h
  · have := dualWeight_le_neg h
    exact iff_of_false (by omega) (by omega)
  · rw [dualWeight_mid hN h]
    split_ifs with h0
    · exact iff_of_true rfl (by omega)
    · exact iff_of_false h4.ne (by omega)
  · have := dualWeight_high hN h
    split_ifs at this with hc
    · exact iff_of_true this (by omega)
    · exact iff_of_false (by omega) (by omega)

/-- The gap above. A size `k > N / 2` at which the comparison weight differs from `4 ^ k` has
`4 ^ k - dualWeight N k ≥ 4 ^ (N / 2 + 1)`. -/
theorem dualWeight_add_le (hN : 1 ≤ N) {k : ℕ} (hk : N < 2 * k) (hne : dualWeight N k ≠ 4 ^ k) :
    dualWeight N k + 4 ^ (N / 2 + 1) ≤ 4 ^ k := by
  have := dualWeight_high hN hk
  split_ifs at this
  · exact absurd this hne
  · exact this

/-! ### The excess of the rank -/

/-- The exact excess of the rank. For a fair law `c` on `N ≥ 1` cells, `c ∅` times the rank
`∑ S with 0 < c S, 4 ^ |S|` is `c ∅ * (1 + 2 ^ (N - 1) * rankFactor N)` plus
`2 ^ (N - 1) * dualParity N` times the flip value at the set of all cells plus the sum of the
excesses `4 ^ |S| * c ∅ - dualWeight N |S| * c S` over the nonempty sets of positive weight. -/
theorem empty_mul_rank_eq (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c) :
    c ∅ * ((∑ S with 0 < c S, 4 ^ #S : ℕ) : ℝ) =
      c ∅ * ((1 + 2 ^ (N - 1) * rankFactor N : ℕ) : ℝ) +
        2 ^ (N - 1) * dualParity N * mixture c 1 (signFlip Finset.univ) +
        ∑ S with 0 < c S ∧ S ≠ ∅, (4 ^ #S * c ∅ - dualWeight N #S * c S) := by
  have hpt : ∀ S, c ∅ * (if 0 < c S then (4 : ℝ) ^ #S else 0) =
      ((if S = ∅ then c ∅ * (1 + 2 ^ (N - 1) * (rankFactor N : ℝ)) else 0) +
        dualWeight N #S * c S) +
        if 0 < c S ∧ S ≠ ∅ then 4 ^ #S * c ∅ - dualWeight N #S * c S else 0 := by
    intro S
    have h0 : (dualWeight N 0 : ℝ) = -(2 ^ (N - 1) * (rankFactor N : ℝ)) := by
      exact_mod_cast dualWeight_zero hN
    rcases (hc.nonneg S).eq_or_lt with h | h
    · by_cases hS : S = ∅
      · subst hS
        simp [← h]
      · simp [← h, hS]
    · by_cases hS : S = ∅
      · subst hS
        simp only [h, Finset.card_empty, h0, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
        ring
      · simp only [h, hS, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
        ring
  have hw : ∑ S, (dualWeight N #S : ℝ) * c S =
      2 ^ (N - 1) * dualParity N * mixture c 1 (signFlip Finset.univ) := by
    have hexp : ∀ S : Finset (Fin N), (dualWeight N #S : ℝ) * c S =
        2 ^ (N - 1) * (if N % 4 = 0 ∨ N % 4 = 1 then 5 else 4) *
          (2 * (c S * (#S : ℝ)) - N * c S) +
          2 ^ (N - 1) * dualParity N * (c S * (-1) ^ #S) := by
      intro S
      rw [dualWeight]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun S _ => hexp S, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_mul_card hc.sum_mem, sum_eq_one hc ⟨0, hN⟩, mixture_one_flip]
    simp only [Finset.inter_univ]
    ring
  push_cast
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum, Finset.sum_congr rfl fun S _ => hpt S,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hw, Finset.sum_ite_eq' Finset.univ ∅]
  simp

/-- The excess of a set of cells is nonnegative when its weight lies between zero and the weight
of the empty set. -/
theorem excess_nonneg (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} {S : Finset (Fin N)}
    (h0 : 0 ≤ c S) (hle : c S ≤ c ∅) : 0 ≤ 4 ^ #S * c ∅ - dualWeight N #S * c S := by
  have h : (dualWeight N #S : ℝ) ≤ 4 ^ #S := by exact_mod_cast dualWeight_le hN #S
  have h1 := mul_le_mul_of_nonneg_right h h0
  have h2 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 4 ^ #S)
  linarith

/-- The budget. Let `c` be a fair law on `N ≥ 1` cells in which no set carries more weight than
the empty set and whose rank exceeds `1 + 2 ^ (N - 1) * rankFactor N` by at most `β`. Then
`2 ^ (N - 1) * dualParity N` times the flip value at the set of all cells plus the total excess
of any family `F` of nonempty sets of positive weight is at most `β * c ∅`. -/
theorem parity_add_sum_excess_le (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) {β : ℕ}
    (hβ : ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β)
    {F : Finset (Finset (Fin N))} (hF : ∀ S ∈ F, 0 < c S ∧ S ≠ ∅) :
    2 ^ (N - 1) * dualParity N * mixture c 1 (signFlip Finset.univ) +
      ∑ S ∈ F, (4 ^ #S * c ∅ - dualWeight N #S * c S) ≤ β * c ∅ := by
  have h1 : ((∑ S with 0 < c S, 4 ^ #S : ℕ) : ℝ) ≤
      ((1 + 2 ^ (N - 1) * rankFactor N : ℕ) : ℝ) + β := by exact_mod_cast hβ
  have h2 := mul_le_mul_of_nonneg_left h1 (hc.nonneg ∅)
  rw [empty_mul_rank_eq hN hc] at h2
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun S => 4 ^ #S * c ∅ - dualWeight N #S * c S)
    (fun S hS => by simpa using hF S hS :
      F ⊆ ({S | 0 < c S ∧ S ≠ ∅} : Finset (Finset (Fin N))))
    fun S _ _ => excess_nonneg hN (hc.nonneg S) (hle S)
  linarith

/-- The budget without the parity term, which is nonnegative when the flip value at the set of
all cells is. -/
theorem sum_excess_le (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) {β : ℕ}
    (hβ : ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β)
    {F : Finset (Finset (Fin N))} (hF : ∀ S ∈ F, 0 < c S ∧ S ≠ ∅) :
    ∑ S ∈ F, (4 ^ #S * c ∅ - dualWeight N #S * c S) ≤ β * c ∅ := by
  have h1 : (0 : ℝ) ≤ dualParity N := by exact_mod_cast dualParity_nonneg N
  have h2 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (N - 1)) h1) hpar
  linarith [parity_add_sum_excess_le hN hc hle hβ hF]

/-- If the rank of the law exceeds `1 + 2 ^ (N - 1) * rankFactor N` by at most `β`, the excess of
every nonempty set of positive weight is at most `β * c ∅`. -/
theorem excess_le (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) {β : ℕ}
    (hβ : ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β)
    {S : Finset (Fin N)} (hS : 0 < c S) (hS0 : S ≠ ∅) :
    4 ^ #S * c ∅ - dualWeight N #S * c S ≤ β * c ∅ := by
  have h := sum_excess_le hN hc hle hpar hβ (F := {S})
    fun T hT => by rw [Finset.mem_singleton.mp hT]; exact ⟨hS, hS0⟩
  rwa [Finset.sum_singleton] at h

/-- First exclusion rule. If the rank exceeds `1 + 2 ^ (N - 1) * rankFactor N` by at most `β`,
every nonempty set `S` of positive weight whose comparison weight is nonnegative satisfies
`4 ^ |S| - dualWeight N |S| ≤ β`. -/
theorem four_pow_sub_dualWeight_le (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) {β : ℕ}
    (hβ : ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β)
    {S : Finset (Fin N)} (hS : 0 < c S) (hS0 : S ≠ ∅) (hw : 0 ≤ dualWeight N #S) :
    4 ^ #S - dualWeight N #S ≤ β := by
  have h := excess_le hN hc hle hpar hβ hS hS0
  have hw' : (0 : ℝ) ≤ dualWeight N #S := by exact_mod_cast hw
  have h1 := mul_le_mul_of_nonneg_left (hle S) hw'
  have h2 : ((4 : ℝ) ^ #S - dualWeight N #S) * c ∅ ≤ β * c ∅ := by linarith
  exact_mod_cast le_of_mul_le_mul_right h2 (hS.trans_le (hle S))

/-- Second exclusion rule. Let the rank exceed `1 + 2 ^ (N - 1) * rankFactor N` by at most `β`,
and let `F` be a family of sets of positive weight of tight sizes `k` with `4 ^ k ≥ u`. Every
nonempty set `S` of positive weight whose comparison weight is at most zero and whose deficit
`c ∅ - c S` is at most the total deficit of `F` satisfies
`4 ^ |S| + min (-dualWeight N |S|) u ≤ β`. -/
theorem four_pow_add_min_le (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) {β u : ℕ}
    (hβ : ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β)
    {F : Finset (Finset (Fin N))}
    (hF : ∀ T ∈ F, 0 < c T ∧ dualWeight N #T = 4 ^ #T ∧ u ≤ 4 ^ #T)
    {S : Finset (Fin N)} (hS : 0 < c S) (hS0 : S ≠ ∅) (hw : dualWeight N #S ≤ 0)
    (hdef : c ∅ - c S ≤ ∑ T ∈ F, (c ∅ - c T)) :
    4 ^ #S + min (-dualWeight N #S) u ≤ β := by
  have hSF : S ∉ F := fun h => by
    have h1 := (hF S h).2.1
    have h2 : (0 : ℤ) < 4 ^ #S := by positivity
    omega
  have hne : ∀ T ∈ F, T ≠ ∅ := by
    rintro T hT rfl
    have h1 := (hF ∅ hT).2.1
    rw [Finset.card_empty, dualWeight_zero hN, pow_zero] at h1
    have h2 : (0 : ℤ) ≤ 2 ^ (N - 1) * (rankFactor N : ℤ) := by positivity
    omega
  have h := sum_excess_le hN hc hle hpar hβ (F := insert S F) fun T hT => by
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact ⟨hS, hS0⟩
    · exact ⟨(hF T hT).1, hne T hT⟩
  rw [Finset.sum_insert hSF] at h
  have hsum : u * ∑ T ∈ F, (c ∅ - c T) ≤
      ∑ T ∈ F, (4 ^ #T * c ∅ - dualWeight N #T * c T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT => ?_
    have h1 : (dualWeight N #T : ℝ) = 4 ^ #T := by exact_mod_cast (hF T hT).2.1
    have h2 : (u : ℝ) ≤ 4 ^ #T := by exact_mod_cast (hF T hT).2.2
    rw [h1, ← mul_sub]
    exact mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (hle T))
  have hd : 0 ≤ ∑ T ∈ F, (c ∅ - c T) := Finset.sum_nonneg fun T _ => sub_nonneg.mpr (hle T)
  set m : ℤ := min (-dualWeight N #S) u with hm
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast le_min (by omega : 0 ≤ -dualWeight N #S) (by simp)
  have hm1 : (m : ℝ) ≤ -dualWeight N #S := by exact_mod_cast min_le_left _ _
  have hm2 : (m : ℝ) ≤ u := by exact_mod_cast min_le_right _ _
  have h1 := mul_le_mul_of_nonneg_right hm1 hS.le
  have h2 := mul_le_mul_of_nonneg_right hm2 hd
  have h3 := mul_le_mul_of_nonneg_left hdef hm0
  have h4 : ((4 : ℝ) ^ #S + m) * c ∅ ≤ β * c ∅ := by linarith
  exact_mod_cast le_of_mul_le_mul_right h4 (hS.trans_le (hle S))

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting
