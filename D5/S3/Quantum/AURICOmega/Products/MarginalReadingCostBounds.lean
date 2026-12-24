/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingCostBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Lower bounds for the rank of a fair law by the count and the weight of its large sets. -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound

/-! Lower bounds for the rank of a fair law by the number and the weight of its large sets.

Let `c` be a fair law on `N` cells in which no set carries more weight than the empty set; this
holds when all flip values are nonnegative. The excess `rankExcess c` is the amount by which the
rank `∑ S with 0 < c S, 4 ^ |S|` exceeds `1 + 2 ^ (N - 1) * rankFactor N`, in units of
`2 ^ (N - 1)`. A set of positive weight is large if it has at least `N / 2` cells, and small if
it is nonempty and has fewer. Let `m` be the number of large sets, and let `X` and `W` be the
total weights of the large and of the small sets, divided by `c ∅`.

In units of `2 ^ (N - 1)` a set `S` contributes `4 ^ |S| = 2 ^ (e + 1)` to the rank, where
`e = 2 |S| - N`. Fairness makes the sum of `e * c S / c ∅` over the nonempty sets equal to `N`,
and if the flip value at the set of all cells is nonnegative, the sum of `(-1) ^ |S| * c S / c ∅`
over them is at least `-1`. So an inequality
`2 ^ (e + 1) ≥ y₃ + t * (y₁ * e + y₂ * (-1) ^ |S| - a)` for all sizes and `0 < t ≤ 1` turns into
a lower bound for the excess. Four choices of the coefficients bound the excess from below by a
multiple of `m + 1 - windowModulus N`, and three more by a multiple of `windowModulus N - 1 - X`
plus a multiple of `W`. -/

noncomputable section

open scoped Finset

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingMassBound

variable {N : ℕ}

/-! ### Large and small sets, and the excess -/

/-- The sets of positive weight with at least `N / 2` cells. -/
def largeSets (c : Finset (Fin N) → ℝ) : Finset (Finset (Fin N)) := {S | 0 < c S ∧ N ≤ 2 * #S}

/-- The nonempty sets of positive weight with fewer than `N / 2` cells. -/
def smallSets (c : Finset (Fin N) → ℝ) : Finset (Finset (Fin N)) :=
  {S | 0 < c S ∧ S ≠ ∅ ∧ 2 * #S < N}

/-- The total weight of the sets of positive weight with at least `N / 2` cells, divided by the
weight of the empty set. -/
def largeMass (c : Finset (Fin N) → ℝ) : ℝ := ∑ S ∈ largeSets c, c S / c ∅

/-- The total weight of the nonempty sets of positive weight with fewer than `N / 2` cells, divided
by the weight of the empty set. -/
def smallMass (c : Finset (Fin N) → ℝ) : ℝ := ∑ S ∈ smallSets c, c S / c ∅

/-- The amount by which the rank `∑ S with 0 < c S, 4 ^ |S|` exceeds
`1 + 2 ^ (N - 1) * rankFactor N`, in units of `2 ^ (N - 1)`. -/
def rankExcess (c : Finset (Fin N) → ℝ) : ℝ :=
  (∑ S with 0 < c S, 4 ^ #S - (1 + 2 ^ (N - 1) * rankFactor N)) / 2 ^ (N - 1)

/-- The rank in terms of the excess. -/
theorem rank_eq (c : Finset (Fin N) → ℝ) : ((∑ S with 0 < c S, 4 ^ #S : ℕ) : ℝ) =
    1 + 2 ^ (N - 1) * rankFactor N + 2 ^ (N - 1) * rankExcess c := by
  rw [rankExcess, mul_div_cancel₀ _ (by positivity)]
  push_cast
  ring

/-- A lower bound for the excess as an inequality of natural numbers: `a ≤ b * rankExcess c` holds
exactly when `b` times the rank is at least `b * (1 + 2 ^ (N - 1) * rankFactor N) +
a * 2 ^ (N - 1)`. -/
theorem add_le_mul_rank_iff (c : Finset (Fin N) → ℝ) (a b : ℕ) :
    b * (1 + 2 ^ (N - 1) * rankFactor N) + a * 2 ^ (N - 1) ≤ b * ∑ S with 0 < c S, 4 ^ #S ↔
      (a : ℝ) ≤ b * rankExcess c := by
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul b (∑ S with 0 < c S, 4 ^ #S), rank_eq]
  refine Iff.trans ?_ (mul_le_mul_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ (N - 1)))
  push_cast
  constructor <;> intro h <;> linarith

/-- The weight of the small sets relative to the empty set is nonnegative if the weight of the empty
set is. -/
theorem smallMass_nonneg {c : Finset (Fin N) → ℝ} (h0 : 0 ≤ c ∅) : 0 ≤ smallMass c :=
  Finset.sum_nonneg fun S hS => by
    simp only [smallSets, Finset.mem_filter] at hS
    exact div_nonneg hS.2.1.le h0

/-- If no set carries more weight than the empty set, the weight of the large sets relative to the
weight of the empty set is at most their number. -/
theorem largeMass_le_card {c : Finset (Fin N) → ℝ} (hle : ∀ S, c S ≤ c ∅) :
    largeMass c ≤ #(largeSets c) := by
  have h := Finset.sum_le_card_nsmul (largeSets c) (fun S => c S / c ∅) 1 fun S hS => by
    simp only [largeSets, Finset.mem_filter] at hS
    exact (div_le_one (hS.2.1.trans_le (hle S))).mpr (hle S)
  simpa [largeMass] using h

/-- The mass bound for the large sets. Let `c` be nonnegative weights with nonnegative flip values.
If there are fewer than `2 * 2 ^ p - 1` large sets, their weight relative to the empty set is at
most `2 ^ p - 1` plus `2 ^ p / (2 * 2 ^ p - 1 - m)` times that of the small sets, where `m` is the
number of large sets. -/
theorem largeMass_le {c : Finset (Fin N) → ℝ} (hc : ∀ S, 0 ≤ c S)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) {p : ℕ} (hp : #(largeSets c) + 1 < 2 * 2 ^ p) :
    largeMass c ≤ 2 ^ p - 1 + 2 ^ p / (2 * 2 ^ p - 1 - #(largeSets c)) * smallMass c := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : #(largeSets c) ≤ 1 := by simpa using Finset.card_le_univ (largeSets c)
    have h2 : #(largeSets c) + 1 ≤ 2 ^ p := by omega
    have h3 : ((#(largeSets c) : ℝ) + 1) ≤ 2 ^ p := by exact_mod_cast h2
    have h4 : smallMass c = 0 := by simp [smallMass, smallSets]
    rw [h4, mul_zero]
    linarith [largeMass_le_card (le_empty hf)]
  have h0 : ∅ ∉ largeSets c := by
    simp only [largeSets, Finset.mem_filter, Finset.card_empty]
    omega
  have h := sum_div_le_of_card_lt hc hf h0 hp
  have h1 : ({S | 0 < c S ∧ S ≠ ∅ ∧ S ∉ largeSets c} : Finset (Finset (Fin N))) = smallSets c := by
    ext S
    simp only [largeSets, smallSets, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_le]
    tauto
  rwa [h1] at h

/-! ### Certificates -/

/-- A certificate for the rank. Suppose that a size `k ≤ N` with `2 k = N + j` satisfies
`y₃ ≤ 2 ^ (j + 1)` and `y₃ + (y₁ * j + y₂ * (-1) ^ k - a) ≤ 2 ^ (j + 1)`, and that a size `k ≥ 1`
with `2 k = N - j`, `j > 0`, satisfies `-y₁ * j + y₂ * (-1) ^ k + b ≤ 2 / 2 ^ j`. Let `c` be a fair
law of `N ≥ 1` cells in which no set carries more weight than the empty set, and let `y₂` times its
flip value at the set of all cells be nonnegative. Then the excess of the rank is at least
`y₃ * m + y₁ * N - y₂ - a * X + b * W - rankFactor N`, where `m` is the number of large sets and
`X` and `W` are the weights of the large and of the small sets relative to the empty set. -/
theorem le_rankExcess (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hle : ∀ S, c S ≤ c ∅) {y₁ y₂ y₃ a b : ℝ}
    (hpar : 0 ≤ y₂ * mixture c 1 (signFlip Finset.univ))
    (hlarge : ∀ k j : ℕ, k ≤ N → 2 * k = N + j → y₃ ≤ 2 ^ (j + 1) ∧
      y₃ + (y₁ * j + y₂ * (-1) ^ k - a) ≤ 2 ^ (j + 1))
    (hsmall : ∀ k j : ℕ, 1 ≤ k → 2 * k + j = N → 0 < j →
      -(y₁ * j) + y₂ * (-1) ^ k + b ≤ 2 / 2 ^ j) :
    y₃ * #(largeSets c) + y₁ * N - y₂ - a * largeMass c + b * smallMass c - rankFactor N ≤
      rankExcess c := by
  have h1 := sum_eq_one hc ⟨0, hN⟩
  have h0 : 0 < c ∅ := by
    by_contra h
    linarith [Finset.sum_nonpos fun S (_ : S ∈ Finset.univ) => (hle S).trans (not_lt.mp h)]
  have hu : (0 : ℝ) < 2 ^ (N - 1) := by positivity
  have hfair : ∑ S, c S / c ∅ * (2 * (#S : ℝ) - N) = 0 := by
    have h : ∀ S, c S / c ∅ * (2 * (#S : ℝ) - N) = (2 * (c S * #S) - N * c S) / c ∅ :=
      fun S => by ring
    rw [Finset.sum_congr rfl fun S _ => h S, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_mul_card hc.sum_mem, h1]
    ring
  have h2 : 0 ≤ y₂ * ∑ S, c S / c ∅ * (-1) ^ #S := by
    have h := div_nonneg hpar h0.le
    rw [mixture_one_flip, mul_div_assoc, Finset.sum_div] at h
    refine h.trans_eq (congrArg _ (Finset.sum_congr rfl fun S _ => ?_))
    rw [Finset.inter_univ]
    ring
  have hpt : ∀ S : Finset (Fin N),
      y₁ * (c S / c ∅ * (2 * (#S : ℝ) - N)) + y₂ * (c S / c ∅ * (-1) ^ #S) +
        (if S ∈ largeSets c then y₃ - a * (c S / c ∅) else 0) +
        (if S ∈ smallSets c then b * (c S / c ∅) else 0) ≤
      (if 0 < c S then (4 : ℝ) ^ #S / 2 ^ (N - 1) else 0) +
        if S = ∅ then -(y₁ * N) + y₂ - 1 / 2 ^ (N - 1) else 0 := by
    intro S
    simp only [largeSets, smallSets, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (hc.nonneg S).eq_or_lt with hS | hS
    · have hS0 : S ≠ ∅ := by
        rintro rfl
        exact h0.ne hS
      simp [← hS, hS0]
    have hx0 : 0 < c S / c ∅ := div_pos hS h0
    have hx1 : c S / c ∅ ≤ 1 := (div_le_one h0).mpr (hle S)
    by_cases hS0 : S = ∅
    · subst hS0
      have hN0 : ¬ N ≤ 0 := by omega
      simp only [h0, Finset.card_empty, hN0, mul_zero, and_false, ne_eq, not_true_eq_false,
        false_and, div_self h0.ne', Nat.cast_zero, pow_zero, ↓reduceIte]
      apply le_of_eq
      ring
    generalize c S / c ∅ = x at hx0 hx1
    rcases le_or_gt N (2 * #S) with hN2 | hN2
    · obtain ⟨j, hj⟩ : ∃ j, 2 * #S = N + j := ⟨2 * #S - N, by omega⟩
      obtain ⟨h2, h3⟩ := hlarge #S j (by simpa using Finset.card_le_univ S) hj
      have hjr : 2 * (#S : ℝ) - N = j := by
        have : (2 * #S : ℝ) = N + j := by exact_mod_cast hj
        linarith
      have h4 : (4 : ℝ) ^ #S / 2 ^ (N - 1) = 2 ^ (j + 1) := by
        rw [div_eq_iff hu.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        omega
      simp only [hS, hS0, hN2, hN2.not_gt, and_self, and_false, ↓reduceIte, hjr, h4]
      have h5 := mul_le_mul_of_nonneg_left h3 hx0.le
      have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hx1)
      linarith
    · obtain ⟨j, hj⟩ : ∃ j, 2 * #S + j = N := ⟨N - 2 * #S, by omega⟩
      have h3 := hsmall #S j (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)) hj
        (by omega)
      have hjr : 2 * (#S : ℝ) - N = -j := by
        have : (2 * #S + j : ℝ) = N := by exact_mod_cast hj
        linarith
      have h4 : (4 : ℝ) ^ #S / 2 ^ (N - 1) = 2 / 2 ^ j := by
        rw [div_eq_div_iff hu.ne' (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
          ← pow_add, ← pow_succ']
        congr 1
        omega
      simp only [hS, hS0, hN2, hN2.not_ge, and_false, ↓reduceIte, hjr, h4, ne_eq,
        not_false_eq_true, and_self]
      have h5 := mul_le_mul_of_nonneg_left h3 hx0.le
      have h6 : x * (2 / 2 ^ j) ≤ 2 / 2 ^ j := mul_le_of_le_one_left (by positivity) hx1
      linarith
  have h := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hpt S
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hfair, ← Finset.sum_filter, ← Finset.sum_div] at h
  have h3 : rankExcess c =
      (∑ S with 0 < c S, 4 ^ #S) / 2 ^ (N - 1) - 1 / 2 ^ (N - 1) - rankFactor N := by
    rw [rankExcess]
    field_simp
    ring
  rw [h3]
  simp only [largeMass, smallMass, ← Finset.sum_div]
  linarith

/-- `12 j + 4 ≤ 2 ^ (j + 1)` for every `j ≥ 5`. -/
theorem twelve_mul_add_four_le {j : ℕ} (hj : 5 ≤ j) : (12 * j + 4 : ℝ) ≤ 2 ^ (j + 1) := by
  have h : 12 * j + 4 ≤ 2 ^ (j + 1) := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      rw [pow_succ]
      omega
  exact_mod_cast h

/-- The sign `(-1) ^ k` from the parity of `k`. -/
private theorem sign_eq (k : ℕ) :
    k % 2 = 0 ∧ (-1 : ℝ) ^ k = 1 ∨ k % 2 = 1 ∧ (-1 : ℝ) ^ k = -1 := by
  rcases Nat.even_or_odd k with h | h
  · exact Or.inl ⟨Nat.even_iff.mp h, h.neg_one_pow⟩
  · exact Or.inr ⟨Nat.odd_iff.mp h, h.neg_one_pow⟩

/-- A certificate condition at the sizes above `N / 2`: it suffices to check `j ≤ 4` with the parity
that `N mod 4` prescribes, and that the left side grows at most like `12 j + 4`. -/
private theorem large_of {y₁ y₂ y₃ a : ℝ} (h0 : 0 ≤ y₂) (h12 : y₁ ≤ 12)
    (h4 : y₃ + y₂ - a ≤ 4) (h4' : y₃ ≤ 4) {k j : ℕ}
    (hj : j < 5 → y₃ ≤ 2 ^ (j + 1) ∧ y₃ + (y₁ * j + y₂ * (-1) ^ k - a) ≤ 2 ^ (j + 1)) :
    y₃ ≤ 2 ^ (j + 1) ∧ y₃ + (y₁ * j + y₂ * (-1) ^ k - a) ≤ 2 ^ (j + 1) := by
  rcases lt_or_ge j 5 with h | h
  · exact hj h
  · have h1 := twelve_mul_add_four_le h
    have h2 := mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg (α := ℝ) j)
    have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨by linarith, ?_⟩
    rcases sign_eq k with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> linarith

/-- A certificate condition at the sizes below `N / 2`: it suffices to check `j ≤ 2` with the parity
that `N mod 4` prescribes, and that the left side is nonpositive for `j ≥ 3`. -/
private theorem small_of {y₁ y₂ b : ℝ} (h0 : 0 ≤ y₂) (h1 : 0 ≤ y₁) (h3 : y₂ + b ≤ 3 * y₁)
    {k j : ℕ} (hj : j < 3 → -(y₁ * j) + y₂ * (-1) ^ k + b ≤ 2 / 2 ^ j) :
    -(y₁ * j) + y₂ * (-1) ^ k + b ≤ 2 / 2 ^ j := by
  rcases lt_or_ge j 3 with h | h
  · exact hj h
  · have h2 : (3 : ℝ) ≤ j := by exact_mod_cast h
    have h4 := mul_le_mul_of_nonneg_left h2 h1
    refine le_trans ?_ (by positivity : (0 : ℝ) ≤ 2 / 2 ^ j)
    rcases sign_eq k with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> linarith

/-! ### The count bound and the weight bound -/

/-- The factor of the rank bound and the number `windowModulus N`, by the residue of `N` modulo
four. -/
theorem rankFactor_windowModulus_cast (hN : 1 ≤ N) :
    (N % 4 = 0 → (rankFactor N : ℝ) = 5 * N - 2 ∧ (windowModulus N : ℝ) = N) ∧
    (N % 4 = 1 → (rankFactor N : ℝ) = 5 * N - 1 ∧ 2 * (windowModulus N : ℝ) = N + 3) ∧
    (N % 4 = 2 → (rankFactor N : ℝ) = 4 * N ∧ 2 * (windowModulus N : ℝ) = N + 2) ∧
    (N % 4 = 3 → (rankFactor N : ℝ) = 4 * N ∧ (windowModulus N : ℝ) = N + 1) := by
  have h : (N % 4 = 0 → rankFactor N + 2 = 5 * N ∧ windowModulus N = N) ∧
      (N % 4 = 1 → rankFactor N + 1 = 5 * N ∧ 2 * windowModulus N = N + 3) ∧
      (N % 4 = 2 → rankFactor N = 4 * N ∧ 2 * windowModulus N = N + 2) ∧
      (N % 4 = 3 → rankFactor N = 4 * N ∧ windowModulus N = N + 1) := by
    unfold rankFactor windowModulus
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> split_ifs <;> omega
  refine ⟨fun h4 => ?_, fun h4 => ?_, fun h4 => ?_, fun h4 => ?_⟩
  · obtain ⟨h1, h2⟩ := h.1 h4
    exact ⟨eq_sub_of_add_eq (by exact_mod_cast h1), by exact_mod_cast h2⟩
  · obtain ⟨h1, h2⟩ := h.2.1 h4
    exact ⟨eq_sub_of_add_eq (by exact_mod_cast h1), by exact_mod_cast h2⟩
  · exact_mod_cast h.2.2.1 h4
  · exact_mod_cast h.2.2.2 h4

/-- The count bound for even `N`: the excess of the rank is at least
`2 * (m + 1 - windowModulus N)`, where `m` is the number of sets of positive weight with at least
`N / 2` cells; no set may carry more weight than the empty set. -/
theorem count_bound_even (hN : 1 ≤ N) (h2 : N % 2 = 0) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hle : ∀ S, c S ≤ c ∅) :
    2 * ((#(largeSets c) : ℝ) + 1 - windowModulus N) ≤ rankExcess c := by
  have h := le_rankExcess hN hc hle (y₁ := 3) (y₂ := 0) (y₃ := 2) (a := 0) (b := 0)
    (zero_mul _).ge
    (fun k j _ hk => large_of le_rfl (by norm_num) (by norm_num) (by norm_num) fun hj => by
      interval_cases j <;> first | omega | norm_num)
    (fun k j _ hk hj0 => small_of le_rfl (by norm_num) (by norm_num) fun hj => by
      interval_cases j <;> first | omega | norm_num)
  refine le_trans ?_ h
  have hN4 : N % 4 = 0 ∨ N % 4 = 2 := by omega
  rcases hN4 with h4 | h4
  · obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).1 h4
    rw [h5, h6]
    linarith
  · obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).2.2.1 h4
    rw [h5]
    linarith

/-- The count bound for odd `N`: the excess of the rank is at least
`4 * (m + 1 - windowModulus N)`, where `m` is the number of sets of positive weight with at least
`N / 2` cells; no set may carry more weight than the empty set, and the flip value at the set of all
cells must be nonnegative. -/
theorem count_bound_odd (h2 : N % 2 = 1) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hle : ∀ S, c S ≤ c ∅)
    (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) :
    4 * ((#(largeSets c) : ℝ) + 1 - windowModulus N) ≤ rankExcess c := by
  have hN : 1 ≤ N := by omega
  have hN4 : N % 4 = 1 ∨ N % 4 = 3 := by omega
  rcases hN4 with h4 | h4
  · have h := le_rankExcess hN hc hle (y₁ := 3) (y₂ := 3) (y₃ := 4) (a := 0) (b := 0)
      (mul_nonneg (by norm_num) hpar)
      (fun k j _ hk => by
        rcases sign_eq k with ⟨hk2, hs⟩ | ⟨hk2, hs⟩ <;> rcases lt_or_ge j 5 with hj | hj
        · rw [hs]; interval_cases j <;> first | omega | norm_num
        · have := twelve_mul_add_four_le hj
          have h5 : (5 : ℝ) ≤ j := by exact_mod_cast hj
          rw [hs]; constructor <;> linarith
        · rw [hs]; interval_cases j <;> first | omega | norm_num
        · have := twelve_mul_add_four_le hj
          have h5 : (5 : ℝ) ≤ j := by exact_mod_cast hj
          rw [hs]; constructor <;> linarith)
      (fun k j _ hk hj0 => small_of (by norm_num) (by norm_num) (by norm_num) fun hj => by
        rcases sign_eq k with ⟨hk2, hs⟩ | ⟨hk2, hs⟩ <;> rw [hs] <;>
          interval_cases j <;> first | omega | norm_num)
    obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).2.1 h4
    rw [h5] at h
    linarith
  · have h := le_rankExcess hN hc hle (y₁ := 0) (y₂ := 0) (y₃ := 4) (a := 0) (b := 0)
      (zero_mul _).ge
      (fun k j _ hk => large_of le_rfl (by norm_num) (by norm_num) (by norm_num) fun hj => by
        interval_cases j <;> first | omega | norm_num)
      (fun k j _ hk hj0 => small_of le_rfl (by norm_num) (by norm_num) fun hj => by
        interval_cases j <;> first | omega | norm_num)
    obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).2.2.2 h4
    rw [h5] at h
    linarith

/-- The weight bound for `N ≡ 0 (mod 4)`: the excess of the rank is at least
`5 / 2 * (windowModulus N - 1 - X) + 20 * W`, where `X` and `W` are the weights of the large and of
the small sets relative to the empty set; no set may carry more weight than the empty set, and the
flip value at the set of all cells must be nonnegative. -/
theorem weight_bound_zero (h4 : N % 4 = 0) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hle : ∀ S, c S ≤ c ∅)
    (hpar : 0 ≤ mixture c 1 (signFlip Finset.univ)) :
    5 / 2 * (windowModulus N - 1 - largeMass c) + 20 * smallMass c ≤ rankExcess c := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : smallMass c = 0 := by simp [smallMass, smallSets]
    have h2 : 0 ≤ largeMass c := Finset.sum_nonneg fun S _ => div_nonneg (hc.nonneg S) (hc.nonneg ∅)
    have h3 : -1 ≤ rankExcess c := by
      have h : (0 : ℝ) ≤ ∑ S with 0 < c S, 4 ^ #S := Finset.sum_nonneg fun S _ => by positivity
      simpa [rankExcess, rankFactor] using h
    have h5 : (windowModulus 0 : ℝ) = 0 := by simp [windowModulus]
    rw [h1, h5]
    linarith
  have h := le_rankExcess hN hc hle (y₁ := 15 / 2) (y₂ := 9 / 2) (y₃ := 0) (a := 5 / 2) (b := 20)
    (mul_nonneg (by norm_num) hpar)
    (fun k j _ hk => large_of (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun hj => by
      rcases sign_eq k with ⟨hk2, hs⟩ | ⟨hk2, hs⟩ <;> rw [hs] <;>
        interval_cases j <;> first | omega | norm_num)
    (fun k j _ hk hj0 => by
      rcases lt_or_ge j 4 with hj | hj
      · rcases sign_eq k with ⟨hk2, hs⟩ | ⟨hk2, hs⟩ <;> rw [hs] <;>
          interval_cases j <;> first | omega | norm_num
      · have h5 : (4 : ℝ) ≤ j := by exact_mod_cast hj
        refine le_trans ?_ (by positivity : (0 : ℝ) ≤ 2 / 2 ^ j)
        rcases sign_eq k with ⟨-, hs⟩ | ⟨-, hs⟩ <;> rw [hs] <;> linarith)
  obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).1 h4
  rw [h5] at h
  rw [h6]
  linarith

/-- The weight bound for odd `N`: the excess of the rank is at least
`2 * (windowModulus N - 1 - X) + 7 * W`, where `X` and `W` are the weights of the large and of the
small sets relative to the empty set; no set may carry more weight than the empty set. -/
theorem weight_bound_odd (h2 : N % 2 = 1) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hle : ∀ S, c S ≤ c ∅) :
    2 * (windowModulus N - 1 - largeMass c) + 7 * smallMass c ≤ rankExcess c := by
  have hN : 1 ≤ N := by omega
  have h := le_rankExcess hN hc hle (y₁ := 6) (y₂ := 0) (y₃ := 0) (a := 2) (b := 7)
    (zero_mul _).ge
    (fun k j _ hk => large_of le_rfl (by norm_num) (by norm_num) (by norm_num) fun hj => by
      interval_cases j <;> first | omega | norm_num)
    (fun k j _ hk hj0 => small_of le_rfl (by norm_num) (by norm_num) fun hj => by
      interval_cases j <;> first | omega | norm_num)
  have hN4 : N % 4 = 1 ∨ N % 4 = 3 := by omega
  rcases hN4 with h4 | h4
  · obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).2.1 h4
    rw [h5] at h
    linarith
  · obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).2.2.2 h4
    rw [h5] at h
    linarith

/-- The weight bound for `N ≡ 2 (mod 4)`: the excess of the rank is at least
`16 * (windowModulus N - 1 - X) + 49 / 2 * W`, where `X` and `W` are the weights of the large and of
the small sets relative to the empty set; no set may carry more weight than the empty set. -/
theorem weight_bound_two (h4 : N % 4 = 2) {c : Finset (Fin N) → ℝ}
    (hc : IsFairLaw c) (hle : ∀ S, c S ≤ c ∅) :
    16 * (windowModulus N - 1 - largeMass c) + 49 / 2 * smallMass c ≤ rankExcess c := by
  have hN : 1 ≤ N := by omega
  have h := le_rankExcess hN hc hle (y₁ := 12) (y₂ := 0) (y₃ := 0) (a := 16) (b := 49 / 2)
    (zero_mul _).ge
    (fun k j _ hk => large_of le_rfl (by norm_num) (by norm_num) (by norm_num) fun hj => by
      interval_cases j <;> first | omega | norm_num)
    (fun k j _ hk hj0 => small_of le_rfl (by norm_num) (by norm_num) fun hj => by
      interval_cases j <;> first | omega | norm_num)
  obtain ⟨h5, h6⟩ := (rankFactor_windowModulus_cast hN).2.2.1 h4
  rw [h5] at h
  linarith

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingCostBounds
