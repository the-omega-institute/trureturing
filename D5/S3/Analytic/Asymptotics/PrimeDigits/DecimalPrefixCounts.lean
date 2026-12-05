/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/DecimalPrefixCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Half-open prefix cells and inclusive counts of primes with a decimal block. -/

import D5.S3.Analytic.Asymptotics.PrimeDigits.DigitCounts
import Mathlib.Data.Nat.Digits.Lemmas

/-! # Half-open prefix cells and inclusive counts of primes with a decimal block -/

open Set
noncomputable section

namespace Hyman

/-- A block of length `extra + 1` with a nonzero first digit. -/
structure DecimalBlock where
  extra : ℕ
  value : ℕ
  lower : 10 ^ extra ≤ value
  upper : value < 10 ^ (extra + 1)

namespace DecimalBlock

def α (b : DecimalBlock) : ℝ := b.value / (10 : ℝ)^b.extra
def β (b : DecimalBlock) : ℝ := (b.value + 1 : ℝ) / (10 : ℝ)^b.extra
def δ (b : DecimalBlock) : ℝ := 1 / (10 : ℝ)^b.extra

theorem bounds (b : DecimalBlock) : 1 ≤ b.α ∧ b.α < b.β ∧ b.β ≤ 10 := by
  have h : 0 < (10 : ℝ)^b.extra := by positivity
  refine ⟨(le_div_iff₀ h).2 ?_, (div_lt_div_iff_of_pos_right h).2 (by linarith),
    (div_le_iff₀ h).2 ?_⟩
  · simpa using (show (10 : ℝ)^b.extra ≤ b.value by exact_mod_cast b.lower)
  · rw [← pow_succ']
    exact_mod_cast Nat.succ_le_of_lt b.upper

theorem width (b : DecimalBlock) : b.β - b.α = b.δ := by
  simp only [α, β, δ, ← sub_div]
  ring

def scaledCell (b : DecimalBlock) (j : ℤ) : Set ℝ :=
  Ico (b.α * (10 : ℝ)^j) (b.β * (10 : ℝ)^j)

private theorem scaledCell_eq (b : DecimalBlock) (j : ℤ) :
    b.scaledCell j = cell b.value (j - b.extra) := by
  simp only [scaledCell, cell, α, β, zpow_sub₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_natCast]
  congr 1 <;> ring

theorem mem_digitSet_iff (b : DecimalBlock) (x : ℝ) :
    x ∈ digitSet b.value ↔ ∃ j : ℤ, x ∈ b.scaledCell j := by
  simp only [digitSet, mem_iUnion, scaledCell_eq]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j + b.extra, by simpa using hj⟩, fun ⟨j, hj⟩ ↦ ⟨_, hj⟩⟩

theorem cell_subset (b : DecimalBlock) (j : ℤ) :
    b.scaledCell j ⊆ Ico ((10 : ℝ)^j) ((10 : ℝ)^(j + 1)) := by
  intro x hx
  have hz : 0 < (10 : ℝ)^j := by positivity
  rw [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_one]
  exact ⟨(by simpa using mul_le_mul_of_nonneg_right b.bounds.1 hz.le : _ ≤ _).trans hx.1,
    hx.2.trans_le (mul_comm (10 : ℝ) _ ▸ mul_le_mul_of_nonneg_right b.bounds.2.2 hz.le)⟩

theorem cell_disjoint (b : DecimalBlock) :
    Pairwise (fun i j ↦ Disjoint (b.scaledCell i) (b.scaledCell j)) := by
  have ordered {i j : ℤ} (hij : i < j) : Disjoint (b.scaledCell i) (b.scaledCell j) := by
    apply Set.disjoint_left.2
    intro x hi hj
    exact ((b.cell_subset i hi).2.not_ge)
      ((zpow_le_zpow_right₀ (by norm_num) (show i + 1 ≤ j by omega)).trans (b.cell_subset j hj).1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ordered h
  · exact (ordered h).symm

def clippedEnd (b : DecimalBlock) (s : ℝ) : ℝ := max b.α (min b.β s)

/-- The clipped top cell contains its left end when it has positive width. -/
theorem mem_clippedEnd (b : DecimalBlock) (s x : ℝ) :
    x ∈ Ico b.α (b.clippedEnd s) ↔ x ∈ Ico b.α b.β ∧ x < s := by
  change (_ ≤ x ∧ x < max _ _) ↔ (_ ≤ x ∧ x < _) ∧ x < _
  simp only [lt_max_iff, lt_min_iff]
  constructor
  · rintro ⟨hlo, h | ⟨hhi, hs⟩⟩
    · exact (h.not_ge hlo).elim
    · exact ⟨⟨hlo, hhi⟩, hs⟩
  · rintro ⟨⟨hlo, hhi⟩, hs⟩
    exact ⟨hlo, Or.inr ⟨hhi, hs⟩⟩

/-- Mathlib stores the digits least significant first. Dropping the low digits
leaves exactly the requested leading block when there are enough digits. -/
def HasPrefix (b : DecimalBlock) (p : ℕ) : Prop :=
  b.extra + 1 ≤ (Nat.digits 10 p).length ∧
  Nat.ofDigits 10 ((Nat.digits 10 p).drop ((Nat.digits 10 p).length - (b.extra + 1))) = b.value

theorem hasPrefix_iff (b : DecimalBlock) (p : ℕ) :
    b.HasPrefix p ↔ 10 ^ b.extra ≤ p ∧ (p : ℝ) ∈ digitSet b.value := by
  set j := Nat.log 10 p
  have hlen : b.extra + 1 ≤ (Nat.digits 10 p).length ↔ 10 ^ b.extra ≤ p :=
    Nat.lt_digits_length_iff (by norm_num) p
  rw [HasPrefix, hlen]
  apply and_congr_right
  intro hp
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 10 ^ b.extra) hp).ne'
  have hlow : 10 ^ j ≤ p := Nat.pow_log_le_self 10 hp0
  have hhigh : p < 10 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
  have hje : b.extra ≤ j := by
    have hl := hlen.2 hp
    rw [Nat.length_digits 10 p (by norm_num) hp0] at hl
    change b.extra + 1 ≤ j + 1 at hl
    omega
  have hd :
      (p : ℝ) ∈ digitSet b.value ↔ (p : ℝ) ∈ b.scaledCell (j : ℤ) := by
    rw [b.mem_digitSet_iff]
    refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
    rintro ⟨i, hi⟩
    have hh := b.cell_subset i hi
    have hlo : (10 : ℝ)^(j : ℤ) ≤ p := by rw [zpow_natCast]; exact_mod_cast hlow
    have hhi : (p : ℝ) < (10 : ℝ)^((j : ℤ) + 1) := by
      rw [← Int.natCast_succ, zpow_natCast]
      exact_mod_cast hhigh
    have he : i = j := by
      rcases lt_trichotomy i (j : ℤ) with h | h | h
      · exact (hh.2.not_ge ((zpow_le_zpow_right₀ (by norm_num) (show i + 1 ≤ j by omega)).trans hlo)).elim
      · exact h
      · exact (hhi.not_ge ((zpow_le_zpow_right₀ (by norm_num) (show (j : ℤ) + 1 ≤ i by omega)).trans hh.1)).elim
    exact he ▸ hi
  rw [hd, b.scaledCell_eq, ← Int.natCast_sub hje, Nat.length_digits 10 p (by norm_num) hp0,
    show Nat.log 10 p + 1 - (b.extra + 1) = j - b.extra by omega,
    ← Nat.self_div_pow_eq_ofDigits_drop _ _ (by norm_num)]
  have hz : 0 < (10 : ℕ)^(j - b.extra) := by positivity
  simp only [cell, mem_Ico, zpow_natCast]
  have hdiv : p / 10 ^ (j - b.extra) = b.value ↔
      b.value * 10 ^ (j - b.extra) ≤ p ∧ p < (b.value + 1) * 10 ^ (j - b.extra) := by
    constructor
    · intro he
      exact ⟨(Nat.le_div_iff_mul_le hz).1 he.ge,
        (Nat.div_lt_iff_lt_mul hz).1 (he.symm ▸ Nat.lt_succ_self b.value)⟩
    · rintro ⟨hl, hu⟩
      exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hz).2 hu))
        ((Nat.le_div_iff_mul_le hz).2 hl)
  rw [hdiv]
  norm_cast

private theorem prime_not_dvd_ten {p : ℕ} (hp : p.Prime) : ¬10 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).1 hd with h | h
  · omega
  · subst p
    exact (by decide : ¬ Nat.Prime 10) hp

private theorem short_factor (b : DecimalBlock) {p : ℕ}
    (hpShort : p < 10 ^ b.extra) (hcell : (p : ℝ) ∈ digitSet b.value) :
    ∃ r : ℕ, 0 < r ∧ b.value = p * 10 ^ r := by
  obtain ⟨j, hj⟩ := (b.mem_digitSet_iff _).1 hcell
  have hlow : (10 : ℝ)^j ≤ p := (b.cell_subset j hj).1
  have hj' : j < b.extra := by
    by_contra! h
    have hh := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10) h).trans hlow
    rw [zpow_natCast] at hh
    exact hpShort.not_ge (by exact_mod_cast hh)
  let r := (b.extra - j).toNat
  have hr : (r : ℤ) = (b.extra : ℤ) - j := Int.toNat_of_nonneg (by omega)
  refine ⟨r, by omega, ?_⟩
  have he : j - (b.extra : ℤ) = -(r : ℤ) := by omega
  rw [b.scaledCell_eq, he, cell, mem_Ico, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    ← div_eq_mul_inv] at hj
  have hq : 0 < (10 : ℝ)^r := by positivity
  have hl : b.value ≤ p * 10 ^ r := by exact_mod_cast (div_le_iff₀ hq).1 hj.1
  have hu : p * 10 ^ r < b.value + 1 := by exact_mod_cast (lt_div_iff₀ hq).1 hj.2
  omega

private theorem short_prime_unique (b : DecimalBlock) {p p' : ℕ}
    (hp : p.Prime) (hpShort : p < 10 ^ b.extra) (hcell : (p : ℝ) ∈ digitSet b.value)
    (hp' : p'.Prime) (hp'Short : p' < 10 ^ b.extra) (hcell' : (p' : ℝ) ∈ digitSet b.value) :
    p = p' := by
  obtain ⟨r, _, hr⟩ := b.short_factor hpShort hcell
  obtain ⟨s, _, hs⟩ := b.short_factor hp'Short hcell'
  have no_gap {u v t w : ℕ} (hu : u.Prime) (htw : t < w)
      (h : u * 10 ^ t = v * 10 ^ w) : False := by
    have hz : 0 < (10 : ℕ)^t := by positivity
    rw [← Nat.sub_add_cancel htw.le, pow_add, ← mul_assoc] at h
    have he := Nat.eq_of_mul_eq_mul_right hz h
    apply prime_not_dvd_ten hu
    rw [he]
    have hd : 10 ∣ 10 ^ (w - t) := by
      simpa only [pow_one] using Nat.pow_dvd_pow 10 (show 1 ≤ w - t by omega)
    exact hd.trans (dvd_mul_left _ _)
  have he : p * 10 ^ r = p' * 10 ^ s := hr.symm.trans hs
  have hrs : r = s := le_antisymm
    (le_of_not_gt fun h ↦ no_gap hp' h he.symm) (le_of_not_gt fun h ↦ no_gap hp h he)
  subst s
  exact Nat.eq_of_mul_eq_mul_right (by positivity) he

end DecimalBlock
end Hyman

open Set
noncomputable section
open scoped Classical

namespace Hyman.DecimalBlock

def primeCount (b : DecimalBlock) (N : ℝ) : ℝ :=
  (((Nat.primesLE ⌊N⌋₊).filter b.HasPrefix).card : ℝ)

def shortPrimeCount (b : DecimalBlock) (N : ℝ) : ℝ :=
  (((Nat.primesLE ⌊N⌋₊).filter
    (fun p : ℕ ↦ p < 10 ^ b.extra ∧ (p : ℝ) ∈ digitSet b.value)).card : ℝ)

def cutoffAtom (b : DecimalBlock) (N : ℝ) : ℝ :=
  if (⌊N⌋₊ : ℝ) = N ∧ (⌊N⌋₊).Prime ∧ N ∈ digitSet b.value then 1 else 0

def low (b : DecimalBlock) (j : ℕ) : ℝ := b.α * (10 : ℝ)^j
def high (b : DecimalBlock) (j : ℕ) (N : ℝ) : ℝ :=
  max (b.low j) (min (b.β * (10 : ℝ)^j) N)

theorem mem_clipped (b : DecimalBlock) (j : ℕ) (x N : ℝ) :
    x ∈ Ico (b.low j) (b.high j N) ↔ x ∈ b.scaledCell (j : ℤ) ∧ x < N := by
  simp only [low, high, scaledCell, zpow_natCast, mem_Ico, lt_max_iff, lt_min_iff]
  constructor
  · rintro ⟨hl, hu | ⟨hu, hx⟩⟩
    · exact (hu.not_ge hl).elim
    · exact ⟨⟨hl, hu⟩, hx⟩
  · rintro ⟨⟨hl, hu⟩, hx⟩
    exact ⟨hl, Or.inr ⟨hu, hx⟩⟩

theorem high_complete (b : DecimalBlock) {N : ℝ} (hN : 1 ≤ N) {j : ℕ} (hj : j < K N) :
    b.high j N = b.β * (10 : ℝ)^j := by
  have hhi : b.β * (10 : ℝ)^j ≤ N := calc
    _ ≤ (10 : ℝ)^(j+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right b.bounds.2.2 (by positivity)
    _ ≤ (10 : ℝ)^K N := pow_le_pow_right₀ (by norm_num) hj
    _ ≤ N := (pow_K_bounds hN).1
  rw [high, min_eq_left hhi, max_eq_right]
  exact mul_le_mul_of_nonneg_right b.bounds.2.1.le (by positivity)

theorem top_cell (b : DecimalBlock) (N : ℝ) :
    b.high (K N) N = b.clippedEnd (η N) * (10 : ℝ)^K N := by
  have hp : 0 < (10 : ℝ)^K N := by positivity
  have he : η N * (10 : ℝ)^K N = N := div_mul_cancel₀ _ hp.ne'
  simp only [clippedEnd, low, high, max_mul_of_nonneg, min_mul_of_nonneg, hp.le, he]

theorem clipped_decomposition (b : DecimalBlock) {N : ℝ} (hN : 1 ≤ N) :
    digitSet b.value ∩ Ico 1 N =
      ⋃ j ∈ Finset.range (K N + 1), Ico (b.low j) (b.high j N) := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, Finset.mem_range]
  constructor
  · rintro ⟨hx, hx'⟩
    obtain ⟨j, hj⟩ := (b.mem_digitSet_iff x).1 hx
    have he := b.cell_subset j hj
    have hj₀ : 0 ≤ j := by
      by_contra! hn
      have hx₀ : x < 1 := he.2.trans_le (by
        conv_rhs => rw [← zpow_zero (10 : ℝ)]
        exact zpow_le_zpow_right₀ (by norm_num) (show j + 1 ≤ 0 by omega))
      exact hx₀.not_ge hx'.1
    have hj₁ : j ≤ K N := by
      by_contra! hn
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (show (↑(K N + 1) : ℤ) ≤ j by omega)
      rw [zpow_natCast] at hz
      exact (hx'.2.trans (pow_K_bounds hN).2).not_ge (hz.trans he.1)
    refine ⟨j.toNat, by omega, (b.mem_clipped _ x N).2 ⟨?_, hx'.2⟩⟩
    rwa [Int.toNat_of_nonneg hj₀]
  · rintro ⟨j, _, hx⟩
    obtain ⟨hc, hlt⟩ := (b.mem_clipped _ x N).1 hx
    have hb := (b.cell_subset j hc).1
    rw [zpow_natCast] at hb
    exact ⟨(b.mem_digitSet_iff x).2 ⟨_, hc⟩, ⟨(one_le_pow₀ (by norm_num)).trans hb, hlt⟩⟩

private theorem primesBelow_diff (a c : ℝ) (hac : a ≤ c) :
    ((((Nat.primesBelow ⌈c⌉₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ Ico a c)).card : ℝ)) =
      primesLT c - primesLT a := by
  have he : (Nat.primesBelow ⌈c⌉₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ Ico a c) =
      Nat.primesBelow ⌈c⌉₊ \ Nat.primesBelow ⌈a⌉₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesBelow, mem_Ico,
      Nat.lt_ceil]
    constructor
    · rintro ⟨h, hlo, _⟩
      exact ⟨h, fun hp ↦ hp.1.not_ge hlo⟩
    · rintro ⟨h, hn⟩
      exact ⟨h, le_of_not_gt (fun hp ↦ hn ⟨hp, h.2⟩), h.1⟩
  have hsub : Nat.primesBelow ⌈a⌉₊ ⊆ Nat.primesBelow ⌈c⌉₊ := by
    intro p hp
    simp only [Nat.mem_primesBelow, Nat.lt_ceil] at hp ⊢
    exact ⟨hp.1.trans_le hac, hp.2⟩
  rw [he, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
  simp only [Nat.primesBelow_card_eq_primeCounting', primesLT]

private theorem strict_cell_count (b : DecimalBlock) {N : ℝ} (hN : 1 ≤ N) :
    ((((Nat.primesBelow ⌈N⌉₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value)).card : ℝ)) =
      ∑ j ∈ Finset.range (K N + 1), (primesLT (b.high j N) - primesLT (b.low j)) := by
  let region := fun j : ℕ ↦ (Nat.primesBelow ⌈N⌉₊).filter
    (fun p : ℕ ↦ (p : ℝ) ∈ Ico (b.low j) (b.high j N))
  have hdis : (Finset.range (K N + 1) : Set ℕ).PairwiseDisjoint region := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact Set.disjoint_left.mp (b.cell_disjoint (by exact_mod_cast hij : (i : ℤ) ≠ j))
      ((b.mem_clipped i p N).1 (Finset.mem_filter.mp hi).2).1
      ((b.mem_clipped j p N).1 (Finset.mem_filter.mp hj).2).1
  have he : (Nat.primesBelow ⌈N⌉₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value) =
      (Finset.range (K N + 1)).disjiUnion region hdis := by
    ext p
    rw [Finset.mem_disjiUnion]
    simp only [region, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil]
    constructor
    · rintro ⟨hp, h⟩
      have hh : (p : ℝ) ∈ digitSet b.value ∩ Ico 1 N :=
        ⟨h, ⟨by exact_mod_cast hp.2.one_lt.le, hp.1⟩⟩
      rw [b.clipped_decomposition hN] at hh
      simp only [mem_iUnion] at hh
      obtain ⟨j, hj, hc⟩ := hh
      exact ⟨j, hj, hp, hc⟩
    · rintro ⟨j, hj, hp, hc⟩
      exact ⟨hp, (b.mem_digitSet_iff _).2 ⟨_, ((b.mem_clipped j p N).1 hc).1⟩⟩
  rw [he, Finset.card_disjiUnion]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : b.low j ≤ N
  · have hhi : b.high j N ≤ N := max_le h (min_le_right _ _)
    have he' : region j = (Nat.primesBelow ⌈b.high j N⌉₊).filter
        (fun p : ℕ ↦ (p : ℝ) ∈ Ico (b.low j) (b.high j N)) := by
      ext p
      simp only [region, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil, mem_Ico]
      exact ⟨fun ⟨hp, hc⟩ ↦ ⟨⟨hc.2, hp.2⟩, hc⟩,
        fun ⟨hp, hc⟩ ↦ ⟨⟨hp.1.trans_le hhi, hp.2⟩, hc⟩⟩
    rw [he']
    exact primesBelow_diff _ _ (le_max_left _ _)
  · have hhi : b.high j N = b.low j := max_eq_left ((min_le_right _ _).trans (le_of_not_ge h))
    simp [region, hhi]

private theorem shortPrimeCount_mem (b : DecimalBlock) (N : ℝ) : b.shortPrimeCount N ∈ Icc 0 1 := by
  refine ⟨by unfold shortPrimeCount; positivity, ?_⟩
  unfold shortPrimeCount
  exact_mod_cast Finset.card_le_one.mpr (by
    intro p hp q hq
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp hq
    exact b.short_prime_unique hp.1.2 hp.2.1 hp.2.2 hq.1.2 hq.2.1 hq.2.2)

private theorem cutoffAtom_mem (b : DecimalBlock) (N : ℝ) : b.cutoffAtom N ∈ Icc 0 1 := by
  unfold cutoffAtom
  split <;> norm_num

private theorem inclusive_sub_short (b : DecimalBlock) (N : ℝ) :
    b.primeCount N =
      ((((Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value)).card : ℝ)) -
        b.shortPrimeCount N := by
  let primes := Nat.primesLE ⌊N⌋₊
  let model := primes.filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value)
  let short := primes.filter (fun p : ℕ ↦ p < 10 ^ b.extra ∧ (p : ℝ) ∈ digitSet b.value)
  have he : primes.filter b.HasPrefix = model \ short := by
    ext p
    simp only [model, short, Finset.mem_filter, b.hasPrefix_iff, Finset.mem_sdiff]
    constructor
    · exact fun ⟨hp, hlarge, h⟩ ↦ ⟨⟨hp, h⟩, fun sh ↦ sh.2.1.not_ge hlarge⟩
    · rintro ⟨⟨hp, h⟩, hn⟩
      exact ⟨hp, le_of_not_gt (fun hs ↦ hn ⟨hp, hs, h⟩), h⟩
  have hsub : short ⊆ model := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩
  change ((primes.filter b.HasPrefix).card : ℝ) = (model.card : ℝ) - short.card
  rw [he, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]

private theorem inclusive_model (b : DecimalBlock) {N : ℝ} (hN : 1 ≤ N) :
    ((((Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value)).card : ℝ)) =
      ((((Nat.primesBelow ⌈N⌉₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value)).card : ℝ)) +
      b.cutoffAtom N := by
  let inclusive := (Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value)
  let strict := (Nat.primesBelow ⌈N⌉₊).filter (fun p : ℕ ↦ (p : ℝ) ∈ digitSet b.value)
  let atom := ({⌊N⌋₊} : Finset ℕ).filter
    (fun p : ℕ ↦ (p : ℝ) = N ∧ p.Prime ∧ N ∈ digitSet b.value)
  have dis : Disjoint strict atom := by
    apply Finset.disjoint_left.2
    intro p h h'
    simp only [strict, atom, Finset.mem_filter, Nat.mem_primesBelow, Nat.lt_ceil,
      Finset.mem_singleton] at h h'
    exact h.1.1.ne h'.2.1
  have he : inclusive = strict ∪ atom := by
    ext p
    simp only [inclusive, strict, atom, Finset.mem_union, Finset.mem_filter,
      Nat.mem_primesLE, Nat.mem_primesBelow, Nat.lt_ceil, Finset.mem_singleton,
      Nat.le_floor_iff (zero_le_one.trans hN)]
    constructor
    · rintro ⟨⟨hle, hp⟩, hw⟩
      rcases hle.lt_or_eq with hlt | hEq
      · exact Or.inl ⟨⟨hlt, hp⟩, hw⟩
      · right
        refine ⟨?_, hEq, hp, hEq ▸ hw⟩
        rw [← hEq, Nat.floor_natCast]
    · rintro (⟨⟨hlt, hp⟩, hw⟩ | ⟨_, hEq, hp, hw⟩)
      · exact ⟨⟨hlt.le, hp⟩, hw⟩
      · exact ⟨⟨hEq.le, hp⟩, hEq.symm ▸ hw⟩
  have ha : (atom.card : ℝ) = b.cutoffAtom N := by
    simp only [atom, Finset.filter_singleton, cutoffAtom]
    split <;> simp
  change (inclusive.card : ℝ) = (strict.card : ℝ) + b.cutoffAtom N
  rw [he, Finset.card_union_of_disjoint dis, Nat.cast_add, ha]

/-- The atom is added and the inclusive short-prime count is subtracted. -/
private theorem primeCount_eq (b : DecimalBlock) {N : ℝ} (hN : 1 ≤ N) :
    b.primeCount N =
      (∑ j ∈ Finset.range (K N + 1), (primesLT (b.high j N) - primesLT (b.low j))) +
        b.cutoffAtom N - b.shortPrimeCount N := by
  rw [b.inclusive_sub_short, b.inclusive_model hN, b.strict_cell_count hN]

theorem endpoint_error (b : DecimalBlock) {N : ℝ} (hN : 1 ≤ N) :
    |b.primeCount N -
      (∑ j ∈ Finset.range (K N + 1), (primesLT (b.high j N) - primesLT (b.low j)))| ≤ 1 := by
  rw [b.primeCount_eq hN]
  have ha := b.cutoffAtom_mem N
  have hs := b.shortPrimeCount_mem N
  exact abs_le.2 ⟨by linarith [ha.1, hs.2], by linarith [ha.2, hs.1]⟩

theorem one_digit_count (b : DecimalBlock) (hb : b.extra = 0) (N : ℝ) :
    b.primeCount N = primeLeading b.value N := by
  unfold primeCount primeLeading
  rw [Nat.count_eq_card_filter_range]
  apply congrArg (fun s : Finset ℕ ↦ (s.card : ℝ))
  ext p
  simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range, b.hasPrefix_iff, hb, pow_zero]
  exact ⟨fun ⟨⟨hn, hp⟩, _, hw⟩ ↦ ⟨hn, hp, hw⟩,
    fun ⟨hn, hp, hw⟩ ↦ ⟨⟨hn, hp⟩, hp.one_lt.le, hw⟩⟩

theorem two_digit_denominator {N : ℝ} (hN : 7 ≤ N) :
    ((((Nat.primesLE ⌊N⌋₊).filter (fun p : ℕ ↦ 2 ≤ (Nat.digits 10 p).length)).card : ℝ)) =
      (Nat.primeCounting ⌊N⌋₊ : ℝ) - 4 := by
  let primes := Nat.primesLE ⌊N⌋₊
  let short : Finset ℕ := {2, 3, 5, 7}
  have hs : short ⊆ primes := by
    intro p hp
    simp only [short, Finset.mem_insert, Finset.mem_singleton] at hp
    have hn : 7 ≤ ⌊N⌋₊ := Nat.le_floor (by exact_mod_cast hN)
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  have he : primes.filter (fun p : ℕ ↦ 2 ≤ (Nat.digits 10 p).length) = primes \ short := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    have hd : 2 ≤ (Nat.digits 10 p).length ↔ 10 ≤ p := Nat.lt_digits_length_iff (k := 1) (by decide) p
    rw [hd]
    refine and_congr_right fun hp ↦ ⟨?_, ?_⟩
    · intro h hshort
      simp only [short, Finset.mem_insert, Finset.mem_singleton] at hshort
      omega
    · intro h
      by_contra! hsmall
      have hprime := (Nat.mem_primesLE.mp hp).2
      have smallPrimes : ∀ p : Fin 10, p.val.Prime → p.val ∈ ({2, 3, 5, 7} : Finset ℕ) := by
        decide
      exact h (smallPrimes ⟨p, hsmall⟩ hprime)
  rw [he, Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs)]
  rw [Nat.primesLE_card_eq_primeCounting]
  norm_num [short]

end Hyman.DecimalBlock
