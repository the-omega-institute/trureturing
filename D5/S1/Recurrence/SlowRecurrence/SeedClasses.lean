/- GID: D5/S1/Recurrence/SlowRecurrence/SeedClasses
   generality: G
   mirror-B: D5/B/S1/Recurrence/SlowRecurrence/SeedClasses
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [lit/aliabadi2026slowrecurrences]
   utility: none
   digest: Bounded seeds are classified by the index modulo four. -/

import D5.S1.Recurrence.SlowRecurrence.SeedArithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval

namespace AliabadiQ62

def M (m : ℤ) : ℤ := m * D m

/-- The four coefficients in the exact residue formula. -/
private def K (m : ℤ) : ℕ → ℤ
  | 0 => (m + 1) * (1 - m ^ 2)
  | 1 => 1 - m ^ 2
  | 2 => D m
  | _ => (m + 1) ^ 2

def residue (m : ℤ) (r : ℕ) (c : ℤ) : ℤ := K m r * c % M m

private def rawResidue (m : ℤ) (t : ℕ) (c : ℤ) : ℤ := sign t * (m + 1) * c * (m ^ t + sign t)

private theorem sign_add_four_mul (q s : ℕ) : sign (4 * q + s) = sign s := by
  unfold sign
  rw [pow_add, pow_mul]
  norm_num

private theorem residue_table (m c : ℤ) {s : ℕ} (hs : s < 4) :
    (m + 1) * c * (1 + (sign (s + 1) * m) * m ^ s) ≡
      K m ((s + 1) % 4) * c [ZMOD M m] := by
  rw [Int.modEq_iff_dvd]
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hs' with rfl | rfl | rfl | rfl
  · refine ⟨0, ?_⟩
    norm_num [K, M, D, sign]
    ring
  · refine ⟨-c, ?_⟩
    norm_num [K, M, D, sign]
    ring
  · refine ⟨(m + 1) * c, ?_⟩
    norm_num [K, M, D, sign]
    ring
  · refine ⟨-(m + 1) * m * c, ?_⟩
    norm_num [K, M, D, sign]
    ring

/-- Reduction of the signed quotient numerator modulo the full modulus `m * D m`. -/
private theorem raw_residue_mod (m c : ℤ) {t : ℕ} (ht : 1 ≤ t) :
    rawResidue m t c % M m = residue m (t % 4) c := by
  let q := (t - 1) / 4
  let s := (t - 1) % 4
  have hs : s < 4 := by dsimp [s]; omega
  have htEq : t = 4 * q + s + 1 := by dsimp [q, s]; omega
  have he : sign t = sign (s + 1) := by rw [htEq, Nat.add_assoc, sign_add_four_mul]
  have hr : t % 4 = (s + 1) % 4 := by omega
  have hfour : m ^ 4 ≡ 1 [ZMOD D m] := by
    refine Int.modEq_iff_dvd.mpr ⟨1 - m ^ 2, ?_⟩
    unfold D
    ring
  have hpow : m ^ (4 * q + s) ≡ m ^ s [ZMOD D m] := by
    rw [pow_add, pow_mul]
    simpa only [one_pow, one_mul] using (hfour.pow q).mul_right (m ^ s)
  have h := (((hpow.mul_left' (c := m)).mul_left (sign t)).add_left 1).mul_left
    ((m + 1) * c)
  have hraw : rawResidue m t c = (m + 1) * c *
      (1 + sign t * (m * m ^ (4 * q + s))) := by
    unfold rawResidue
    have hzt : m ^ t = m ^ (4 * q + s) * m := by rw [htEq, pow_succ]
    rw [hzt]
    linear_combination (m + 1) * c * sign_sq t
  rw [← hraw, he, ← mul_assoc] at h
  exact (h.trans (residue_table m c hs)).eq.trans (by rw [hr]; rfl)

private theorem D_dvd_cancel_m {m x : ℤ} (h : D m ∣ m * x) : D m ∣ x := by
  obtain ⟨k, hk⟩ := h
  refine ⟨x - m * k, ?_⟩
  unfold D at *
  linear_combination -m * hk

private theorem D_not_dvd_four_multiple (m : ℤ) : ¬ (4 : ℤ) ∣ D m := by
  rw [Int.dvd_iff_emod_eq_zero]
  have h := Int.mul_emod m m 4
  have hm₀ := Int.emod_nonneg m (show (4 : ℤ) ≠ 0 by decide)
  have hm₄ := Int.emod_lt_of_pos m (show (0 : ℤ) < 4 by decide)
  have hcases : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hcases with hr | hr | hr | hr <;>
    rw [hr] at h <;> norm_num at h <;>
    unfold D <;> rw [pow_two] <;> omega

private theorem residue_zero_class {m c : ℤ} (hm : 3 ≤ m) (hc : 2 ≤ c) (hcD : c ≤ D m)
    {r : ℕ} (hr : r < 4) (hj : residue m r c = 0) : r = 2 := by
  have hdiv : M m ∣ K m r * c := Int.dvd_iff_emod_eq_zero.mpr hj
  have hmC : m ∣ K m r * c := (dvd_mul_right m (D m)).trans hdiv
  have hDC : D m ∣ K m r * c := (dvd_mul_left (D m) m).trans hdiv
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hdiff : m ∣ K m r * c - c := by
    rcases hr' with rfl | rfl | rfl | rfl
    · exact ⟨(1 - m * (m + 1)) * c, by simp only [K]; ring⟩
    · exact ⟨-m * c, by simp only [K]; ring⟩
    · exact ⟨m * c, by simp only [K, D]; ring⟩
    · exact ⟨(m + 2) * c, by simp only [K]; ring⟩
  have hm' : m ∣ c := by simpa only [sub_sub_cancel] using Int.dvd_sub hmC hdiff
  have h4 : r ≠ 2 → D m ∣ 4 * c := by
    intro hr₂
    rcases hr' with rfl | rfl | rfl | rfl
    · obtain ⟨k, hk⟩ := hDC
      refine ⟨(4 - D m) * c - (m - 1) * k, ?_⟩
      unfold D at *
      simp only [K] at hk
      linear_combination -(m - 1) * hk
    · obtain ⟨k, hk⟩ := hDC
      refine ⟨2 * (k + c), ?_⟩
      unfold D at *
      simp only [K] at hk
      linear_combination 2 * hk
    · contradiction
    · obtain ⟨k, hk⟩ := hDC
      apply D_dvd_cancel_m
      refine ⟨2 * (k - c), ?_⟩
      unfold D at *
      simp only [K] at hk
      linear_combination 2 * hk
  by_contra hne
  obtain ⟨l, hl⟩ := hm'
  have hlPos : 0 < l := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ m by omega) h
    omega
  have h4l : D m ∣ 4 * l := by
    apply D_dvd_cancel_m
    simpa only [hl, mul_left_comm m] using h4 hne
  have hsmall : 4 * l < 2 * D m := by
    have := mul_le_mul_of_nonneg_right hm hlPos.le
    linarith
  obtain ⟨k, hk⟩ := h4l
  have hD := D_pos m
  have hkPos : 1 ≤ k := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hD.le (show k ≤ 0 by omega)
    omega
  have hkOne : k = 1 := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hD.le
    linarith
  apply D_not_dvd_four_multiple m
  exact ⟨l, by rw [hkOne, mul_one] at hk; exact hk.symm⟩

private theorem sign_of_mod_four_two {t : ℕ} (ht : t % 4 = 2) : sign t = 1 := by
  have h : t = 4 * (t / 4) + 2 := by omega
  rw [h, sign_add_four_mul]
  norm_num [sign]

private theorem stable_power_bound {m : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 8 ≤ t) :
    M m * (m + 1) * (D m + 5) < m ^ t := by
  have hm₀ : 0 ≤ m := by omega
  have hD : 0 ≤ D m := (D_pos m).le
  have hm₂ : 9 ≤ m ^ 2 := by nlinarith
  have hw : m + 1 ≤ 2 * m := by omega
  have hd : D m ≤ 2 * m ^ 2 := by unfold D; omega
  have hd₅ : D m + 5 ≤ 2 * m ^ 2 := by unfold D; omega
  have h₁ := mul_le_mul_of_nonneg_left hd hm₀
  have h₂ := mul_le_mul h₁ hw (show 0 ≤ m + 1 by omega) (by positivity)
  have h₃ := mul_le_mul h₂ hd₅ (show 0 ≤ D m + 5 by omega) (by positivity)
  have h₄ := mul_pos (show 0 < m ^ 2 - 8 by omega) (show 0 < m ^ 6 by positivity)
  have h₅ := pow_le_pow_right₀ (show 1 ≤ m by omega) ht
  unfold M
  nlinarith only [h₃, h₄, h₅]

/-- Application of the already-checked arithmetic criterion to the actual walk coefficients. -/
private theorem seed_stable_criterion {m a b : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 8 ≤ t)
    (h : BoundedSeed m a b) :
    (¬ Attains (m - 1) m (t + 2) (qValue m t a b)) ↔
      (a + b) * (m + 1) ^ 2 ≤ m * residue m (t % 4) (a + b) := by
  rw [p_attains_iff hm, p_gap m t hm]
  have hD := D_pos m
  have hM : 0 < M m := mul_pos (by omega) hD
  let c := a + b
  let j := residue m (t % 4) c
  let k := rawResidue m t c / M m
  have hc : 2 ≤ c := by
    obtain ⟨ha, hb, _⟩ := h
    dsimp [c]
    omega
  have hj₀ : 0 ≤ j := Int.emod_nonneg _ hM.ne'
  have hjM : j < M m := Int.emod_lt_of_pos _ hM
  have hjzero : j = 0 → sign t = 1 :=
    fun hj => sign_of_mod_four_two (residue_zero_class hm hc h.2.2 (by omega) hj)
  have hcoef : (m + 1) * (m * G m t) = m * (m ^ t - sign t) := by
    linear_combination m * G_closed m t
  have hk : M m * k + j = rawResidue m t c := by
    rw [show j = rawResidue m t c % M m from (raw_residue_mod m c (by omega)).symm]
    exact Int.mul_ediv_add_emod _ _
  exact stable_criterion (k := k) hm rfl (by omega) rfl rfl (sign_sq t)
    (by omega) h.2.2 h.2.1 (by obtain ⟨ha, _, hab⟩ := h; omega)
    hj₀ hjM hjzero (stable_power_bound hm ht) hcoef (q_closed m (by omega) a b) hk

open scoped BigOperators

/-- A critical winner whose maximum Q index is `t+1`. -/
def QWinnerAt (m : ℤ) (t : ℕ) (n : ℤ) : Prop :=
  MaxIndex (m ^ 2 - 1) (m ^ 2) n (t + 1) ∧ ¬ Attains (m - 1) m (t + 2) n

theorem qWinnerAt_iff_max_compare {m n : ℤ} (hm : 3 ≤ m) (t : ℕ) :
    QWinnerAt m t n ↔
      MaxIndex (m ^ 2 - 1) (m ^ 2) n (t + 1) ∧
        ∃ k, MaxIndex (m - 1) m n k ∧ k ≤ t + 1 := by
  constructor
  · rintro ⟨hQ, hP⟩
    obtain ⟨ht, w, hw, hval⟩ := hQ.1
    have hn : 1 ≤ n := hval ▸ hw.1 (t + 1) ht
    obtain ⟨k, hk⟩ := maxIndex_exists (show 1 ≤ m - 1 by omega) (show 1 ≤ m by omega) hn
    refine ⟨hQ, k, hk, ?_⟩
    by_contra! h
    exact hP (attains_of_le (by omega) (by omega) hk.1)
  · rintro ⟨hQ, k, hk, hle⟩
    exact ⟨hQ, fun h => (by omega : ¬t + 2 ≤ k) (hk.2 _ h)⟩

/-- The `c`th fiber enumerates the second seed `b = 1, …, c-1`. -/
private def winningSeeds (m : ℤ) (r : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Finset.Icc 2 (D m).toNat).filter
    (fun c : ℕ => (c : ℤ) * (m + 1) ^ 2 ≤ m * residue m r c)).sigma
      (fun c => Finset.range (c - 1))

def seedValue (m : ℤ) (t : ℕ) (i : Σ _ : ℕ, ℕ) : ℤ :=
  qValue m t ((i.1 : ℤ) - ((i.2 : ℤ) + 1)) ((i.2 : ℤ) + 1)

def winningValues (m : ℤ) (t : ℕ) : Finset ℤ :=
  (winningSeeds m (t % 4)).image (seedValue m t)

def W (m : ℤ) (r : ℕ) : ℕ :=
  ∑ c ∈ Finset.Icc 2 (D m).toNat,
    if (c : ℤ) * (m + 1) ^ 2 ≤ m * residue m r c then c - 1 else 0

theorem mem_winningSeeds {m : ℤ} {r : ℕ} {i : Σ _ : ℕ, ℕ} :
    i ∈ winningSeeds m r ↔
      (2 : ℕ) ≤ i.1 ∧ i.1 ≤ (D m).toNat ∧ i.2 < i.1 - 1 ∧
      (i.1 : ℤ) * (m + 1) ^ 2 ≤ m * residue m r i.1 := by
  simp only [winningSeeds, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  tauto

private theorem indexed_seed_bounded {m : ℤ} {r : ℕ} {i : Σ _ : ℕ, ℕ}
    (h : i ∈ winningSeeds m r) :
    BoundedSeed m ((i.1 : ℤ) - ((i.2 : ℤ) + 1)) ((i.2 : ℤ) + 1) := by
  obtain ⟨lo, hi, hb, _⟩ := mem_winningSeeds.mp h
  have hD := Int.toNat_of_nonneg (D_pos m).le
  unfold BoundedSeed
  omega

theorem mem_winningValues {m n : ℤ} (hm : 3 ≤ m) {t : ℕ} (ht : 8 ≤ t) :
    n ∈ winningValues m t ↔ QWinnerAt m t n := by
  rw [winningValues, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hs := indexed_seed_bounded hi
    have hc : (i.1 : ℤ) - ((i.2 : ℤ) + 1) + ((i.2 : ℤ) + 1) = (i.1 : ℤ) := by omega
    refine ⟨q_bounded_max hm (by omega) hs, (seed_stable_criterion hm ht hs).mpr ?_⟩
    rw [hc]
    exact (mem_winningSeeds.mp hi).2.2.2
  · rintro ⟨hQ, hP⟩
    obtain ⟨a, b, ha, hb, hn⟩ := (q_attains_iff hm (by omega)).mp hQ.1
    rw [hn] at hP
    have hbound := bounded_seed_coverage hm (by omega) ha hb hP
    have hstable := (seed_stable_criterion hm ht (show BoundedSeed m a b from ⟨ha, hb, hbound⟩)).mp hP
    let i : Σ _ : ℕ, ℕ := ⟨(a + b).toNat, (b - 1).toNat⟩
    have hc : (i.1 : ℤ) = a + b := Int.toNat_of_nonneg (by omega)
    have hb' : (i.2 : ℤ) + 1 = b := by
      change ((b - 1).toNat : ℤ) + 1 = b
      rw [Int.toNat_of_nonneg (show 0 ≤ b - 1 by omega)]
      omega
    refine ⟨i, mem_winningSeeds.mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · omega
    · have := Int.toNat_of_nonneg (D_pos m).le
      omega
    · omega
    · rw [hc]
      exact hstable
    · rw [seedValue, hc, hb', show a + b - b = a by omega, hn]

end AliabadiQ62
