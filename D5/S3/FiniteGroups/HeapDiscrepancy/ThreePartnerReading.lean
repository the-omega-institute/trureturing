/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/ThreePartnerReading
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/ThreePartnerReading
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Recover the natural base, old depth and remaining exponent from one three-partner ratio. -/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading

private def amplitude (p t : ℕ) : ℚ :=
  ((p : ℚ) ^ 2 + p + 1) * (p : ℚ) ^ (2 * t)

/-- Ratio of adjacent three-partner counts after scaling the low and high weights by the
same positive factor p²(p+1). The original exponent is t+n. -/
def reading (p t n : ℕ) : ℚ :=
  let a := amplitude p t
  let low := (p : ℚ) * (a - 1)
  let high := ((p : ℚ) + 1) * a * ((p : ℚ) ^ n - 1)
  (low + p * high) / (low + high)

private def balance (a v : ℚ) : ℚ := a * (v - 1) / (a - 1)

private def mixture (p z : ℚ) : ℚ :=
  (p + p * ((p + 1) * z)) / (p + (p + 1) * z)

private theorem amplitude_bound {p : ℕ} (hp : 2 ≤ p) (t : ℕ) : 2 ≤ amplitude p t := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hbase : (2 : ℚ) ≤ (p : ℚ) ^ 2 + p + 1 := by nlinarith [sq_nonneg (p : ℚ)]
  exact le_trans hbase (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith)))

private theorem power_bound {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) : (p : ℚ) ≤ (p : ℚ) ^ n := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  simpa using pow_le_pow_right₀ (a := (p : ℚ)) (by linarith) hn

private theorem balance_range {a v : ℚ} (ha : 2 ≤ a) (hv : 1 < v) :
    v - 1 < balance a v ∧ balance a v < 2 * v - 1 := by
  have h : 0 < a - 1 := by linarith
  unfold balance
  constructor
  · apply (lt_div_iff₀ h).2
    nlinarith
  · apply (div_lt_iff₀ h).2
    nlinarith [mul_nonneg (show 0 ≤ a - 2 by linarith) (show 0 ≤ v by linarith)]

private theorem normalized {p t n : ℕ} (hp : 2 ≤ p) :
    reading p t n = mixture p (balance (amplitude p t) ((p : ℚ) ^ n)) := by
  have ha : amplitude p t - 1 ≠ 0 := by linarith [amplitude_bound hp t]
  unfold reading mixture balance
  field_simp [ha]

private theorem mixture_range {p z : ℚ} (hp : 2 ≤ p) (hz : p - 1 < z) :
    p - 1 < mixture p z ∧ mixture p z < p := by
  have ht : (p - 1) * (p + 1) < z * (p + 1) :=
    mul_lt_mul_of_pos_right hz (by linarith)
  have hd : 0 < p + (p + 1) * z := by nlinarith
  unfold mixture
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith
  · apply (div_lt_iff₀ hd).2
    nlinarith

private theorem reading_range {p t n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) :
    (p : ℚ) - 1 < reading p t n ∧ reading p t n < p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hv := power_bound hp hn
  have hr := balance_range (amplitude_bound hp t) (show 1 < (p : ℚ) ^ n by linarith)
  rw [normalized hp]
  apply mixture_range hp'
  linarith [hr.1]

private theorem mixture_injective {p z w : ℚ} (hp : 2 ≤ p) (hz : 0 < z) (hw : 0 < w)
    (h : mixture p z = mixture p w) : z = w := by
  have hp0 : 0 < p := by linarith
  unfold mixture at h
  have he := (div_eq_div_iff (by positivity) (by positivity)).1 h
  have hc : p * (p - 1) * (p + 1) * (z - w) = 0 := by
    linarith only [he]
  rcases mul_eq_zero.mp hc with h0 | h0
  · have hpos : 0 < p * (p - 1) * (p + 1) := by
      have : 0 < p - 1 := by linarith
      positivity
    exact False.elim (hpos.ne' h0)
  · linarith

private theorem exponent_le {p t n u r : ℕ} (hp : 2 ≤ p) (hn : 0 < n) (hr : 0 < r)
    (h : balance (amplitude p t) ((p : ℚ) ^ n) = balance (amplitude p u) ((p : ℚ) ^ r)) :
    n ≤ r := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hv := power_bound hp hn
  have hw := power_bound hp hr
  have hlow := (balance_range (amplitude_bound hp t) (by linarith : 1 < (p : ℚ) ^ n)).1
  have hhigh := (balance_range (amplitude_bound hp u) (by linarith : 1 < (p : ℚ) ^ r)).2
  rw [h] at hlow
  by_contra! hlt
  have hnext := pow_le_pow_right₀ (a := (p : ℚ)) (by linarith : 1 ≤ (p : ℚ)) hlt
  rw [pow_succ] at hnext
  nlinarith [mul_nonneg (show 0 ≤ (p : ℚ) - 2 by linarith) (show 0 ≤ (p : ℚ) ^ r by positivity)]

private theorem recover_depth {p t u n : ℕ} (hp : 2 ≤ p) (hn : 0 < n)
    (h : balance (amplitude p t) ((p : ℚ) ^ n) = balance (amplitude p u) ((p : ℚ) ^ n)) :
    t = u := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hv := power_bound hp hn
  unfold balance at h
  have he := (div_eq_div_iff (by linarith [amplitude_bound hp t])
    (by linarith [amplitude_bound hp u])).1 h
  have hprod : ((p : ℚ) ^ n - 1) * (amplitude p t - amplitude p u) = 0 := by
    linarith only [he]
  have ha : amplitude p t = amplitude p u := by
    rcases mul_eq_zero.mp hprod with hzero | hzero <;> linarith
  unfold amplitude at ha
  have hpow := mul_left_cancel₀ (by positivity) ha
  have hexp := pow_right_injective₀ (by linarith : (0 : ℚ) < p) (by linarith : (p : ℚ) ≠ 1) hpow
  omega

/-- One three-partner reading identifies its base, old depth and positive remaining exponent. -/
theorem reading_injective (p t n q u r : ℕ) (hp : 2 ≤ p) (hn : 0 < n) (hq : 2 ≤ q) (hr : 0 < r)
    (h : reading p t n = reading q u r) : p = q ∧ t = u ∧ n = r := by
  have hl := reading_range (t := t) hp hn
  have hh := reading_range (t := u) hq hr
  have hpq : (p : ℚ) < q + 1 := by linarith [hl.1, hh.2]
  have hqp : (q : ℚ) < p + 1 := by linarith [hh.1, hl.2]
  have h₁ : p < q + 1 := by exact_mod_cast hpq
  have h₂ : q < p + 1 := by exact_mod_cast hqp
  obtain rfl : p = q := by omega
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hbal {a b : ℕ} (hb : 0 < b) : 0 < balance (amplitude p a) ((p : ℚ) ^ b) := by
    have hv := power_bound hp hb
    linarith [(balance_range (amplitude_bound hp a) (show 1 < (p : ℚ) ^ b by linarith)).1]
  rw [normalized hp, normalized hp] at h
  have hz := mixture_injective hp' (hbal hn) (hbal hr) h
  have he := Nat.le_antisymm (exponent_le hp hn hr hz) (exponent_le hp hr hn hz.symm)
  subst r
  exact ⟨rfl, recover_depth hp hn hz, rfl⟩

end D5.S3.FiniteGroups.HeapDiscrepancy.ThreePartnerReading
