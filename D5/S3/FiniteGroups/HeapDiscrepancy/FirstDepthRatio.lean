/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/FirstDepthRatio
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/FirstDepthRatio
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The rational one-partner ratio of a first carry depth uniquely identifies its integer base and exponent. -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

namespace D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio

private def numerator (p : ℤ) (k : ℕ) : ℤ := p * (2 * p ^ k - 1)
private def denominator (p : ℤ) (k : ℕ) : ℤ := (p + 1) * p ^ k - 1

/-- The rational reading obtained by increasing one local carry depth from zero to one. -/
def reading (p : ℤ) (k : ℕ) : ℚ := (numerator p k : ℚ) / (denominator p k : ℚ)

private theorem reduced (p : ℤ) (k : ℕ) : IsCoprime (numerator p (k+1)) (denominator p (k+1)) := by
  unfold numerator denominator
  apply IsCoprime.mul_left
  · refine ⟨(p + 1) * p ^ k, -1, ?_⟩
    rw [pow_succ]
    ring
  · obtain ⟨g, hg⟩ := sub_one_dvd_pow_sub_one p (k + 1)
    refine ⟨1 + 2*g*(p + 1), -4*g, ?_⟩
    calc
      _ = 2 * p ^ (k+1) - 1 - 2 * ((p - 1) * g) := by ring
      _ = 1 := by rw [← hg]; ring

private theorem recover_small {a b c d : ℤ} (hab : a < b) (hcd : c < d)
    (hs : a + b = c + d) (hp : a * b = c * d) : a = c := by
  have h : (a - c) * (a - d) = 0 := by linear_combination a * hs - hp
  rcases mul_eq_zero.mp h with h | h <;> omega

/-- At every base at least two and positive exponent, the first-depth reading determines both. -/
theorem reading_injective {p q : ℤ} {k l : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hk : 0 < k) (hl : 0 < l) (hr : reading p k = reading q l) : p = q ∧ k = l := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  have hwp : p ≤ p ^ (k+1) := le_self_pow₀ (by omega) (by omega)
  have hwq : q ≤ q ^ (l+1) := le_self_pow₀ (by omega) (by omega)
  have hvp : 0 < denominator p (k+1) := by unfold denominator; nlinarith
  have hvq : 0 < denominator q (l+1) := by unfold denominator; nlinarith
  unfold reading at hr
  have hx : numerator p (k+1) * denominator q (l+1) = numerator q (l+1) * denominator p (k+1) := by
    have hc := (div_eq_div_iff (by exact_mod_cast hvp.ne') (by exact_mod_cast hvq.ne')).mp hr
    exact_mod_cast hc
  have hd : denominator p (k+1) = denominator q (l+1) := by
    apply Int.dvd_antisymm hvp.le hvq.le
    · apply (reduced p k).symm.dvd_of_dvd_mul_left
      rw [hx]
      exact dvd_mul_left _ _
    · apply (reduced q l).symm.dvd_of_dvd_mul_left
      rw [← hx]
      exact dvd_mul_left _ _
  have hu : numerator p (k+1) = numerator q (l+1) := by
    rw [hd] at hx
    exact mul_right_cancel₀ hvq.ne' hx
  unfold denominator at hd
  unfold numerator at hu
  have hs : (p+1) + 2*p^(k+1) = (q+1) + 2*q^(l+1) := by linear_combination 2 * hd - hu
  have hm : (p+1) * (2*p^(k+1)) = (q+1) * (2*q^(l+1)) := by linear_combination 2 * hd
  have hb := recover_small (by omega : p+1 < 2*p^(k+1)) (by omega : q+1 < 2*q^(l+1)) hs hm
  have he : p = q := by omega
  subst q
  have hw : p ^ (k+1) = p ^ (l+1) := by omega
  exact ⟨rfl, pow_right_injective₀ (by omega : 0 < p) (by omega : p ≠ 1) hw⟩

end D5.S3.FiniteGroups.HeapDiscrepancy.FirstDepthRatio
