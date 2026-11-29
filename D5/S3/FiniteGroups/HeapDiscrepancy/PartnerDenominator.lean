/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator
   generality: G
   utility: none
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/PartnerDenominator
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: The reduced denominator of the adjacent one-partner excess exceeds the base power. -/

import Mathlib.Tactic

namespace D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator

/-- Excess over one of the ratio of adjacent one-partner return counts. -/
def excess (p n t : ℕ) : ℚ :=
  let b := p + (p - 1) * t
  ((p - 1) * (p ^ n - 1) : ℕ) / ((b + (b + 1) * (p ^ n - 1) : ℕ) : ℚ)

private theorem cancellation {p n t : ℕ} (hp : 2 ≤ p) :
    let b := p + (p - 1) * t
    let a := p ^ n - 1
    ((p - 1) * a).gcd (b + (b + 1) * a) = a.gcd b := by
  dsimp only
  let b := p + (p - 1) * t
  let a := p ^ n - 1
  change ((p - 1) * a).gcd (b + (b + 1) * a) = a.gcd b
  obtain ⟨k, hk⟩ := Nat.sub_one_dvd_pow_sub_one p n
  have ha : a = (p - 1) * k := hk
  have hb : b = 1 + (p - 1) * (t + 1) := by
    dsimp [b]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hd : b + (b + 1) * a = 1 + (p - 1) * (t + 1 + (b + 1) * k) := by
    rw [ha, Nat.mul_add]
    rw [← Nat.add_assoc, ← hb]
    ring
  have hcop : (p - 1).Coprime (b + (b + 1) * a) := by
    rw [hd]
    simp
  rw [hcop.gcd_mul_left_cancel]
  simp

/-- Arithmetic prediction for the reduced denominator using the horizontal depth and distance. -/
def predictedDen (p n t : ℕ) : ℕ :=
  let b := p + (p - 1) * t
  let a := p ^ n - 1
  (b + (b + 1) * a) / a.gcd b

/-- The precise common divisor canceled from the one-partner denominator. -/
theorem den_formula {p : ℕ} (hp : 2 ≤ p) (n t : ℕ) :
    (excess p n t).den = predictedDen p n t := by
  unfold predictedDen
  let b := p + (p - 1) * t
  let a := p ^ n - 1
  have hb : 0 < b := by dsimp [b]; omega
  have hd : b + (b + 1) * a ≠ 0 := by omega
  change (((((p - 1) * a : ℕ) : ℚ) / ((b + (b + 1) * a : ℕ) : ℚ))).den = _
  rw [Rat.natCast_div_eq_divInt, Rat.divInt_ofNat, Rat.den_mkRat]
  simp only [hd, ite_false, Int.natAbs_natCast]
  rw [Nat.gcd_comm (b + (b + 1) * a), cancellation hp (n := n) (t := t)]

/-- The measured rational denominator strictly exceeds the full power at positive distance. -/
theorem base_power_lt_den {p n : ℕ} (hp : 2 ≤ p) (hn : 0 < n) (t : ℕ) :
    p ^ n < (excess p n t).den := by
  let b := p + (p - 1) * t
  let a := p ^ n - 1
  let g := a.gcd b
  let d := b + (b + 1) * a
  have hb : 0 < b := by dsimp [b]; omega
  have hx : 1 < p ^ n := one_lt_pow₀ (by omega) (by omega)
  have ha : a + 1 = p ^ n := by dsimp [a]; omega
  have hg : g ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
  have hdvd : g ∣ d := dvd_add (Nat.gcd_dvd_right a b)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) _)
  have heq := Nat.div_mul_cancel hdvd
  rw [den_formula hp]
  change p ^ n < d / g
  by_contra! h
  have hle := Nat.mul_le_mul h hg
  change d / g * g ≤ p ^ n * b at hle
  rw [heq] at hle
  change b + (b + 1) * a ≤ p ^ n * b at hle
  rw [← ha] at hle
  nlinarith

end D5.S3.FiniteGroups.HeapDiscrepancy.PartnerDenominator
