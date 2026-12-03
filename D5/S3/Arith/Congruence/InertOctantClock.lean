/- GID: D5/S3/Arith/Congruence/InertOctantClock
   generality: G
   mirror-B: D5/B/S3/Arith/Congruence/InertOctantClock
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: An inert prime dividing the reduced clock denominator has twice its exponent in the least pivot denominator on the primitive rational sphere. -/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

namespace D5.S3.Arith.Congruence.InertOctantClock

private theorem eq_zero_of_sq_add_sq_eq_zero {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) {x y : ZMod p} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hne
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hne (eq_neg_of_add_eq_zero_left h) hp4
  have hx : x ^ 2 = 0 := by simpa [hy] using h
  exact ⟨mul_self_eq_zero.mp (by simpa only [pow_two] using hx), hy⟩

/-- An inert prime dividing the reduced clock denominator divides the sphere denominator,
avoids all three sphere numerators, and occurs in the clock denominator with twice its
exponent in the sphere denominator. -/
public theorem clock_denominator_exponent {a b i j k d p : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hab : Nat.Coprime a b) (hprimitive : Nat.Coprime d (Nat.gcd i (Nat.gcd j k)))
    (hp : p.Prime) (hp4 : p % 4 = 3) (hpb : p ∣ b)
    (hsphere : i ^ 2 + j ^ 2 + k ^ 2 = d ^ 2)
    (hclock : a ^ 2 * d ^ 2 + 2 * i * j * a * b = k ^ 2 * b ^ 2) :
    p ∣ d ∧ (¬ p ∣ i) ∧ (¬ p ∣ j) ∧ (¬ p ∣ k) ∧
      padicValNat p b = 2 * padicValNat p d := by
  let : Fact p.Prime := ⟨hp⟩
  have hpa : ¬ p ∣ a := hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_right hpb).symm
  have hsum : a ^ 2 * d ^ 2 + b * (2 * a * i * j) = b * (b * k ^ 2) := by
    convert hclock using 1 <;> ring
  have hfactor : a ^ 2 * d ^ 2 = b * (b * k ^ 2 - 2 * a * i * j) := by
    rw [Nat.mul_sub, ← hsum, Nat.add_sub_cancel]
  have hpd : p ∣ d := by
    have hprod : p ∣ a ^ 2 * d ^ 2 := hfactor.symm ▸ dvd_mul_of_dvd_left hpb _
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hprod).resolve_left
      (fun h => hpa (hp.dvd_of_dvd_pow h)))

  have hprim : ¬ (p ∣ i ∧ p ∣ j ∧ p ∣ k) := by
    rintro ⟨hi, hj, hk⟩
    exact hp.coprime_iff_not_dvd.mp (hprimitive.coprime_dvd_left hpd)
      (Nat.dvd_gcd hi (Nat.dvd_gcd hj hk))
  have hmod : (i : ZMod p) ^ 2 + (j : ZMod p) ^ 2 + (k : ZMod p) ^ 2 = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) hsphere
    push_cast at h
    simpa [(ZMod.natCast_eq_zero_iff d p).mpr hpd] using h
  have hpi : ¬ p ∣ i := by
    intro hi
    have ⟨hj, hk⟩ := eq_zero_of_sq_add_sq_eq_zero hp4 (x := (j : ZMod p)) (y := (k : ZMod p))
      (by simpa [(ZMod.natCast_eq_zero_iff i p).mpr hi] using hmod)
    exact hprim ⟨hi, (ZMod.natCast_eq_zero_iff j p).mp hj, (ZMod.natCast_eq_zero_iff k p).mp hk⟩
  have hpj : ¬ p ∣ j := by
    intro hj
    have ⟨hi, _⟩ := eq_zero_of_sq_add_sq_eq_zero hp4 (x := (i : ZMod p)) (y := (k : ZMod p))
      (by simpa [(ZMod.natCast_eq_zero_iff j p).mpr hj] using hmod)
    exact hpi ((ZMod.natCast_eq_zero_iff i p).mp hi)
  have hpk : ¬ p ∣ k := by
    intro hk
    have ⟨hi, _⟩ := eq_zero_of_sq_add_sq_eq_zero hp4 (x := (i : ZMod p)) (y := (j : ZMod p))
      (by simpa [(ZMod.natCast_eq_zero_iff k p).mpr hk] using hmod)
    exact hpi ((ZMod.natCast_eq_zero_iff i p).mp hi)

  have hp2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have hle : 2 * a * i * j ≤ b * k ^ 2 := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← hsum]
    exact Nat.le_add_left _ _
  have hcofactor : ¬ p ∣ b * k ^ 2 - 2 * a * i * j := by
    rw [Nat.dvd_sub_iff_right hle (dvd_mul_of_dvd_left hpb _)]
    simp [hp.dvd_mul, hp2, hpa, hpi, hpj]
  have hcofactor_ne : b * k ^ 2 - 2 * a * i * j ≠ 0 := by
    intro h
    exact hcofactor (h.symm ▸ dvd_zero p)
  refine ⟨hpd, hpi, hpj, hpk, ?_⟩
  have hval := congrArg (padicValNat p) hfactor
  rw [padicValNat.mul (pow_ne_zero _ ha.ne') (pow_ne_zero _ hd.ne'),
    padicValNat.mul hb.ne' hcofactor_ne, padicValNat.pow, padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd hpa, padicValNat.eq_zero_of_not_dvd hcofactor,
    mul_zero, zero_add, add_zero] at hval
  exact hval.symm

end D5.S3.Arith.Congruence.InertOctantClock
