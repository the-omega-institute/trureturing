/- GID: D5/S3/PrimeForms/Obstructions/InertOctantClock
   generality: G
   mirror-B: D5/B/S3/PrimeForms/Obstructions/InertOctantClock
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: At an inert prime the clock denominator exponent equals twice the pivot denominator exponent on a locally primitive rational sphere. -/


import Mathlib.NumberTheory.Padics.PadicVal.Basic
import D5.S3.PrimeForms.ThreeModFourDescent

namespace D5.S3.PrimeForms.Obstructions.InertOctantClock

private theorem eq_zero_of_sq_add_sq_eq_zero {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) {x y : ZMod p} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have hdvd : p ∣ x.val ^ 2 + y.val ^ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa using h
  obtain ⟨hx, hy⟩ := _root_.D5.S3.PrimeForms.ThreeModFourDescent.prime_dvd_dvd_of_dvd_sq_add_sq
    p x.val y.val (Fact.out : p.Prime) hp4 hdvd
  exact ⟨by simpa using (ZMod.natCast_eq_zero_iff x.val p).mpr hx,
    by simpa using (ZMod.natCast_eq_zero_iff y.val p).mpr hy⟩

/-- An inert prime dividing the reduced clock denominator divides the sphere denominator,
avoids all three sphere numerators, and occurs in the clock denominator with twice its
exponent in the sphere denominator. -/
theorem clock_denominator_exponent {a b i j k d p : ℕ}
    (hpa : ¬ p ∣ a) (hprim : ¬ (p ∣ i ∧ p ∣ j ∧ p ∣ k))
    (hp : p.Prime) (hp4 : p % 4 = 3) (hpb : p ∣ b)
    (hsphere : i ^ 2 + j ^ 2 + k ^ 2 = d ^ 2)
    (hclock : a ^ 2 * d ^ 2 + 2 * i * j * a * b = k ^ 2 * b ^ 2) :
    p ∣ d ∧ (¬ p ∣ i) ∧ (¬ p ∣ j) ∧ (¬ p ∣ k) ∧
      padicValNat p b = 2 * padicValNat p d := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum : a ^ 2 * d ^ 2 + b * (2 * a * i * j) = b * (b * k ^ 2) := by
    convert hclock using 1 <;> ring
  have hfactor : a ^ 2 * d ^ 2 = b * (b * k ^ 2 - 2 * a * i * j) := by
    rw [Nat.mul_sub, ← hsum, Nat.add_sub_cancel]
  have hpd : p ∣ d := by
    have hprod : p ∣ a ^ 2 * d ^ 2 := hfactor.symm ▸ dvd_mul_of_dvd_left hpb _
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hprod).resolve_left
      (fun h => hpa (hp.dvd_of_dvd_pow h)))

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

  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => hpa (h ▸ dvd_zero p))
  have hd : 0 < d := by
    by_contra! h
    have hi : i = 0 := by nlinarith [hsphere, show d = 0 by omega]
    exact hpi (hi ▸ dvd_zero p)
  have hb : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    simp [hb0, ha.ne', hd.ne'] at hfactor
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

end D5.S3.PrimeForms.Obstructions.InertOctantClock
