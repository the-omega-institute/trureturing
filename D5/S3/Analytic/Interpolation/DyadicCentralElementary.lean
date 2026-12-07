/- GID: D5/S3/Analytic/Interpolation/DyadicCentralElementary
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/DyadicCentralElementary
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Over a characteristic-zero integral domain in which two is a nonunit, the central elementary symmetric sum of any even list of nodes congruent to one modulo four is nonzero. -/

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
set_option autoImplicit false

namespace D5.S3.Analytic.Interpolation.DyadicCentralElementary

private abbrev bits (m : ℕ) := (Nat.digits 2 m).sum

private lemma bits_two (n : ℕ) : bits (2 * n) = bits n := by
  by_cases hn : n = 0
  · subst n
    simp [bits]
  · simp [bits, Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hn)]

private lemma bits_factorial (n : ℕ) : padicValNat 2 n.factorial + bits n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have l := Nat.digit_sum_le 2 n
  change bits n ≤ n at l
  change (2-1) * padicValNat 2 n.factorial = n - bits n at h
  omega

private lemma bits_add (a b : ℕ) : bits (a+b) ≤ bits a + bits b := by
  have h := congrArg (padicValNat 2) (Nat.choose_mul_factorial_mul_factorial (n := a+b) (k := a) (by omega))
  have hc := Nat.choose_ne_zero (n := a+b) (k := a) (by omega)
  rw [Nat.add_sub_cancel_left, padicValNat.mul (Nat.mul_ne_zero hc (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
      padicValNat.mul hc (Nat.factorial_ne_zero _)] at h
  have x := bits_factorial a
  have y := bits_factorial b
  have z := bits_factorial (a+b)
  omega

private theorem central_choose_shift (d h : ℕ) (hle : h ≤ d) :
    padicValNat 2 ((2*d).choose d) ≤ padicValNat 2 ((2*d-h).choose (d-h)) + bits h := by
  have hd : d ≤ 2*d := by omega
  have hc := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) hd
  have hs := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := 2) (show d-h ≤ 2*d-h by omega)
  change (2-1) * padicValNat 2 ((2*d).choose d) = bits d + bits (2*d-d) - bits (2*d) at hc
  change (2-1) * padicValNat 2 ((2*d-h).choose (d-h)) = bits (d-h) + bits (2*d-h-(d-h)) - bits (2*d-h) at hs
  rw [show 2*d-d=d by omega, bits_two] at hc
  rw [show 2*d-h-(d-h)=d by omega] at hs
  have hsum := bits_add (2*(d-h)) h
  rw [bits_two, show 2*(d-h)+h=2*d-h by omega] at hsum
  omega


open Finset
private lemma expand_subset {ι R : Type*} [DecidableEq ι] [CommRing R]
    (T : Finset ι) (d : ℕ) (f : ι → R) :
    ∑ S ∈ T.powersetCard d, ∏ i ∈ S, (1 + f i) =
    ∑ U ∈ T.powerset, (((T.powersetCard d).filter (U ⊆ ·)).card : R) *
      ∏ i ∈ U, f i := by
  classical
  simp_rw [Finset.prod_one_add]
  calc
    _ = ∑ S ∈ T.powersetCard d, ∑ U ∈ T.powerset,
        if U ⊆ S then ∏ i ∈ U, f i else 0 := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [← Finset.sum_filter]
      have hsub := (Finset.mem_powersetCard.mp hS).1
      congr 1
      ext U
      simp only [mem_powerset, mem_filter]
      exact ⟨fun h => ⟨h.trans hsub, h⟩, And.right⟩
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro U hU
      rw [← Finset.sum_filter]
      simp

private lemma coeff_dvd {d h : ℕ} (hh : 0 < h) (hle : h ≤ d) :
    2^(padicValNat 2 ((2*d).choose d)+1) ∣ 4^h * ((2*d-h).choose (d-h)) := by
  have hc : _root_.Nat.choose (2*d-h) (d-h) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hval := central_choose_shift d h hle
  have hd := Nat.digit_sum_le 2 h
  change bits h ≤ h at hd
  rw [padicValNat_dvd_iff_le (Nat.mul_ne_zero (by positivity) hc)]
  rw [padicValNat.mul (by positivity) hc, padicValNat.pow, show padicValNat 2 4 = 2 by rw [show (4:ℕ) = 2^2 by decide, padicValNat.pow, padicValNat.self (by decide)]]
  omega

private lemma central_remainder_dvd {R : Type*} [CommRing R] (d : ℕ) (u : Fin (2*d) → R) :
    (2:R)^(padicValNat 2 ((2*d).choose d)+1) ∣
        (∑ S ∈ (univ : Finset (Fin (2*d))).powersetCard d,
          ∏ i ∈ S, (1 + 4 * u i)) - ((2*d).choose d : R) := by
  classical
  let T : Finset (Fin (2*d)) := univ
  let F (U : Finset (Fin (2*d))) : R :=
    (((T.powersetCard d).filter (U ⊆ ·)).card : R) * ∏ i ∈ U, (4*u i)
  rw [expand_subset]
  change _ ∣ (∑ U ∈ T.powerset, F U) - _
  have h0 : F ∅ = ((2*d).choose d : R) := by simp [F, T]
  have mem0 : (∅ : Finset (Fin (2*d))) ∈ T.powerset := by simp
  rw [← h0, ← Finset.sum_erase_add _ _ mem0, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro U hU
  have hx := Finset.mem_erase.mp hU
  have hh : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hx.1)
  by_cases hle : U.card ≤ d
  · have hsub : U ⊆ T := by simp [T]
    have count := Finset.card_filter_powersetCard_subset U T d hsub hle
    simp only [T, card_univ, Fintype.card_fin] at count
    simp only [F, T, count, Finset.prod_mul_distrib, Finset.prod_const]
    obtain ⟨q,hq⟩ := coeff_dvd hh hle
    have hc : (4:R)^U.card * ((2*d-U.card).choose (d-U.card) : R) =
        (2:R)^(padicValNat 2 ((2*d).choose d)+1) * (q:R) := by
      simpa using congrArg (fun n : ℕ => (n:R)) hq
    use (q:R) * ∏ i ∈ U, u i
    calc
      _ = ((4:R)^U.card * ((2*d-U.card).choose (d-U.card) : R)) * ∏ i ∈ U, u i := by ring
      _ = _ := by rw [hc]; ring
  · have hnone : ((T.powersetCard d).filter (U ⊆ ·)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro S hS hUS
      exact hle ((Finset.card_le_card hUS).trans_eq (Finset.mem_powersetCard.mp hS).2)
    simp [F, hnone]

private lemma exact_order_cast {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (hunit : ¬ IsUnit (2:R)) {n : ℕ} (hn : n ≠ 0) :
    ¬ (2:R)^(padicValNat 2 n+1) ∣ (n:R) := by
  let v := padicValNat 2 n
  have hd : 2^v ∣ n := (padicValNat_dvd_iff_le hn).2 le_rfl
  let q := n/2^v
  have hmul : 2^v * q = n := Nat.mul_div_cancel' hd
  have hq : q ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn hmul.symm
  have hv : padicValNat 2 q = 0 := by simp [q, padicValNat.div_pow hd, v]
  have hodd : ¬ 2 ∣ q := fun h => ((dvd_iff_padicValNat_ne_zero hq).mp h) hv
  have hr : q = 2*(q/2)+1 := by omega
  rintro ⟨x,hx⟩
  change (n:R) = (2:R)^(v+1)*x at hx
  have hqr : (q:R) = 2*x := by
    apply mul_left_cancel₀ (pow_ne_zero v (two_ne_zero' R))
    calc
      _ = (n:R) := by exact_mod_cast hmul
      _ = _ := by rw [hx,pow_succ]; ring
  have hrR : (q:R) = 2*((q/2:ℕ):R)+1 := by exact_mod_cast hr
  apply hunit
  apply isUnit_of_dvd_one
  use x - ((q/2:ℕ):R)
  calc
    (1:R) = (q:R) - 2*((q/2:ℕ):R) := by rw [hrR]; ring
    _ = _ := by rw [hqr]; ring

/-- The middle elementary symmetric sum of the indexed nodes `1 + 4 uᵢ` is nonzero. -/
theorem central_elementary_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (hunit : ¬ IsUnit (2:R)) (d : ℕ) (u : Fin (2*d) → R) :
    ∑ S ∈ (univ : Finset (Fin (2*d))).powersetCard d,
       (∏ i ∈ S, (1 + 4*u i)) ≠ 0 := by
  intro hz
  have hc := central_remainder_dvd d u
  rw [hz, zero_sub, dvd_neg] at hc
  exact exact_order_cast hunit (Nat.choose_ne_zero (by omega)) hc

end D5.S3.Analytic.Interpolation.DyadicCentralElementary
