/- GID: D5/S3/Arith/Primes/HarmonicNumeratorCertificates
   generality: I
   mirror-B: D5/B/S3/Arith/Primes/HarmonicNumeratorCertificates
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite numerator certificates give sharp harmonic cancellation bounds at 3 and 5. -/

import D5.S3.Arith.Primes.HarmonicPrefixCancellation

/-! The parent of a harmonic numerator hit is another hit, giving finite certificates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Primes.HarmonicNumeratorCertificates
open D5.S3.Arith.Primes.HarmonicPrefixCancellation

def H : ℕ → ℚ
  | 0 => 0
  | n + 1 => H n + (↑(n + 1) : ℚ)⁻¹

theorem H_eq (n : ℕ) : H n = harmonic n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [H, ih, harmonic_succ]

theorem zero_parent (p n : ℕ) (hp : p.Prime)
    (hz : (p : ℤ) ∣ (harmonic n).num) :
    (p : ℤ) ∣ (harmonic (n / p)).num := by
  have hn : p ∣ (harmonic n).num.natAbs :=
    Int.natCast_dvd.mp hz
  have hd : ¬ p ∣ (harmonic n).den := by
    intro h
    have hg := Nat.dvd_gcd hn h
    rw [(harmonic n).reduced.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hv := padicValNat.eq_zero_of_not_dvd hd
  have ht := prefixVal hp n 1 (by omega)
  rw [pow_one] at ht
  exact ht.mp (by omega)

theorem finite_certificate
    (p B : ℕ) (hp : p.Prime)
    (S : ℕ → Prop)
    (_hB : 0 < B)
    (hsmall : ∀ n, S n → n < B)
    (hchild : ∀ n, S (n / p) → n < B)
    (ht : ∀ i : Fin B, (p : ℤ) ∣ (H i.val).num ↔ S i.val)
    (n : ℕ) :
    (p : ℤ) ∣ (harmonic n).num ↔ S n := by
  have local_test (m : ℕ) (hm : m < B) :
      (p : ℤ) ∣ (harmonic m).num ↔ S m := by
    simpa only [H_eq] using ht ⟨m, hm⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < B
    · exact local_test n h
    · constructor
      · intro hz
        have hn : 0 < n := by omega
        have hpar := zero_parent p n hp hz
        have hs := (ih (n / p)
          (Nat.div_lt_self hn hp.one_lt)).mp hpar
        exact (h (hchild n hs)).elim
      · intro hs
        exact (h (hsmall n hs)).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem numerator_three (n : ℕ) :
    ((3 : ℕ) : ℤ) ∣ (harmonic n).num ↔
      n = 0 ∨ n = 2 ∨ n = 7 ∨ n = 22 := by
  apply finite_certificate 3 69 (by decide)
    (fun m => m = 0 ∨ m = 2 ∨ m = 7 ∨ m = 22)
    (by decide) (by intro m hm; omega)
    (by intro m hm; omega)
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem numerator_five (n : ℕ) :
    ((5 : ℕ) : ℤ) ∣ (harmonic n).num ↔
      n = 0 ∨ n = 4 ∨ n = 20 ∨ n = 24 := by
  apply finite_certificate 5 125 (by decide)
    (fun m => m = 0 ∨ m = 4 ∨ m = 20 ∨ m = 24)
    (by decide) (by intro m hm; omega)
    (by intro m hm; omega)
  decide +kernel

theorem denominator_three (n b : ℕ) (hb : 0 < b) :
    padicValNat 3 (harmonic n).den < b ↔
      n / 3 ^ b = 0 ∨ n / 3 ^ b = 2 ∨
      n / 3 ^ b = 7 ∨ n / 3 ^ b = 22 := by
  rw [prefixVal (by decide : Nat.Prime 3) n b hb,
      numerator_three]

theorem denominator_five (n b : ℕ) (hb : 0 < b) :
    padicValNat 5 (harmonic n).den < b ↔
      n / 5 ^ b = 0 ∨ n / 5 ^ b = 4 ∨
      n / 5 ^ b = 20 ∨ n / 5 ^ b = 24 := by
  rw [prefixVal (by decide : Nat.Prime 5) n b hb,
      numerator_five]

theorem cancellation_bound (p n r : ℕ)
    (hp : p.Prime) (hr : 0 < r)
    (hz : ∀ m : ℕ, (p : ℤ) ∣ (harmonic m).num →
      m < p ^ (r - 1)) :
    ¬ p ^ r ∣ G n := by
  intro h
  obtain ⟨ha, hm⟩ := (G_local_criterion p n r hp hr).mp h
  have hn : n ≠ 0 := by
    intro he
    subst n
    simp at ha <;> omega
  have hpow := Nat.pow_log_le_self p hn
  have he : p.log n = (r - 1) + (p.log n - r + 1) := by
    omega
  rw [he, pow_add] at hpow
  have hl : p ^ (r - 1) ≤ n / p ^ (p.log n - r + 1) :=
    (Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr hpow
  exact (not_lt_of_ge hl) (hz _ hm)

theorem no_eighty_one (n : ℕ) : ¬ 81 ∣ G n := by
  change ¬ 3 ^ 4 ∣ G n
  apply cancellation_bound 3 n 4 (by decide) (by decide)
  intro m hm
  rw [numerator_three] at hm
  change m < 27
  omega

theorem no_one_twenty_five (n : ℕ) : ¬ 125 ∣ G n := by
  change ¬ 5 ^ 3 ∣ G n
  apply cancellation_bound 5 n 3 (by decide) (by decide)
  intro m hm
  rw [numerator_five] at hm
  change m < 25
  omega


theorem reaches_three : 27 ∣ G 66 := by
  apply (G_local_criterion 3 66 3 (by decide) (by decide)).mpr
  rw [numerator_three]
  decide +kernel

theorem reaches_five : 25 ∣ G 100 := by
  apply (G_local_criterion 5 100 2 (by decide) (by decide)).mpr
  rw [numerator_five]
  decide +kernel

end D5.S3.Arith.Primes.HarmonicNumeratorCertificates
