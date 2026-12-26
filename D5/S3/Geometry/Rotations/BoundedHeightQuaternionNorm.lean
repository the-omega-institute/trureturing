/- GID: D5/S3/Geometry/Rotations/BoundedHeightQuaternionNorm
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/BoundedHeightQuaternionNorm
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Primitive powers of integer quaternions and the greatest norm at bounded height. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Powers and products of integer quaternions without a common factor

Source: https://github.com/the-omega-institute/trureturing/issues/46688 , statement 33.

An integer quaternion `q = w + x i + y j + z k` is `primitive` when its four coordinates have no
common divisor except the units. Write `N(q) = w² + x² + y² + z²` for its norm.

From `q² = 2w q - N(q)` one gets `q ^ (n + 1) ≡ (2w) ^ n q` modulo every divisor of `N(q)`. So a
prime that divides `N(q)` but not `2w` never becomes a common factor of a power, a prime that
divides both is already a common factor of `q²`, and a prime that does not divide `N(q)` does not
divide `N(q) ^ n` either. This decides the primitivity of every power.

For `M ≥ 2` a primitive quaternion with coordinates of absolute value at most `M` has norm at most
`P = 4 M² - 2 M + 1`, because four coordinates `± M` share the factor `M`. If a product of `n`
such quaternions is an integer multiple of a primitive `q`, then `N(q) ≤ P ^ n`. The quaternion
`M + M i + M j + (M - 1) k` has norm `P = 2 M (2 M - 1) + 1`, which is coprime to `2 M`, so its
powers keep the full norm `P ^ n` and the bound is attained for every `n`. For `M = 1` the bound
fails, since `1 + i + j + k` is primitive of norm `4 > 3`. -/

set_option autoImplicit false

open scoped Quaternion
open Quaternion (normSq)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.ShortIntegerProbes (primitive)

namespace D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm

/-- A primitive integer quaternion whose coordinates have absolute value at most `M`. -/
def IsStep (M : ℤ) (s : ℍ[ℤ]) : Prop :=
  primitive s ∧ |s.re| ≤ M ∧ |s.imI| ≤ M ∧ |s.imJ| ≤ M ∧ |s.imK| ≤ M

/-- The quaternion `M + M i + M j + (M - 1) k`. -/
def extremalStep (M : ℤ) : ℍ[ℤ] := ⟨M, M, M, M - 1⟩

/-- Primitivity fails exactly when a prime divides all four coordinates. -/
private theorem primitive_iff_prime (q : ℍ[ℤ]) :
    primitive q ↔ ∀ p : ℤ, Prime p → ¬ ∃ r : ℍ[ℤ], q = p • r := by
  constructor
  · rintro h p hp ⟨r, rfl⟩
    exact hp.not_isUnit (h p (by simp) (by simp) (by simp) (by simp))
  · intro h d h0 h1 h2 h3
    by_contra hd
    obtain ⟨p, hp, hpd⟩ := Int.exists_prime_and_dvd (n := d)
      (fun e => hd (Int.isUnit_iff_natAbs_eq.2 e))
    obtain ⟨a, ha⟩ := hpd.trans h0
    obtain ⟨b, hb⟩ := hpd.trans h1
    obtain ⟨c, hc⟩ := hpd.trans h2
    obtain ⟨e, he⟩ := hpd.trans h3
    exact h p hp ⟨⟨a, b, c, e⟩, by ext <;> simp [ha, hb, hc, he]⟩

/-- The quadratic equation of an integer quaternion. -/
private theorem sq_eq (q : ℍ[ℤ]) : q * q = (2 * q.re) • q - (normSq q) • (1 : ℍ[ℤ]) := by
  have h := Quaternion.star_mul_self q
  rw [Quaternion.star_eq_two_re_sub, sub_mul, Quaternion.coe_mul_eq_smul] at h
  have h1 := Quaternion.coe_mul_eq_smul (normSq q) (1 : ℍ[ℤ])
  rw [mul_one] at h1
  rw [← h1, ← h, sub_sub_cancel]

/-- Modulo a divisor of the norm, a power is a scalar multiple of the quaternion. -/
private theorem pow_succ_congr {q : ℍ[ℤ]} {d : ℤ} (hd : d ∣ normSq q) (n : ℕ) :
    ∃ r : ℍ[ℤ], q ^ (n + 1) = (2 * q.re) ^ n • q + d • r := by
  obtain ⟨m, hm⟩ := hd
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r * q - ((2 * q.re) ^ n * m) • 1, ?_⟩
    rw [pow_succ, hr, add_mul, smul_mul_assoc, smul_mul_assoc, sq_eq, hm, smul_sub, smul_sub,
      smul_smul, smul_smul, smul_smul, pow_succ, show (2 * q.re) ^ n * (d * m) =
        d * ((2 * q.re) ^ n * m) by ring]
    abel

/-- **Primitivity of powers.** The power `q ^ n` is primitive exactly when `n = 0`, or `q` is
primitive and either `n = 1` or `2 Re q` and `N(q)` are coprime. In particular all powers of a
primitive `q` are primitive if and only if `q²` is, if and only if `2 Re q` and `N(q)` are
coprime. -/
theorem primitive_pow_iff (q : ℍ[ℤ]) (n : ℕ) :
    primitive (q ^ n) ↔
      n = 0 ∨ primitive q ∧ (n = 1 ∨ IsCoprime (2 * q.re) (normSq q)) := by
  constructor
  · intro h
    rcases n with _ | _ | n
    · exact Or.inl rfl
    · exact Or.inr ⟨by simpa using h, Or.inl rfl⟩
    · rw [primitive_iff_prime] at h
      refine Or.inr ⟨(primitive_iff_prime q).2 ?_, Or.inr ?_⟩
      · rintro p hp ⟨r, hr⟩
        exact h p hp ⟨r * q ^ (n + 1), by rw [pow_succ' q (n + 1), ← smul_mul_assoc, ← hr]⟩
      · refine isCoprime_of_prime_dvd ?_ ?_
        · rintro ⟨-, h0⟩
          refine h 2 Int.prime_two ⟨0, ?_⟩
          rw [Quaternion.normSq_eq_zero.1 h0]
          simp
        · intro p hp ht hN
          obtain ⟨r, hr⟩ := pow_succ_congr hN (n + 1)
          obtain ⟨t, ht⟩ := ht
          refine h p hp ⟨(t * (2 * q.re) ^ n) • q + r, ?_⟩
          rw [hr, smul_add, smul_smul, pow_succ, ← mul_assoc p t, ← ht, mul_comm (2 * q.re)]
  · rintro (rfl | ⟨hq, rfl | hc⟩)
    · intro d hd _ _ _
      exact isUnit_of_dvd_one (by simpa using hd)
    · simpa using hq
    · rcases n with _ | n
      · intro d hd _ _ _
        exact isUnit_of_dvd_one (by simpa using hd)
      rw [primitive_iff_prime]
      rintro p hp ⟨r, hr⟩
      have hN : p ∣ normSq q := by
        have h := congrArg normSq hr
        rw [map_pow, Quaternion.normSq_smul] at h
        exact hp.dvd_of_dvd_pow (h ▸ (dvd_pow_self p two_ne_zero).mul_right _)
      have ht : ¬ p ∣ (2 * q.re) ^ n := fun h =>
        hp.not_isUnit (hc.isUnit_of_dvd' (hp.dvd_of_dvd_pow h) hN)
      obtain ⟨s, hs⟩ := pow_succ_congr hN n
      have key : (2 * q.re) ^ n • q = p • (r - s) := by
        rw [smul_sub, ← hr, hs, add_sub_cancel_right]
      have coord : ∀ x y : ℤ, (2 * q.re) ^ n * x = p * y → p ∣ x := fun x y h =>
        (hp.dvd_or_dvd (Dvd.intro y h.symm)).resolve_left ht
      refine hp.not_isUnit (hq p (coord _ (r - s).re ?_) (coord _ (r - s).imI ?_)
        (coord _ (r - s).imJ ?_) (coord _ (r - s).imK ?_))
      · simpa only [Quaternion.re_smul, smul_eq_mul] using congrArg (fun x : ℍ[ℤ] => x.re) key
      · simpa only [Quaternion.imI_smul, smul_eq_mul] using congrArg (fun x : ℍ[ℤ] => x.imI) key
      · simpa only [Quaternion.imJ_smul, smul_eq_mul] using congrArg (fun x : ℍ[ℤ] => x.imJ) key
      · simpa only [Quaternion.imK_smul, smul_eq_mul] using congrArg (fun x : ℍ[ℤ] => x.imK) key

/-- A primitive quaternion of height at most `M ≥ 2` has norm at most `4 M² - 2 M + 1`. -/
private theorem normSq_step_le {M : ℤ} (hM : 2 ≤ M) {s : ℍ[ℤ]} (hs : IsStep M s) :
    normSq s ≤ 4 * M ^ 2 - 2 * M + 1 := by
  obtain ⟨hp, h0, h1, h2, h3⟩ := hs
  have sq_le : ∀ x : ℤ, |x| ≤ M → x ^ 2 ≤ M ^ 2 := fun x hx => sq_le_sq' (by
    linarith [(abs_le.1 hx).1]) (abs_le.1 hx).2
  have small : ∀ x : ℤ, |x| ≤ M → ¬ M ∣ x → x ^ 2 ≤ (M - 1) ^ 2 := by
    intro x hx hd
    obtain ⟨hl, hu⟩ := abs_le.1 hx
    have hl' : x ≠ -M := fun e => hd (e ▸ (dvd_refl M).neg_right)
    have hu' : x ≠ M := fun e => hd (e ▸ dvd_refl M)
    exact sq_le_sq' (by omega) (by omega)
  have a0 := sq_le _ h0
  have a1 := sq_le _ h1
  have a2 := sq_le _ h2
  have a3 := sq_le _ h3
  rw [Quaternion.normSq_def']
  by_cases d0 : M ∣ s.re
  · by_cases d1 : M ∣ s.imI
    · by_cases d2 : M ∣ s.imJ
      · by_cases d3 : M ∣ s.imK
        · have hu := Int.isUnit_iff.1 (hp M d0 d1 d2 d3)
          omega
        · linarith [small _ h3 d3]
      · linarith [small _ h2 d2]
    · linarith [small _ h1 d1]
  · linarith [small _ h0 d0]

private theorem normSq_prod_le {M : ℤ} (hM : 2 ≤ M) (l : List ℍ[ℤ]) (hl : ∀ s ∈ l, IsStep M s) :
    normSq l.prod ≤ (4 * M ^ 2 - 2 * M + 1) ^ l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.prod_cons, map_mul, List.length_cons, pow_succ']
    have hs := normSq_step_le hM (hl s (by simp))
    exact mul_le_mul hs (ih fun t ht => hl t (by simp [ht])) Quaternion.normSq_nonneg
      (Quaternion.normSq_nonneg.trans hs)

private theorem step_ne_zero {M : ℤ} {s : ℍ[ℤ]} (hs : IsStep M s) : s ≠ 0 := by
  rintro rfl
  exact not_isUnit_zero (hs.1 0 (by simp) (by simp) (by simp) (by simp))

private theorem normSq_extremalStep (M : ℤ) :
    normSq (extremalStep M) = 4 * M ^ 2 - 2 * M + 1 := by
  rw [Quaternion.normSq_def', extremalStep]
  ring

private theorem isStep_extremalStep {M : ℤ} (hM : 1 ≤ M) : IsStep M (extremalStep M) := by
  refine ⟨fun d h _ _ h' => isUnit_of_dvd_one ?_, ?_⟩
  · have := dvd_sub h h'
    simpa [extremalStep] using this
  · simp only [extremalStep, abs_le]
    omega

/-- **The greatest reduced norm at bounded height.** Let `M ≥ 2` and `P = 4 M² - 2 M + 1`. Among
all primitive `q` such that a product of `n` primitive integer quaternions with coordinates of
absolute value at most `M` equals `c q` for an integer `c`, the greatest norm is `P ^ n`. The
`n`-th power of `M + M i + M j + (M - 1) k` is primitive and attains it. -/
theorem isGreatest_normSq_reduced_product {M : ℤ} (hM : 2 ≤ M) (n : ℕ) :
    primitive (extremalStep M ^ n) ∧
      normSq (extremalStep M ^ n) = (4 * M ^ 2 - 2 * M + 1) ^ n ∧
      IsGreatest {N : ℤ | ∃ (l : List ℍ[ℤ]) (c : ℤ) (q : ℍ[ℤ]), l.length = n ∧
        (∀ s ∈ l, IsStep M s) ∧ l.prod = c • q ∧ primitive q ∧ normSq q = N}
        ((4 * M ^ 2 - 2 * M + 1) ^ n) := by
  have hstep := isStep_extremalStep (M := M) (by omega)
  have hprim : primitive (extremalStep M ^ n) := by
    refine (primitive_pow_iff _ n).2 (Or.inr ⟨hstep.1, Or.inr ?_⟩)
    rw [normSq_extremalStep]
    exact ⟨1 - 2 * M, 1, by simp only [extremalStep]; ring⟩
  have hnorm : normSq (extremalStep M ^ n) = (4 * M ^ 2 - 2 * M + 1) ^ n := by
    rw [map_pow, normSq_extremalStep]
  refine ⟨hprim, hnorm, ⟨List.replicate n (extremalStep M), 1, extremalStep M ^ n, by simp,
    fun s hs => (List.eq_of_mem_replicate hs) ▸ hstep, by simp, hprim, hnorm⟩, ?_⟩
  rintro N ⟨l, c, q, rfl, hl, hprod, -, rfl⟩
  have hc : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hprod
    exact step_ne_zero (hl 0 (List.prod_eq_zero_iff.1 hprod)) rfl
  have h := normSq_prod_le hM l hl
  rw [hprod, Quaternion.normSq_smul] at h
  have h1 : 1 ≤ c ^ 2 := Order.one_le_iff_pos.2 (by positivity)
  exact (le_mul_of_one_le_left Quaternion.normSq_nonneg h1).trans h

end D5.S3.Geometry.Rotations.BoundedHeightQuaternionNorm
