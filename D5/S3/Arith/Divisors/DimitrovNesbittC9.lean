/- GID: D5/S3/Arith/Divisors/DimitrovNesbittC9
   generality: I
   mirror-B: D5/B/S3/Arith/Divisors/DimitrovNesbittC9
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Dimitrov's complete powered-sum Nesbitt Conjecture 9 holds for every n ≥ 2 and k ≥ 1. -/

/-
admission_basis: open-problem-resolution (#36089; Proved)
escape_witness: none
proof_shape:
  result: bind-only; full external endpoint: #36089.
  claim: exact source definition consumed by result.
Direct frozen dependencies:
  claim: OeisA344695GcdSigmaPsiPrimes.psi.
  result: DimitrovLowerBoundsC4C5.psi_ge, sigma_ge_psi, mixed_bound;
    DimitrovNesbittC8.normalized_nesbitt_ratio_inequality.
-/
import D5.S3.Arith.Divisors.DimitrovNesbittC8

/-! The powered-sum Nesbitt lower bound for Euler, Dedekind and divisor sums. -/

set_option autoImplicit false

namespace D5.S3.Arith.Divisors.DimitrovNesbittC9

open D5.S3.Arith.Divisors.OeisA344695GcdSigmaPsiPrimes (psi)
open D5.S3.Arith.Divisors.DimitrovLowerBoundsC4C5 (psi_ge sigma_ge_psi mixed_bound)
open D5.S3.Arith.Divisors.DimitrovNesbittC8 (normalized_nesbitt_ratio_inequality)

/-- Conjecture 9 of arXiv:2606.12484v1, including the powers in all three inner sums. -/
def claim : Prop := ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, 1 ≤ k →
  let a : ℝ := (Nat.totient n : ℝ) ^ k
  let b : ℝ := (psi n : ℝ) ^ k
  let c : ℝ := (ArithmeticFunction.sigma 1 n : ℝ) ^ k
  let A := a * (b + c)
  let B := b * (a + c)
  let C := c * (a + b)
  (5 * ((n : ℝ) - 1) ^ (2 * k) + 5 * ((n : ℝ) ^ 2 - 1) ^ k +
    2 * ((n : ℝ) + 1) ^ (2 * k)) /
    ((3 * ((n : ℝ) - 1) ^ k + ((n : ℝ) + 1) ^ k) *
      (((n : ℝ) - 1) ^ k + ((n : ℝ) + 1) ^ k)) ≤
    A / (B + C) + B / (A + C) + C / (A + B)

/-- The full original Dimitrov Conjecture 9 holds. -/
theorem result : claim := by
  intro n hn k _hk a b c A B C
  let u : ℝ := ((n : ℝ) - 1) ^ k
  let v : ℝ := ((n : ℝ) + 1) ^ k
  let q := v / u
  let r := (1 + q) / 2
  have hnReal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have haBase : 0 < (Nat.totient n : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < n by omega))
  have hphi : (Nat.totient n : ℝ) ≤ (n : ℝ) - 1 := by
    have hNat : Nat.totient n + 1 ≤ n := Nat.succ_le_of_lt (Nat.totient_lt n (by omega))
    have h : (Nat.totient n : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hNat
    linarith
  have ha : 0 < a := pow_pos haBase _
  have hu : 0 < u := pow_pos (sub_pos.mpr hnReal) _
  have haU : a ≤ u := pow_le_pow_left₀ haBase.le hphi _
  have huV : u ≤ v := pow_le_pow_left₀ (sub_pos.mpr hnReal).le (by linarith) _
  have hpsi : (n : ℝ) + 1 ≤ (psi n : ℝ) := by exact_mod_cast (psi_ge hn)
  have hvB : v ≤ b := pow_le_pow_left₀ (by positivity) hpsi _
  have hsig : (psi n : ℝ) ≤ (ArithmeticFunction.sigma 1 n : ℝ) := by
    exact_mod_cast (sigma_ge_psi hn)
  have hbC : b ≤ c := pow_le_pow_left₀ (by positivity) hsig _
  have hv := hu.trans_le huV
  have hb := hv.trans_le hvB
  have hc := hb.trans_le hbC
  have hq : 1 ≤ q := (one_le_div hu).mpr huV
  have hqB : q ≤ b / a := by
    apply (div_le_div_iff₀ hu ha).mpr
    exact (mul_le_mul_of_nonneg_right hvB ha.le).trans
      (mul_le_mul_of_nonneg_left haU hb.le)
  have hmix : A ≤ B ∧ B ≤ C ∧ r ≤ B / A := by
    simpa only [pow_one, Nat.sub_self, pow_zero, one_mul, r]
      using mixed_bound (m := 1) ha (haU.trans (huV.trans hvB)) hbC
        (by decide) hq hqB
  have hA : 0 < A := mul_pos ha (add_pos hb hc)
  have hB : 0 < B := mul_pos hb (add_pos ha hc)
  have hC : 0 < C := mul_pos hc (add_pos ha hb)
  have hr : 1 ≤ r := by dsimp only [r]; linarith
  have hrB : r ≤ B / A := hmix.2.2
  have hrC : r ≤ C / A :=
    hrB.trans (div_le_div_of_nonneg_right hmix.2.1 hA.le)
  have hnormalize :
      1 / (B / A + C / A) + (B / A) / (1 + C / A) +
          (C / A) / (1 + B / A) =
        A / (B + C) + B / (A + C) + C / (A + B) := by
    field_simp [hA.ne', (add_pos hA hB).ne', (add_pos hA hC).ne',
      (add_pos hB hC).ne'] <;> ring
  have hrForm : r = (u + v) / (2 * u) := by
    dsimp only [r, q]
    field_simp [hu.ne'] <;> ring
  have hnum : 4 * r ^ 2 + r + 1 = (5 * u ^ 2 + 5 * (u * v) + 2 * v ^ 2) / (2 * u ^ 2) := by
    rw [hrForm]
    field_simp [hu.ne'] <;> ring
  have hden : 2 * (r ^ 2 + r) = ((3 * u + v) * (u + v)) / (2 * u ^ 2) := by
    rw [hrForm]
    field_simp [hu.ne'] <;> ring
  have hmid : ((n : ℝ) ^ 2 - 1) ^ k = u * v := by
    rw [show (n : ℝ) ^ 2 - 1 = ((n : ℝ) - 1) * ((n : ℝ) + 1) by ring, mul_pow]
  rw [hmid, Nat.mul_comm 2 k, pow_mul ((n : ℝ) - 1) k 2, pow_mul ((n : ℝ) + 1) k 2]
  calc
    (5 * u ^ 2 + 5 * (u * v) + 2 * v ^ 2) / ((3 * u + v) * (u + v)) =
        (4 * r ^ 2 + r + 1) / (2 * (r ^ 2 + r)) := by
      rw [hnum, hden, div_div_div_cancel_right₀ (show 2 * u ^ 2 ≠ 0 by positivity)]
    _ ≤ 1 / (B / A + C / A) + (B / A) / (1 + C / A) +
        (C / A) / (1 + B / A) := normalized_nesbitt_ratio_inequality hr hrB hrC
    _ = _ := hnormalize

end D5.S3.Arith.Divisors.DimitrovNesbittC9
