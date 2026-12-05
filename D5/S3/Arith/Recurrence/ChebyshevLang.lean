/- GID: D5/S3/Arith/Recurrence/ChebyshevLang
   generality: I
   mirror-B: D5/B/S3/Arith/Recurrence/ChebyshevLang
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Lang's fifth-power Chebyshev telescoping identity and normalized polynomial form. -/

import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Localization.FractionRing

open scoped BigOperators
open Finset
open Polynomial

namespace D5.S3.Arith.Recurrence.ChebyshevLang

noncomputable section

/- The variable is y=x^2.  These are the even-indexed signed S-polynomials and
the odd-indexed S-polynomials divided by x, written directly in Z[y]. -/
private def W : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => (2 - X) * W (n + 1) - W n

private theorem W_step (n : ℕ) : W (n + 2) = (2 - X) * W (n + 1) - W n := rfl

private def C (n : ℕ) : ℤ[X] := W (n + 1) - W n

private def P (n : ℕ) : ℤ[X] := (1 - C n) /ₘ (X : ℤ[X])

private def Q (z : ℤ[X]) : ℤ[X] :=
  (X - 3) * z ^ 5 - 5 * (X - 2) * z ^ 3 + (10 * X - 15) * z

private def factor : ℤ[X] := (X - 3) * (X ^ 2 - 5 * X + 5)

private def H (n : ℕ) : ℤ[X] :=
  C n ^ 3 + 2 * C n ^ 2 - 2 * C n - 6 + P n * (3 * C n ^ 2 + 9 * C n + 8)

private def h (n : ℕ) : ℤ[X] := -14 + (X + 1) * P n * (3 * C n ^ 2 + 9 * C n + 8)

private theorem C_eval_zero (n : ℕ) : (C n).eval 0 = 1 := by
  have hw : ∀ m, (W m).eval 0 = m := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero => simp [W]
    | one => simp [W]
    | more m ih₁ ih₂ =>
        simp only [W, eval_sub, eval_mul, eval_X, eval_ofNat]
        rw [ih₁, ih₂]
        push_cast
        ring
  simp [C, hw]

private theorem P_mul (n : ℕ) : 1 - C n = X * P n := by
  dsimp [P]
  have hx := (mul_divByMonic_eq_iff_isRoot (a := (0 : ℤ)) (p := 1 - C n)).mpr
  have hz : (1 - C n).IsRoot 0 := by
    change (1 - C n).eval 0 = 0
    simp [C_eval_zero]
  simpa using (hx hz).symm

private theorem C_diff (n : ℕ) : C (n + 1) - C n = -X * W (n + 1) := by
  simp only [C]
  rw [W_step n]
  ring

private theorem W_cassini (n : ℕ) :
    W (n + 1) ^ 2 - W n * W (n + 2) = 1 := by
  induction n with
  | zero => simp [W]
  | succ n ih =>
      change W (n + 2) ^ 2 - W (n + 1) * W (n + 3) = 1
      rw [W_step (n + 1), W_step n]
      rw [W_step n] at ih
      linear_combination ih

private theorem C_invariant (n : ℕ) :
    C n * C (n + 1) = 1 - X * W (n + 1) ^ 2 := by
  have hi := W_cassini n
  dsimp [C] at hi ⊢
  rw [W_step n]
  rw [W_step n] at hi
  linear_combination hi

private theorem q_diff (n : ℕ) :
    Q (C (n + 1)) - Q (C n) = - factor * X ^ 3 * W (n + 1) ^ 5 := by
  have hd := C_diff n
  have hi := C_invariant n
  let a := C (n + 1)
  let b := C n
  calc
    Q a - Q b = (a - b) *
        ((X - 3) * ((a - b)^4 + 5 * (a - b)^2 * (a*b) + 5 * (a*b)^2)
        - 5 * (X - 2) * ((a-b)^2 + 3*(a*b)) + (10*X-15)) := by
          dsimp [Q]
          ring
    _ = - factor * X ^ 3 * W (n + 1) ^ 5 := by
          dsimp [a, b, factor] at hd hi ⊢
          have hi' : C (n + 1) * C n = 1 - X * W (n + 1) ^ 2 := by
            simpa [mul_comm] using hi
          rw [hd, hi']
          ring

private theorem q_endpoint (z : ℤ[X]) :
    Q z - Q 1 = (z - 1) ^ 2 *
      (X * (z ^ 3 + 2 * z ^ 2 - 2 * z - 6) - (z - 1) * (3 * z ^ 2 + 9 * z + 8)) := by
  dsimp [Q]
  ring

private theorem quotient_identity (n : ℕ) :
    (P n) ^ 2 * H n = factor * ∑ k ∈ range n, (- W (k + 1) ^ 5) := by
  have hsum : Q (C n) - Q (C 0) =
      - factor * X ^ 3 * ∑ k ∈ range n, W (k + 1) ^ 5 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      calc
        Q (C (n + 1)) - Q (C 0) =
            (Q (C n) - Q (C 0)) + (Q (C (n + 1)) - Q (C n)) := by ring
        _ = - factor * X ^ 3 * (∑ k ∈ range n, W (k + 1) ^ 5 + W (n + 1) ^ 5) := by
          rw [ih, q_diff]
          ring
  have hend := q_endpoint (C n)
  have hc0 : C 0 = 1 := by norm_num [C, W]
  have hp := P_mul n
  have hc0q : Q (C 0) = Q 1 := by rw [hc0]
  rw [hc0q] at hsum
  rw [hend] at hsum
  have hp' : C n - 1 = -X * P n := by
    calc
      C n - 1 = -(1 - C n) := by ring
      _ = -X * P n := by rw [hp, neg_mul]
  rw [hp'] at hsum
  apply mul_left_cancel₀ (pow_ne_zero 3 (X_ne_zero : (X : ℤ[X]) ≠ 0))
  rw [sum_neg_distrib]
  dsimp [H]
  linear_combination hsum

private theorem natDegree_W (n : ℕ) : (W (n + 1)).natDegree = n := by
  have hx : (2 - X : ℤ[X]).natDegree = 1 := by
    rw [show (2 - X : ℤ[X]) = -(X - Polynomial.C 2) by simp]
    rw [natDegree_neg, natDegree_X_sub_C]
  have hx0 : (2 - X : ℤ[X]) ≠ 0 := by
    intro h
    simp [h] at hx
  induction n using Nat.twoStepInduction with
  | zero => simp [W]
  | one => simpa [W] using hx
  | more n ih₀ ih₁ =>
      have hz : W (n + 2) ≠ 0 := by
        intro h
        simp [h] at ih₁
      change (W (n + 3)).natDegree = n + 2
      rw [W_step (n + 1), natDegree_sub_eq_left_of_natDegree_lt]
      · rw [natDegree_mul hx0 hz, hx, ih₁]
        omega
      · rw [natDegree_mul hx0 hz, hx, ih₁, ih₀]
        omega

private theorem natDegree_C (n : ℕ) : (C n).natDegree = n := by
  cases n with
  | zero => simp [C, W]
  | succ n =>
    rw [C, natDegree_sub_eq_left_of_natDegree_lt, natDegree_W]
    rw [natDegree_W, natDegree_W]
    omega

private theorem P_ne_zero (n : ℕ) (hn : 0 < n) : P n ≠ 0 := by
  intro hp
  have he := congrArg natDegree (P_mul n)
  rw [hp, mul_zero, natDegree_zero,
    natDegree_sub_eq_right_of_natDegree_lt (by simpa [natDegree_C] using hn),
    natDegree_C] at he
  omega

private theorem natDegree_P (n : ℕ) (hn : 0 < n) : (P n).natDegree = n - 1 := by
  have he := congrArg natDegree (P_mul n)
  rw [natDegree_sub_eq_right_of_natDegree_lt (by simpa [natDegree_C] using hn),
    natDegree_C, natDegree_mul X_ne_zero (P_ne_zero n hn), natDegree_X] at he
  omega

private theorem h_eq (n : ℕ) : h n = H n + 3 * C n - 8 * C n ^ 2 - 4 * C n ^ 3 := by
  have hp := P_mul n
  dsimp [H, h]
  linear_combination -(3 * C n ^ 2 + 9 * C n + 8) * hp

private theorem natDegrees (n : ℕ) (hn : 0 < n) :
    (H n).natDegree = 3 * n ∧ (h n).natDegree = 3 * n := by
  let c := C n
  let p := P n
  have hc : c.natDegree = n := natDegree_C n
  have hp : p.natDegree = n - 1 := natDegree_P n hn
  have mul_const_le (a : ℤ) (f : ℤ[X]) : (Polynomial.C a * f).natDegree ≤ f.natDegree :=
    natDegree_C_mul_le a f
  have h2 : ((2 : ℤ[X]) * c ^ 2).natDegree ≤ 2 * n := by
    exact (mul_const_le 2 (c ^ 2)).trans_eq (by rw [natDegree_pow, hc])
  have h3 : ((3 : ℤ[X]) * c ^ 2).natDegree = 2 * n := by
    change (Polynomial.C 3 * c ^ 2).natDegree = 2 * n
    rw [natDegree_C_mul (by decide : (3 : ℤ) ≠ 0), natDegree_pow, hc]
  have hl (a : ℤ) : (Polynomial.C a * c).natDegree ≤ n := by
    simpa [hc] using mul_const_le a c
  let b := 3 * c ^ 2 + 9 * c + 8
  have hb : b.natDegree = 2 * n := by
    have hlt : ((9 : ℤ[X]) * c + 8).natDegree < 2 * n := by
      have hle := natDegree_add_le ((9 : ℤ[X]) * c) 8
      have h9 : ((9 : ℤ[X]) * c).natDegree ≤ n := hl 9
      simp at hle
      omega
    dsimp [b]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt (h3.symm ▸ hlt), h3]
  have hb0 : b ≠ 0 := by
    intro h
    simp [h, hn.ne'] at hb
  have hpb : (p * b).natDegree = n - 1 + 2 * n := by
    rw [natDegree_mul (P_ne_zero n hn) hb0, hp, hb]
  have hX : (X + 1 : ℤ[X]).natDegree = 1 := by
    exact natDegree_X_add_C (R := ℤ) 1
  have hX0 : (X + 1 : ℤ[X]) ≠ 0 := by
    intro e
    simp [e] at hX
  have hh : ((X + 1) * (p * b)).natDegree = 3 * n := by
    rw [natDegree_mul hX0 (mul_ne_zero (P_ne_zero n hn) hb0), hX, hpb]
    omega
  constructor
  · change (c ^ 3 + 2 * c ^ 2 - 2 * c - 6 + p * b).natDegree = 3 * n
    have hrem : (2 * c ^ 2 - 2 * c - 6 + p * b).natDegree < 3 * n := by
      have h2c : ((2 : ℤ[X]) * c).natDegree ≤ n := hl 2
      have hfirst := natDegree_sub_le (2 * c ^ 2) (2 * c)
      have hsecond := natDegree_sub_le (2 * c ^ 2 - 2 * c) (6 : ℤ[X])
      have hthird := natDegree_add_le (2 * c ^ 2 - 2 * c - 6) (p * b)
      simp at hsecond
      rw [hpb] at hthird
      omega
    rw [show c ^ 3 + 2 * c ^ 2 - 2 * c - 6 + p * b =
      c ^ 3 + (2 * c ^ 2 - 2 * c - 6 + p * b) by ring]
    have hc3 : (c ^ 3).natDegree = 3 * n := by rw [natDegree_pow, hc]
    rw [natDegree_add_eq_left_of_natDegree_lt (hc3.symm ▸ hrem), hc3]
  · change (-14 + (X + 1) * p * b).natDegree = 3 * n
    rw [mul_assoc, natDegree_add_eq_right_of_natDegree_lt, hh]
    simpa [hh] using show 0 < 3 * n by omega

private abbrev substSquare : ℤ[X] →+* ℤ[X] := compRingHom (X ^ 2)

private theorem substSquare_X : substSquare X = X ^ 2 := X_comp

private abbrev S := Polynomial.Chebyshev.S ℤ

private theorem S_step_two (i : ℤ) :
    S (i + 4) = (X ^ 2 - 2) * S (i + 2) - S i := by
  have hs (j : ℤ) : S (j + 1) = X * S j - S (j - 1) := Chebyshev.S_add_one ℤ j
  have h₄ := hs (i + 3)
  have h₃ := hs (i + 2)
  have h₂ := hs (i + 1)
  simp only [show ∀ j : ℤ, j + 3 + 1 = j + 4 by intro j; omega,
    show ∀ j : ℤ, j + 3 - 1 = j + 2 by intro j; omega,
    show ∀ j : ℤ, j + 2 + 1 = j + 3 by intro j; omega,
    show ∀ j : ℤ, j + 2 - 1 = j + 1 by intro j; omega,
    show ∀ j : ℤ, j + 1 + 1 = j + 2 by intro j; omega,
    add_sub_cancel_right] at h₄ h₃ h₂
  linear_combination h₄ + X * h₃ + h₂

private theorem W_comp (n : ℕ) :
    X * substSquare (W n) = -((-1 : ℤ[X]) ^ n * S (2 * (n : ℤ) - 1)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [W, Chebyshev.S_neg_one]
  | one => norm_num [W, Chebyshev.S_one]
  | more n ih₀ ih₁ =>
    rw [W_step, map_sub, map_mul, mul_sub, ← mul_left_comm, ih₁, ih₀]
    have ha : 2 * ((n + 2 : ℕ) : ℤ) - 1 = (2 * (n : ℤ) - 1) + 4 := by omega
    have hb : 2 * ((n + 1 : ℕ) : ℤ) - 1 = (2 * (n : ℤ) - 1) + 2 := by omega
    rw [ha, hb, S_step_two]
    rw [map_sub, map_ofNat]
    change _ = _
    simp only [coe_compRingHom_apply, X_comp, pow_succ]
    ring

private theorem C_comp (n : ℕ) :
    substSquare (C n) = (-1 : ℤ[X]) ^ n * S (2 * (n : ℤ)) := by
  apply mul_left_cancel₀ (X_ne_zero : (X : ℤ[X]) ≠ 0)
  rw [C, map_sub, mul_sub, W_comp, W_comp]
  have ha : 2 * ((n + 1 : ℕ) : ℤ) - 1 = 2 * (n : ℤ) + 1 := by omega
  have hs : S (2 * (n : ℤ) + 1) = X * S (2 * (n : ℤ)) - S (2 * (n : ℤ) - 1) :=
    Chebyshev.S_add_one ℤ (2 * (n : ℤ))
  rw [ha, hs, pow_succ]
  ring

private abbrev K := FractionRing ℤ[X]
private abbrev ι : ℤ[X] →+* K := algebraMap ℤ[X] K

private theorem x_ne_zero : ι X ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective ℤ[X] K).ne X_ne_zero

private theorem normalized_summand (k : ℕ) :
    ι (substSquare (-W k ^ 5)) = (-1 : K) ^ k *
      (ι (S (2 * (k : ℤ) - 1)) / ι X) ^ 5 := by
  have hw := congrArg ι (W_comp k)
  push_cast at hw
  have hw' : ι (substSquare (W k)) =
      -((-1 : K) ^ k * ι (S (2 * (k : ℤ) - 1))) / ι X :=
    (eq_div_iff x_ne_zero).mpr (by rw [mul_comm]; exact hw)
  rw [map_neg, map_pow, map_neg, map_pow, hw']
  rcases neg_one_pow_eq_or K k with hsign | hsign <;> rw [hsign] <;> ring

/-- Lang's fifth-power conjectures, expressed in the rational function field in x.
The witnesses H and h use the variable y, and the identities substitute y = x². -/
theorem lang_fifth_power (n : ℕ) (hn : 0 < n) :
    let x : FractionRing ℤ[X] := algebraMap ℤ[X] _ X
    let z := (-1) ^ n * algebraMap ℤ[X] _ (Chebyshev.S ℤ (2 * (n : ℤ)))
    let p := (1 - z) / x ^ 2
    let f := (x ^ 2 - 3) * (x ^ 4 - 5 * x ^ 2 + 5)
    let total := ∑ k ∈ range (n + 1),
      (-1) ^ k * (algebraMap ℤ[X] _ (Chebyshev.S ℤ (2 * (k : ℤ) - 1)) / x) ^ 5
    p ≠ 0 ∧ ∃ H h : ℤ[X],
      H.natDegree = 3 * n ∧ h.natDegree = 3 * n ∧ h.eval (-1) = -14 ∧
      algebraMap ℤ[X] _ (H.comp (X ^ 2)) = f * total / p ^ 2 ∧
      algebraMap ℤ[X] _ (h.comp (X ^ 2)) = f * total / p ^ 2 + 3 * z - 8 * z ^ 2 - 4 * z ^ 3 := by
  dsimp only
  have hz : ι (substSquare (C n)) = (-1 : K) ^ n * ι (S (2 * (n : ℤ))) := by
    rw [C_comp]
    push_cast
    rfl
  have hp : ι (substSquare (P n)) = (1 - (-1 : K) ^ n * ι (S (2 * (n : ℤ)))) / (ι X) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 x_ne_zero)).mpr
    have he := congrArg (ι.comp substSquare) (P_mul n)
    simp only [RingHom.comp_apply, map_sub, map_one, map_mul, substSquare_X, map_pow, hz] at he
    exact (mul_comm _ _).trans he.symm
  have hp_ne : ι (substSquare (P n)) ≠ 0 := by
    have hc : (P n).comp (X ^ 2) ≠ 0 :=
      by
        intro hzero
        -- A constant polynomial also survives composition.
        have hlead := leadingCoeff_comp (p := P n) (q := (X ^ 2 : ℤ[X])) (by simp [natDegree_pow])
        rw [hzero, leadingCoeff_zero] at hlead
        exact (P_ne_zero n hn) (by simpa using hlead.symm)
    rw [coe_compRingHom_apply]
    simpa only [map_zero] using (IsFractionRing.injective ℤ[X] K).ne hc
  rw [← hp]
  have hquot :
      ι (substSquare (H n)) = ((ι X)^2 - 3) * ((ι X)^4 - 5*(ι X)^2 + 5) *
        (∑ k ∈ range (n + 1), (-1 : K)^k * (ι (S (2 * (k : ℤ) - 1)) / ι X)^5) /
         ι (substSquare (P n)) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hp_ne)).mpr
    have he := congrArg (ι.comp substSquare) (quotient_identity n)
    simp only [RingHom.comp_apply, map_mul, map_pow, map_sum, normalized_summand] at he
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_sub, Chebyshev.S_neg_one,
      map_zero, zero_div, zero_pow (by decide : (5 : ℕ) ≠ 0), mul_zero, add_zero]
    have hf : ι (substSquare factor) =
        ((ι X) ^ 2 - 3) * ((ι X) ^ 4 - 5 * (ι X) ^ 2 + 5) := by
      simp only [factor, map_mul, map_sub, map_pow, map_ofNat, map_add, substSquare_X]
      ring
    rw [hf] at he
    simpa only [mul_comm (ι (substSquare (P n)) ^ 2)] using he
  refine ⟨hp_ne, H n, h n, (natDegrees n hn).1, (natDegrees n hn).2, ?_, hquot, ?_⟩
  · simp [h]
  · have he := congrArg (ι.comp substSquare) (h_eq n)
    simp only [RingHom.comp_apply, map_add, map_sub, map_mul, map_pow, map_ofNat, hz, hquot] at he
    exact he

end
end D5.S3.Arith.Recurrence.ChebyshevLang
