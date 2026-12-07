/- GID: D5/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergFiveRowGaussian
   mirror-E: none(waiver:polynomial-coefficient-inequality)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.PrellbergSevenPart]
   utility: none
   digest: Centered Gaussian interval decompositions in heights two, three, and five. -/

import D5.S3.Combinatorics.Compositions.PrellbergSevenPart
import D5.S3.Combinatorics.GaussianQuotient.OkadaPreMergedNonPalindromic
import Mathlib.RingTheory.Localization.FractionRing

/-! Fixed-height Gaussian recurrences checked by clearing the product denominators. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergFiveRowGaussian

open PrellbergFourPart (series series_mul_step)
open CylindricPartition.LiUncuDefs (gauss)
open GaussianQuotient.OkadaPreMergedNonPalindromic (factorial_identity qFactorial)
open Polynomial

private noncomputable abbrev step (d : ℕ) : ℤ[X] := X ^ d - 1

private theorem step_ne_zero {d : ℕ} (hd : d ≠ 0) : step d ≠ 0 :=
  (monic_X_pow_sub_one hd : (step d).Monic).ne_zero

/-- The width form of `factorial_identity`, with the denominator cleared. -/
theorem gauss_width_product (a b : ℕ) :
    gauss (a + b) b * (∏ j ∈ Finset.range b, ((X : ℤ[X]) ^ (j + 1) - 1)) =
      ∏ j ∈ Finset.range b, ((X : ℤ[X]) ^ (a + j + 1) - 1) := by
  have h := factorial_identity (a + b) b (Nat.le_add_left b a)
  have hsplit : qFactorial (a + b) =
      qFactorial a * ∏ j ∈ Finset.range b, (1 - (X : ℤ[X]) ^ (a + j + 1)) :=
    Finset.prod_range_add (fun j => 1 - (X : ℤ[X]) ^ (j + 1)) a b
  rw [Nat.add_sub_cancel, hsplit, mul_comm (qFactorial a)] at h
  have hcoeff : (qFactorial a).coeff 0 = 1 := by
    simp [qFactorial, coeff_zero_prod, coeff_sub, coeff_X_pow]
  have hne : qFactorial a ≠ 0 := by
    intro hzero
    simpa [hzero] using hcoeff
  have hwidth := mul_right_cancel₀ hne h
  change gauss (a + b) b * (∏ j ∈ Finset.range b, (1 - (X : ℤ[X]) ^ (j + 1))) =
    ∏ j ∈ Finset.range b, (1 - (X : ℤ[X]) ^ (a + j + 1)) at hwidth
  have hsign (d : ℕ) : (X : ℤ[X]) ^ d - 1 = -(1 - X ^ d) := (neg_sub _ _).symm
  simp only [hsign, Finset.prod_neg, Finset.card_range]
  rw [mul_left_comm, hwidth]

private theorem gauss_two_decomposition (u : ℕ) :
    gauss (u + 4) 2 =
      series (u * 2 + 5) 1 + X ^ 2 * gauss (u + 2) 2 := by
  let f : ℤ[X] →+* FractionRing ℤ[X] := algebraMap _ _
  have hf : Function.Injective f := IsFractionRing.injective ℤ[X] (FractionRing ℤ[X])
  let x := f X
  let S (i : ℕ) := x ^ i - 1
  have hS {i : ℕ} (hi : i ≠ 0) : S i ≠ 0 := by
    have hh : S i = f (step i) := by simp [S, x, step]
    rw [hh]
    exact fun h => step_ne_zero hi (hf (h.trans f.map_zero.symm))
  have s (r : ℕ) : f (series r 1) = S r / S 1 := by
    apply (eq_div_iff (hS (by decide))).2
    have h := congrArg f (series_mul_step r 1)
    simpa only [S, x, map_one, map_mul, map_sub, map_pow, Nat.mul_one] using h
  have g (a b : ℕ) :
      f (gauss (a + b) b) =
        (∏ j ∈ Finset.range b, S (a + j + 1)) / (∏ j ∈ Finset.range b, S (j + 1)) := by
    apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => hS (by omega)))).2
    have h := congrArg f (gauss_width_product a b)
    simpa only [S, x, step, map_mul, map_prod, map_sub, map_pow, map_one] using h
  apply hf
  simp only [map_add, map_mul, map_pow, ← show x = f X from rfl, s]
  rw [g u 2, show u + 4 = (u + 2) + 2 by omega, g]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num only
  dsimp only [S]
  simp only [Nat.add_assoc, pow_add, pow_mul]
  have h1 : x ^ 1 - 1 ≠ 0 := hS (by decide)
  have h2 : x ^ 2 - 1 ≠ 0 := hS (by decide)
  have h3 : x ^ 3 - 1 ≠ 0 := hS (by decide)
  have h4 : x ^ 4 - 1 ≠ 0 := hS (by decide)
  have h5 : x ^ 5 - 1 ≠ 0 := hS (by decide)
  have hx : x - 1 ≠ 0 := by simpa only [pow_one] using h1
  field_simp [h1, h2, h3, h4, h5, hx]
  ring
private theorem gauss_three_decomposition (u : ℕ) :
    gauss (u + 7) 3 =
      series (u * 3 + 13) 1 +
      X ^ 2 * series (u + 3) 1 * series (u * 2 + 7) 1 +
      X ^ 6 * gauss (u + 3) 3 := by
  let f : ℤ[X] →+* FractionRing ℤ[X] := algebraMap _ _
  have hf : Function.Injective f := IsFractionRing.injective ℤ[X] (FractionRing ℤ[X])
  let x := f X
  let S (i : ℕ) := x ^ i - 1
  have hS {i : ℕ} (hi : i ≠ 0) : S i ≠ 0 := by
    have hh : S i = f (step i) := by simp [S, x, step]
    rw [hh]
    exact fun h => step_ne_zero hi (hf (h.trans f.map_zero.symm))
  have s (r : ℕ) : f (series r 1) = S r / S 1 := by
    apply (eq_div_iff (hS (by decide))).2
    have h := congrArg f (series_mul_step r 1)
    simpa only [S, x, map_one, map_mul, map_sub, map_pow, Nat.mul_one] using h
  have g (a b : ℕ) :
      f (gauss (a + b) b) =
        (∏ j ∈ Finset.range b, S (a + j + 1)) / (∏ j ∈ Finset.range b, S (j + 1)) := by
    apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => hS (by omega)))).2
    have h := congrArg f (gauss_width_product a b)
    simpa only [S, x, step, map_mul, map_prod, map_sub, map_pow, map_one] using h
  apply hf
  simp only [map_add, map_mul, map_pow, ← show x = f X from rfl, s]
  rw [g u 3, show u + 7 = (u + 4) + 3 by omega, g]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num only
  dsimp only [S]
  simp only [Nat.add_assoc, pow_add, pow_mul]
  have h1 : x ^ 1 - 1 ≠ 0 := hS (by decide)
  have h2 : x ^ 2 - 1 ≠ 0 := hS (by decide)
  have h3 : x ^ 3 - 1 ≠ 0 := hS (by decide)
  have h4 : x ^ 4 - 1 ≠ 0 := hS (by decide)
  have h5 : x ^ 5 - 1 ≠ 0 := hS (by decide)
  have hx : x - 1 ≠ 0 := by simpa only [pow_one] using h1
  field_simp [h1, h2, h3, h4, h5, hx]
  ring
private theorem gauss_five_decomposition (u : ℕ) :
    gauss (u + 13) 5 =
      series (u * 5 + 41) 1 +
      X ^ 2 * series (u + 7) 1 * series (u * 4 + 31) 1 +
      X ^ 4 * series (u * 2 + 13) 1 * series (u * 3 + 21) 1 +
      X ^ 6 * gauss (u + 6) 2 * series (u * 3 + 21) 1 +
      X ^ 8 * series (u + 5) 1 * gauss (u * 2 + 12) 2 +
      X ^ 12 * gauss (u + 5) 3 * series (u * 2 + 11) 1 +
      X ^ 20 * gauss (u + 5) 5 := by
  let f : ℤ[X] →+* FractionRing ℤ[X] := algebraMap _ _
  have hf : Function.Injective f := IsFractionRing.injective ℤ[X] (FractionRing ℤ[X])
  let x := f X
  let S (i : ℕ) := x ^ i - 1
  have hS {i : ℕ} (hi : i ≠ 0) : S i ≠ 0 := by
    have hh : S i = f (step i) := by simp [S, x, step]
    rw [hh]
    exact fun h => step_ne_zero hi (hf (h.trans f.map_zero.symm))
  have s (r : ℕ) : f (series r 1) = S r / S 1 := by
    apply (eq_div_iff (hS (by decide))).2
    have h := congrArg f (series_mul_step r 1)
    simpa only [S, x, map_one, map_mul, map_sub, map_pow, Nat.mul_one] using h
  have g (a b : ℕ) :
      f (gauss (a + b) b) =
        (∏ j ∈ Finset.range b, S (a + j + 1)) / (∏ j ∈ Finset.range b, S (j + 1)) := by
    apply (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => hS (by omega)))).2
    have h := congrArg f (gauss_width_product a b)
    simpa only [S, x, step, map_mul, map_prod, map_sub, map_pow, map_one] using h
  apply hf
  simp only [map_add, map_mul, map_pow, ← show x = f X from rfl, s]
  rw [g u 5]
  simp only [
    show u + 13 = (u + 8) + 5 by omega, show u + 6 = (u + 4) + 2 by omega,
    show u * 2 + 12 = (u * 2 + 10) + 2 by omega,
    show u + 5 = (u + 2) + 3 by omega, g]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num only
  dsimp only [S]
  simp only [Nat.add_assoc, pow_add, pow_mul]
  have h1 : x ^ 1 - 1 ≠ 0 := hS (by decide)
  have h2 : x ^ 2 - 1 ≠ 0 := hS (by decide)
  have h3 : x ^ 3 - 1 ≠ 0 := hS (by decide)
  have h4 : x ^ 4 - 1 ≠ 0 := hS (by decide)
  have h5 : x ^ 5 - 1 ≠ 0 := hS (by decide)
  have hx : x - 1 ≠ 0 := by simpa only [pow_one] using h1
  field_simp [h1, h2, h3, h4, h5, hx]
  ring
private inductive Centered : ℕ → ℤ[X] → Prop where
  | zero (d : ℕ) : Centered d 0
  | interval (s d : ℕ) : Centered (2 * s + d) (X ^ s * series (d + 1) 1)
  | add {d : ℕ} {P Q : ℤ[X]} : Centered d P → Centered d Q → Centered d (P + Q)

private theorem centered_series (d : ℕ) : Centered d (series (d + 1) 1) := by
  simpa only [Nat.mul_zero, Nat.zero_add, pow_zero, one_mul] using Centered.interval 0 d

private theorem Centered.shift {d : ℕ} {P : ℤ[X]} (h : Centered d P) (r : ℕ) :
    Centered (2 * r + d) (X ^ r * P) := by
  induction h with
  | zero d => rw [mul_zero]; exact .zero _
  | @interval s d =>
    rw [← mul_assoc, ← pow_add, show 2 * r + (2 * s + d) = 2 * (r + s) + d by omega]
    exact .interval _ _
  | add _ _ hp hq => rw [mul_add]; exact .add hp hq

private theorem series_one_step (r : ℕ) : series r 1 * (X - 1) = (X : ℤ[X]) ^ r - 1 := by
  simpa only [pow_one, Nat.mul_one] using series_mul_step r 1

private theorem series_product_decomposition (d e : ℕ) :
    series (d + 1) 1 * series (e + 1) 1 =
      series (d + e + 1) 1 + X * (series d 1 * series e 1) := by
  have hX : (X : ℤ[X]) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using X_ne_C (1 : ℤ))
  apply mul_right_cancel₀ (mul_ne_zero hX hX)
  let v : ℤ[X] := X - 1
  calc
    _ = (series (d + 1) 1 * v) * (series (e + 1) 1 * v) := by dsimp only [v]; ac_rfl
    _ = (X ^ (d + 1) - 1) * (X ^ (e + 1) - 1) := by
      dsimp only [v]
      rw [series_one_step, series_one_step]
    _ = (X ^ (d + e + 1) - 1) * v + X * ((X ^ d - 1) * (X ^ e - 1)) := by
      dsimp only [v]
      simp only [pow_succ, pow_add]
      ring
    _ = (series (d + e + 1) 1 * v) * v + X * ((series d 1 * v) * (series e 1 * v)) := by
      dsimp only [v]
      rw [series_one_step, series_one_step, series_one_step]
    _ = _ := by
      rw [add_mul]
      dsimp only [v]
      ac_rfl

private theorem centered_series_product (d e : ℕ) :
    Centered (d + e) (series (d + 1) 1 * series (e + 1) 1) := by
  induction d generalizing e with
  | zero => simpa [series, Nat.zero_add] using centered_series e
  | succ d ih =>
    cases e with
    | zero => simpa [series, Nat.add_zero] using centered_series (d + 1)
    | succ e =>
      rw [series_product_decomposition]
      apply Centered.add (centered_series _)
      simpa only [pow_one, show 2 * (1 : ℕ) + (d + e) = d + 1 + (e + 1) by omega] using
        (ih e).shift 1

private theorem Centered.mul {d e : ℕ} {P Q : ℤ[X]}
    (hP : Centered d P) (hQ : Centered e Q) : Centered (d + e) (P * Q) := by
  induction hP with
  | zero d => rw [zero_mul]; exact .zero _
  | add _ _ hp hq => rw [add_mul]; exact .add hp hq
  | interval s d =>
    induction hQ with
    | zero e => rw [mul_zero]; exact .zero _
    | add _ _ hp hq => rw [mul_add]; exact .add hp hq
    | interval r e =>
      have he : ((X : ℤ[X]) ^ s * series (d + 1) 1) * (X ^ r * series (e + 1) 1) =
          X ^ (s + r) * (series (d + 1) 1 * series (e + 1) 1) := by rw [pow_add]; ac_rfl
      rw [he, show 2 * s + d + (2 * r + e) = 2 * (s + r) + (d + e) by omega]
      exact (centered_series_product d e).shift (s + r)

private theorem Centered.first_difference {d : ℕ} {P : ℤ[X]}
    (h : Centered d P) {t : ℕ} (ht : 2 * t ≤ d) : 0 ≤ (P * (1 - X)).coeff t := by
  induction h with
  | zero => simp
  | add _ _ hp hq =>
    rw [add_mul, coeff_add]
    exact add_nonneg (hp ht) (hq ht)
  | interval s d =>
    have hs : series (d + 1) 1 * (1 - X) = 1 - X ^ (d + 1) := by
      linear_combination -series_one_step (d + 1)
    rw [mul_assoc, hs, mul_sub, mul_one, ← pow_add, coeff_sub, coeff_X_pow, coeff_X_pow,
      ite_eq_right (by omega : t ≠ s + (d + 1)), sub_zero]
    split <;> decide


private noncomputable def intervalSum (d : ℕ) (starts : List ℕ) : ℤ[X] :=
  starts.foldr (fun s rest => X ^ s * series (d - 2 * s + 1) 1 + rest) 0

private theorem centered_of_starts (d : ℕ) (starts : List ℕ)
    (h : ∀ s ∈ starts, 2 * s ≤ d) : Centered d (intervalSum d starts) := by
  induction starts with
  | nil => exact .zero _
  | cons s rest ih =>
    have hs := h s (List.mem_cons_self)
    have hc := Centered.interval s (d - 2 * s)
    rw [Nat.add_sub_of_le hs] at hc
    exact .add hc (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

private theorem centered_gauss_of_starts (a b : ℕ) (starts : List ℕ)
    (hs : ∀ s ∈ starts, 2 * s ≤ b * a)
    (h : gauss (a + b) b = intervalSum (b * a) starts) :
    Centered (b * a) (gauss (a + b) b) := h.symm ▸ centered_of_starts _ _ hs

private theorem centered_small_two (a : ℕ) (ha : a < 2) :
    Centered (2 * a) (gauss (a + 2) 2) := by
  interval_cases a
  all_goals first
    | refine centered_gauss_of_starts 0 2 [0] (by decide) ?_
    | refine centered_gauss_of_starts 1 2 [0] (by decide) ?_
  all_goals
    apply mul_right_cancel₀
      (Finset.prod_ne_zero_iff.mpr (fun j _ => step_ne_zero (by omega : j + 1 ≠ 0)) :
        (∏ j ∈ Finset.range 2, step (j + 1)) ≠ 0)
    rw [gauss_width_product]
    simp only [intervalSum, List.foldr_cons, List.foldr_nil, series, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.mul_one, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, step]
    norm_num only
    ring

private theorem centered_small_three (a : ℕ) (ha : a < 4) :
    Centered (3 * a) (gauss (a + 3) 3) := by
  interval_cases a
  all_goals first
    | refine centered_gauss_of_starts 0 3 [0] (by decide) ?_
    | refine centered_gauss_of_starts 1 3 [0] (by decide) ?_
    | refine centered_gauss_of_starts 2 3 [0, 2] (by decide) ?_
    | refine centered_gauss_of_starts 3 3 [0, 2, 3] (by decide) ?_
  all_goals
    apply mul_right_cancel₀
      (Finset.prod_ne_zero_iff.mpr (fun j _ => step_ne_zero (by omega : j + 1 ≠ 0)) :
        (∏ j ∈ Finset.range 3, step (j + 1)) ≠ 0)
    rw [gauss_width_product]
    simp only [intervalSum, List.foldr_cons, List.foldr_nil, series, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.mul_one, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, step]
    norm_num only
    ring

private theorem centered_small_five (a : ℕ) (ha : a < 8) :
    Centered (5 * a) (gauss (a + 5) 5) := by
  interval_cases a
  all_goals first
    | refine centered_gauss_of_starts 0 5 [0] (by decide) ?_
    | refine centered_gauss_of_starts 1 5 [0] (by decide) ?_
    | refine centered_gauss_of_starts 2 5 [0, 2, 4] (by decide) ?_
    | refine centered_gauss_of_starts 3 5 [0, 2, 3, 4, 5, 6] (by decide) ?_
    | refine centered_gauss_of_starts 4 5 [0, 2, 3, 4, 4, 5, 6, 6, 7, 8, 8, 10] (by decide) ?_
    | refine centered_gauss_of_starts 5 5
        [0, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 9, 9, 10, 10, 11, 12] (by decide) ?_
    | refine centered_gauss_of_starts 6 5
        [0, 2, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 8, 8, 8, 8,
          9, 9, 9, 10, 10, 10, 10, 11, 11, 12, 12, 12, 12, 13, 14, 14] (by decide) ?_
    | refine centered_gauss_of_starts 7 5
        [0, 2, 3, 4, 4, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10,
          10, 10, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 14, 14, 15, 15, 15, 16, 16, 17] (by decide) ?_
  all_goals
    apply mul_right_cancel₀
      (Finset.prod_ne_zero_iff.mpr (fun j _ => step_ne_zero (by omega : j + 1 ≠ 0)) :
        (∏ j ∈ Finset.range 5, step (j + 1)) ≠ 0)
    rw [gauss_width_product]
    simp only [intervalSum, List.foldr_cons, List.foldr_nil, series, Fin.sum_univ_succ,
      Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.mul_one, Finset.prod_range_succ,
      Finset.prod_range_zero, one_mul, step]
    norm_num only
    ring

private theorem centered_series_of_length {r d : ℕ} (h : r = d + 1) :
    Centered d (series r 1) := h.symm ▸ centered_series d

private theorem Centered.shift_to {d D : ℕ} {P : ℤ[X]} (h : Centered d P)
    (r : ℕ) (hr : 2 * r + d = D) : Centered D (X ^ r * P) := hr ▸ h.shift r

private theorem gauss_two_centered (a : ℕ) : Centered (2 * a) (gauss (a + 2) 2) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < 2
    · exact centered_small_two a ha
    obtain ⟨u, rfl⟩ : ∃ u, a = u + 2 := ⟨a - 2, by omega⟩
    rw [show u + 2 + 2 = u + 4 by omega, gauss_two_decomposition]
    exact .add (centered_series_of_length (by omega)) ((ih u (by omega)).shift_to 2 (by omega))

private theorem gauss_three_centered (a : ℕ) : Centered (3 * a) (gauss (a + 3) 3) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < 4
    · exact centered_small_three a ha
    obtain ⟨u, rfl⟩ : ∃ u, a = u + 4 := ⟨a - 4, by omega⟩
    rw [show u + 4 + 3 = u + 7 by omega, gauss_three_decomposition, mul_assoc (X ^ 2)]
    have h₁ : Centered (u + 2) (series (u + 3) 1) := centered_series_of_length (by omega)
    have h₂ : Centered (u * 2 + 6) (series (u * 2 + 7) 1) := centered_series_of_length (by omega)
    exact .add (.add (centered_series_of_length (by omega)) ((h₁.mul h₂).shift_to 2 (by omega)))
      ((ih u (by omega)).shift_to 6 (by omega))

private theorem gauss_five_centered (a : ℕ) : Centered (5 * a) (gauss (a + 5) 5) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : a < 8
    · exact centered_small_five a ha
    obtain ⟨u, rfl⟩ : ∃ u, a = u + 8 := ⟨a - 8, by omega⟩
    rw [show u + 8 + 5 = u + 13 by omega, gauss_five_decomposition,
      mul_assoc (X ^ 2), mul_assoc (X ^ 4), mul_assoc (X ^ 6),
      mul_assoc (X ^ 8), mul_assoc (X ^ 12)]
    have hs₁ : Centered (u + 6) (series (u + 7) 1) := centered_series_of_length (by omega)
    have hs₂ : Centered (u * 4 + 30) (series (u * 4 + 31) 1) := centered_series_of_length (by omega)
    have hs₃ : Centered (u * 2 + 12) (series (u * 2 + 13) 1) := centered_series_of_length (by omega)
    have hs₄ : Centered (u * 3 + 20) (series (u * 3 + 21) 1) := centered_series_of_length (by omega)
    have hs₅ : Centered (u + 4) (series (u + 5) 1) := centered_series_of_length (by omega)
    have hs₆ : Centered (u * 2 + 10) (series (u * 2 + 11) 1) := centered_series_of_length (by omega)
    have hg₁ : Centered (2 * (u + 4)) (gauss (u + 6) 2) := gauss_two_centered (u + 4)
    have hg₂ : Centered (2 * (u * 2 + 10)) (gauss (u * 2 + 12) 2) := gauss_two_centered (u * 2 + 10)
    have hg₃ : Centered (3 * (u + 2)) (gauss (u + 5) 3) := gauss_three_centered (u + 2)
    apply Centered.add _ ((ih u (by omega)).shift_to 20 (by omega))
    apply Centered.add _ ((hg₃.mul hs₆).shift_to 12 (by omega))
    apply Centered.add _ ((hs₅.mul hg₂).shift_to 8 (by omega))
    apply Centered.add _ ((hg₁.mul hs₄).shift_to 6 (by omega))
    apply Centered.add _ ((hs₃.mul hs₄).shift_to 4 (by omega))
    exact .add (centered_series_of_length (by omega)) ((hs₁.mul hs₂).shift_to 2 (by omega))

/-- Gaussian polynomials for five-row rectangles have nonnegative first differences
through the lower half of their ranks. -/
theorem gauss_five_first_differences (a t : ℕ) (ht : 2 * t ≤ 5 * a) :
    0 ≤ (gauss (a + 5) 5 * (1 - X)).coeff t :=
  (gauss_five_centered a).first_difference ht

#print axioms gauss_five_first_differences

end D5.S3.Combinatorics.Compositions.PrellbergFiveRowGaussian
