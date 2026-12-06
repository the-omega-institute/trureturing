/- GID: D5/S1/Recurrence/PerrinEvenSquare
   generality: I
   mirror-B: D5/B/S1/Recurrence/PerrinEvenSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Even-index Perrin numbers exclude squares of every integer base at least two. -/

import D5.S1.Recurrence.PerrinTrace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! All-base square exclusion at even Perrin indices, issue #40516. -/

namespace D5.S1.Recurrence.PerrinEvenSquare

set_option autoImplicit false
set_option relaxedAutoImplicit false

open PerrinTrace

open Complex
open scoped ComplexConjugate

private theorem real_root :
    ∃ a : ℝ, 5 / 4 < a ∧ a < 4 / 3 ∧ a ^ 3 = a + 1 := by
  let f (x : ℝ) := x ^ 3 - x - 1
  have hc : Continuous f :=
    ((continuous_id.pow 3).sub continuous_id).sub continuous_const
  have hz : (0 : ℝ) ∈ Set.Icc (f (5 / 4)) (f (4 / 3)) := by norm_num [f]
  obtain ⟨a, ha, he⟩ :=
    intermediate_value_Icc (by norm_num : (5 / 4 : ℝ) ≤ 4 / 3) hc.continuousOn hz
  have hne₁ : a ≠ 5 / 4 := by
    intro h
    rw [h] at he
    norm_num [f] at he
  have hne₂ : a ≠ 4 / 3 := by
    intro h
    rw [h] at he
    norm_num [f] at he
  refine ⟨a, lt_of_le_of_ne ha.1 (Ne.symm hne₁), lt_of_le_of_ne ha.2 hne₂, ?_⟩
  dsimp [f] at he
  linarith

private theorem inverse_of_cubic {a : ℂ} (ha : a ≠ 0) (hc : a ^ 3 = a + 1) :
    a⁻¹ = a ^ 2 - 1 := by
  rw [inv_eq_one_div, eq_comm]
  apply (eq_div_iff ha).2
  linear_combination hc

private theorem conjugate_roots :
    ∃ (a : ℝ) (b : ℂ), 5 / 4 < a ∧
      (a : ℂ) ^ 3 = (a : ℂ) + 1 ∧ b ^ 3 = b + 1 ∧ (conj b) ^ 3 = conj b + 1 ∧
      b + conj b = -(a : ℂ) ∧ b * conj b = (a : ℂ)⁻¹ ∧ ‖b‖ ^ 2 = a⁻¹ := by
  obtain ⟨a, ha, ha', hcube⟩ := real_root
  have ha0 : 0 < a := by linarith
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0.ne'
  have hcubeC : (a : ℂ) ^ 3 = (a : ℂ) + 1 := by exact_mod_cast hcube
  let x : ℝ := -a / 2
  let y : ℝ := √(a⁻¹ - x ^ 2)
  let b : ℂ := ⟨x, y⟩
  have hy : y ^ 2 = a⁻¹ - x ^ 2 := by
    apply Real.sq_sqrt
    rw [sub_nonneg, inv_eq_one_div, le_div_iff₀ ha0]
    dsimp [x]
    nlinarith [hcube]
  have hn : ‖b‖ ^ 2 = a⁻¹ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change x * x + y * y = a⁻¹
    nlinarith [hy]
  have hsum : b + conj b = -(a : ℂ) := by
    apply Complex.ext <;> simp [b, x]
  have hprod : b * conj b = (a : ℂ)⁻¹ := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, hn, Complex.ofReal_inv]
  have hdiv := inverse_of_cubic haC hcubeC
  have hbquad : b ^ 2 + (a : ℂ) * b + (a : ℂ)⁻¹ = 0 := by
    calc
      _ = b * (b + conj b + (a : ℂ)) := by rw [← hprod]; ring
      _ = 0 := by rw [hsum, neg_add_cancel, mul_zero]
  have hb : b ^ 3 = b + 1 := by
    have haInv : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ haC
    linear_combination (b - (a : ℂ)) * hbquad - b * hdiv + haInv
  have hconj : (conj b) ^ 3 = conj b + 1 := by
    simpa only [map_pow, map_add, map_one] using congrArg conj hb
  exact ⟨a, b, ha, hcubeC, hb, hconj, hsum, hprod, hn⟩

/-- Agreement on the seeds determines any solution on the entire bilateral domain. -/
private theorem bilateral_eq {A : Type} [AddGroup A] {f g : ℤ → A}
    (hf : ∀ n, f (n + 3) = f (n + 1) + f n)
    (hg : ∀ n, g (n + 3) = g (n + 1) + g n)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (n : ℤ) : f n = g n := by
  have step : ∀ i : ℤ, f i = g i ∧ f (i + 1) = g (i + 1) ∧ f (i + 2) = g (i + 2) := by
    intro i
    induction i using Int.induction_on with
    | zero => exact ⟨h0, h1, h2⟩
    | succ i ih =>
      refine ⟨ih.2.1, ?_, ?_⟩
      · simpa only [show (i : ℤ) + 1 + 1 = (i : ℤ) + 2 by omega] using ih.2.2
      · rw [show (i : ℤ) + 1 + 2 = (i : ℤ) + 3 by omega, hf, hg, ih.1, ih.2.1]
    | pred i ih =>
      obtain ⟨hi, hi1, hi2⟩ := ih
      have hnext : - (i : ℤ) - 1 + 1 = - (i : ℤ) := by omega
      have hnext₂ : - (i : ℤ) - 1 + 2 = - (i : ℤ) + 1 := by omega
      have hnext₃ : - (i : ℤ) - 1 + 3 = - (i : ℤ) + 2 := by omega
      have hF := hf (-(i : ℤ) - 1)
      have hG := hg (-(i : ℤ) - 1)
      rw [hnext, hnext₃, hi, hi2] at hF
      rw [hnext, hnext₃] at hG
      exact ⟨add_left_cancel (hF.symm.trans hG), by simpa only [hnext] using hi,
        by simpa only [hnext₂] using hi1⟩
  exact (step n).1

private theorem root_power_recurrence {r : ℂ} (hr : r ≠ 0) (hc : r ^ 3 = r + 1) (n : ℤ) :
    r ^ (n + 3) = r ^ (n + 1) + r ^ n := by
  rw [zpow_add₀ hr, zpow_add₀ hr, zpow_ofNat, zpow_one, hc, mul_add, mul_one]

private theorem power_sum {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ha₃ : a ^ 3 = a + 1) (hb₃ : b ^ 3 = b + 1) (hc₃ : c ^ 3 = c + 1)
    (hsum : b + c = -a) (hprod : b * c = a ^ 2 - 1) (n : ℤ) :
    (signedPerrin n : ℂ) = a ^ n + b ^ n + c ^ n := by
  apply bilateral_eq (f := fun i => (signedPerrin i : ℂ))
    (g := fun i => a ^ i + b ^ i + c ^ i) _ _ _ _ _ n
  · intro i
    rw [signedPerrin_recurrence, Int.cast_add]
  · intro i
    rw [root_power_recurrence ha ha₃, root_power_recurrence hb hb₃,
      root_power_recurrence hc hc₃]
    abel
  · have hseed : signedPerrin 0 = 3 := signedPerrin_nat 0
    simp [hseed]
    norm_num
  · have hseed : signedPerrin 1 = 0 := signedPerrin_nat 1
    simp [hseed, add_assoc, hsum]
  · have hseed : signedPerrin 2 = 2 := signedPerrin_nat 2
    simp only [hseed, Int.cast_ofNat, zpow_ofNat]
    have hsq : (b + c) ^ 2 = a ^ 2 := by rw [hsum, neg_sq]
    calc
      (2 : ℂ) = a ^ 2 + (b + c) ^ 2 - 2 * (b * c) := by rw [hsq, hprod]; ring
      _ = a ^ 2 + b ^ 2 + c ^ 2 := by ring

/-- Adegoke's signed Perrin doubling identity, in the form used for square exclusion. -/
private theorem signed_doubling {a b c : ℂ} (habc : a * b * c = 1)
    (hsum : ∀ n : ℤ, (signedPerrin n : ℂ) = a ^ n + b ^ n + c ^ n) (m : ℤ) :
    signedPerrin m ^ 2 - signedPerrin (2 * m) = 2 * signedPerrin (-m) := by
  have pair {x y : ℂ} (hxy : x * y = 1) : x ^ m = y ^ (-m) := by
    have hy : y ≠ 0 := by intro hy; simp [hy] at hxy
    have hx : x = y⁻¹ := by
      simpa only [one_div] using (eq_div_iff hy).2 hxy
    rw [hx, inv_zpow, zpow_neg]
  have hab : (a * b) ^ m = c ^ (-m) := pair habc
  have hac : (a * c) ^ m = b ^ (-m) := pair (by rwa [mul_right_comm])
  have hbc : (b * c) ^ m = a ^ (-m) := pair (by rwa [mul_comm, ← mul_assoc])
  rw [mul_zpow] at hab hac hbc
  apply Int.cast_injective (α := ℂ)
  push_cast
  simp only [hsum]
  rw [show (2 * m : ℤ) = m * 2 by ring]
  simp only [zpow_mul, zpow_ofNat]
  calc
    _ = 2 * (b ^ m * c ^ m + a ^ m * c ^ m + a ^ m * b ^ m) := by ring
    _ = _ := by rw [hab, hac, hbc]

private theorem abs_error {a : ℝ} {b : ℂ}
    (hsum : ∀ n : ℤ, (signedPerrin n : ℂ) = (a : ℂ) ^ n + b ^ n + (conj b) ^ n)
    (k : ℕ) : |(signedPerrin k : ℝ) - a ^ k| ≤ 2 * ‖b‖ ^ k := by
  have hz : (((signedPerrin k : ℝ) - a ^ k : ℝ) : ℂ) = b ^ k + (conj b) ^ k := by
    push_cast
    rw [hsum]
    simp only [zpow_natCast]
    ring
  calc
    _ = ‖(((signedPerrin k : ℝ) - a ^ k : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖b ^ k‖ + ‖(conj b) ^ k‖ := hz ▸ norm_add_le _ _
    _ = _ := by rw [norm_pow, norm_pow, Complex.norm_conj, two_mul]

private theorem integer_rounding {r z : ℤ} {T u : ℝ}
    (hT : 5 < T) (hu : 0 ≤ u) (hu2 : u ^ 2 = T⁻¹)
    (hr : |(r : ℝ) - T| ≤ 2 * u) (hz : |(z : ℝ) ^ 2 - T ^ 2| ≤ 2 * u ^ 2)
    (hz0 : 0 ≤ z) : z = r := by
  have hT0 : 0 < T := by linarith
  have hInv : T⁻¹ < (1 / 5 : ℝ) := by
    rw [inv_eq_one_div]
    exact (div_lt_iff₀ hT0).2 (by linarith)
  have hr' : |(r : ℝ) - T| < 9 / 10 := by
    have hb : u < 9 / 20 := (sq_lt_sq₀ hu (by norm_num)).1 (by nlinarith)
    linarith
  have hzp : (5 : ℝ) < (z : ℝ) + T := by
    have : (0 : ℝ) ≤ z := by exact_mod_cast hz0
    linarith
  have hm : |(z : ℝ) - T| * ((z : ℝ) + T) ≤ 2 * T⁻¹ := by
    rw [← abs_of_pos (show 0 < (z : ℝ) + T by linarith), ← abs_mul,
      show ((z : ℝ) - T) * ((z : ℝ) + T) = (z : ℝ) ^ 2 - T ^ 2 by ring, ← hu2]
    exact hz
  have hz' : |(z : ℝ) - T| < 1 / 10 := by
    apply lt_of_mul_lt_mul_right (a := (z : ℝ) + T) _ (by linarith)
    linarith
  have hnear : |((z - r : ℤ) : ℝ)| < 1 := calc
    _ = |((z : ℝ) - T) + (T - (r : ℝ))| := by push_cast; ring_nf
    _ ≤ |(z : ℝ) - T| + |T - (r : ℝ)| := abs_add_le ..
    _ < 1 := by rw [abs_sub_comm T]; linarith
  have hsmall : |z - r| < (1 : ℤ) := by exact_mod_cast hnear
  obtain ⟨_, _⟩ := abs_lt.mp hsmall
  omega

/-- For every natural `m`, the Perrin term at `2 * m` is no integer square with base at least 2. -/
theorem perrin_even_ne_square (m : ℕ) (z : ℤ) (hz : 2 ≤ z) :
    perrin (2 * m) ≠ z ^ 2 := by
  by_cases hm : m < 6
  · have hbound : ∀ m : Fin 6, perrin (2 * m.val) ≤ 17 := by decide
    intro h
    have hz4 : z ≤ 4 := by
      have hs := hbound ⟨m, hm⟩
      change perrin (2 * m) ≤ 17 at hs
      rw [h] at hs
      by_contra! hn
      have : 5 ≤ z := by omega
      nlinarith [mul_nonneg (show 0 ≤ z - 5 by omega) (show 0 ≤ z + 5 by omega)]
    have hcheck : ∀ (m : Fin 6) (i : Fin 3),
        perrin (2 * m.val) ≠ ((i.val : ℤ) + 2) ^ 2 := by decide
    let i : Fin 3 := ⟨(z - 2).toNat, by omega⟩
    have hz' : (i.val : ℤ) + 2 = z := by
      change ((z - 2).toNat : ℤ) + 2 = z
      omega
    exact hcheck ⟨m, hm⟩ i (by simpa only [hz'] using h)
  obtain ⟨a, b, ha, ha₃, hb₃, hc₃, hab, hprod, hnorm⟩ := conjugate_roots
  have ha0 : a ≠ 0 := ne_of_gt (by linarith)
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0
  have hbc : b * conj b ≠ 0 := hprod ▸ inv_ne_zero haC
  have hprod' := hprod.trans (inverse_of_cubic haC ha₃)
  have hsum := power_sum haC (left_ne_zero_of_mul hbc) (right_ne_zero_of_mul hbc)
    ha₃ hb₃ hc₃ hab hprod'
  have ha_bc : (a : ℂ) * b * conj b = 1 := by
    rw [mul_assoc, hprod, mul_inv_cancel₀ haC]
  have ha₃real : a ^ 3 = a + 1 := by exact_mod_cast ha₃
  have hT : 5 < a ^ m := calc
    5 < (9 / 4 : ℝ) ^ 2 := by norm_num
    _ ≤ a ^ 6 := by
      rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, ha₃real]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    _ ≤ a ^ m := pow_le_pow_right₀ (by linarith) (by omega)
  intro hs
  have hz_cast : (signedPerrin ((2 * m : ℕ) : ℤ) : ℝ) = (z : ℝ) ^ 2 := by
    rw [signedPerrin_nat, hs, Int.cast_pow]
  have hz_error := abs_error hsum (2 * m)
  rw [hz_cast, mul_comm 2 m, pow_mul, pow_mul] at hz_error
  have hnorm' : (‖b‖ ^ m) ^ 2 = (a ^ m)⁻¹ := by
    rw [← pow_mul, mul_comm, pow_mul, hnorm, inv_pow]
  have hz_eq : z = signedPerrin m :=
    integer_rounding hT (pow_nonneg (norm_nonneg _) _) hnorm' (abs_error hsum m) hz_error
      (by omega)
  have hd := signed_doubling ha_bc hsum (m : ℤ)
  have hs' : signedPerrin (2 * (m : ℤ)) = z ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, hs] using signedPerrin_nat (2 * m)
  rw [hs', hz_eq, sub_self] at hd
  have hzero : signedPerrin (-(m : ℤ)) = 0 := by omega
  have hindex := (signedPerrin_eq_zero_iff _).1 hzero
  omega

end D5.S1.Recurrence.PerrinEvenSquare
