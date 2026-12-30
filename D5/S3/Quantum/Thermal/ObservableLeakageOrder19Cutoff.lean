/- GID: D5/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff
   generality: G
   mirror-B: D5/B/S3/Quantum/Thermal/ObservableLeakageOrder19Cutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact order-19 finite-jet cutoff for 4D observable-algebra leakage asymmetry. -/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exact order-19 finite-jet cutoff for four-dimensional observable-algebra leakage

For the factored reversal-asymmetry product `4 Δ(t) = ζ(t) D(t)` with odd
off-diagonal Taylor coefficients `zetaCoeff a m` built from moments `a_n`
obeying a real traceless degree-4 Cayley-Hamilton recurrence `SatisfiesCH4`,
and even diagonal Bohr-gap moments `diagGapMoment lam p q k` for four real
eigenvalues, this module proves:
1. `zetaCoeff_all_zero_of_three_five_seven`: vanishing of `ζ_3, ζ_5, ζ_7`
   forces `ζ_{2m+1} = 0` for all `m`.
2. `diagGapMoment_all_zero_of_first_six`: vanishing of `D_2, …, D_12` forces
   `D_{2k} = 0` for all `k ≥ 1` via the degree-6 annihilating polynomial of the
   six squared Bohr gaps.
3. `order19_finite_jet_cutoff`: vanishing of the Cauchy-product coefficients
   `leakageOddCoeff a lam p q N` for `1 ≤ N ≤ 9` (degrees `3, 5, …, 19`) forces
   `leakageOddCoeff a lam p q N = 0` for all `N`. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators
open Finset

namespace D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff

/-- Odd Taylor coefficient `ζ_{2m+1}` of `ζ(t) = 4 Im(E(t)* O(t))` built from moments `a_n`. -/
def zetaCoeff (a : ℕ → ℂ) (m : ℕ) : ℝ :=
  4 * (∑ j ∈ Finset.range (m + 1),
    star ((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * a (2 * j)) *
    ((((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ) : ℝ) : ℂ) *
      a (2 * (m - j) + 1))).im

/-- Even moment-difference coefficient `D_{2k}` (for `k ≥ 1`) of
`D(t) = 2 ∑_{a < b} (p_a p_b - q_a q_b) (1 - cos((λ_a - λ_b) t))`,
scaled by `(2k)! / (-1)^{k-1}`: `∑_{a < b} 2 (p_a p_b - q_a q_b) (λ_a - λ_b)^{2k}`. -/
def diagGapMoment (lam p q : Fin 4 → ℝ) (k : ℕ) : ℝ :=
  2 * ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
    (p i * p j - q i * q j) * (lam i - lam j) ^ (2 * k)

/-- Real traceless degree-4 CH recurrence `a_n = -e2 a_{n-2} + e3 a_{n-3} - e4 a_{n-4}`. -/
def SatisfiesCH4 (e2 e3 e4 : ℝ) (a : ℕ → ℂ) : Prop :=
  a 0 = 0 ∧ ∀ n : ℕ, 4 ≤ n →
    a n = -((e2 : ℂ) * a (n - 2)) + (e3 : ℂ) * a (n - 3) - (e4 : ℂ) * a (n - 4)

private lemma zetaCoeff_scale_unit (a : ℕ → ℂ) (u : ℂ) (hu : star u * u = 1) (m : ℕ) :
    zetaCoeff (fun n => u * a n) m = zetaCoeff a m := by
  unfold zetaCoeff
  congr 2
  apply Finset.sum_congr rfl; intro j _
  simp only [star_mul]
  have hring :
      star (a (2 * j)) * star u *
          star ((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ)) *
        (((((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ) : ℝ) : ℂ)) *
          (u * a (2 * (m - j) + 1))) =
      (star u * u) *
        (star (a (2 * j)) * star ((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ)) *
          (((((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ) : ℝ) : ℂ)) *
            a (2 * (m - j) + 1))) := by
    ring
  rw [hring, hu, one_mul]

private lemma zetaCoeff_zero_of_all_real (a : ℕ → ℂ) (hreal : ∀ n, (a n).im = 0) (m : ℕ) :
    zetaCoeff a m = 0 := by
  unfold zetaCoeff
  suffices h : (∑ j ∈ Finset.range (m + 1),
      star ((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * a (2 * j)) *
      ((((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ) : ℝ) : ℂ) *
        a (2 * (m - j) + 1))).im = 0 by
    rw [h, mul_zero]
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero; intro j _
  have h1 : (a (2 * j)).im = 0 := hreal (2 * j)
  have h2 : (a (2 * (m - j) + 1)).im = 0 := hreal (2 * (m - j) + 1)
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_im, h1, h2]
  ring

private lemma zetaCoeff_zero_of_even_zero (a : ℕ → ℂ) (heven : ∀ j, a (2 * j) = 0) (m : ℕ) :
    zetaCoeff a m = 0 := by
  unfold zetaCoeff
  suffices h : ∑ j ∈ Finset.range (m + 1),
      star ((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * a (2 * j)) *
      ((((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ) : ℝ) : ℂ) *
        a (2 * (m - j) + 1)) = 0 by
    rw [h, Complex.zero_im, mul_zero]
  apply Finset.sum_eq_zero; intro j _
  rw [heven j, mul_zero, star_zero, zero_mul]

private lemma ch4_real_of_init_real {e2 e3 e4 : ℝ} {a : ℕ → ℂ} (hch : SatisfiesCH4 e2 e3 e4 a)
    (h1 : (a 1).im = 0) (h2 : (a 2).im = 0) (h3 : (a 3).im = 0) :
    ∀ n, (a n).im = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [hch.1]; simp
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | m + 4 =>
      rw [hch.2 (m + 4) (by omega)]
      have hm2 : (a (m + 2)).im = 0 := ih (m + 2) (by omega)
      have hm1 : (a (m + 1)).im = 0 := ih (m + 1) (by omega)
      have hm0 : (a m).im = 0 := ih m (by omega)
      simp only [Nat.add_sub_cancel, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, Complex.sub_im, Complex.add_im, Complex.neg_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hm2, hm1, hm0]
      ring

private lemma ch4_even_zero_of_e3_zero {e2 e4 : ℝ} {a : ℕ → ℂ} (hch : SatisfiesCH4 e2 0 e4 a)
    (h2 : a 2 = 0) : ∀ j, a (2 * j) = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact hch.1
    | 1 => exact h2
    | k + 2 =>
      rw [show 2 * (k + 2) = 2 * k + 4 by ring, hch.2 (2 * k + 4) (by omega)]
      have hk1 : a (2 * (k + 1)) = 0 := ih (k + 1) (by omega)
      have hk0 : a (2 * k) = 0 := ih k (by omega)
      rw [show 2 * k + 4 - 2 = 2 * (k + 1) by omega,
        show 2 * k + 4 - 4 = 2 * k by omega, hk1, hk0]
      simp

private lemma ch4_span_a3_of_a1_a2_zero {e2 e3 e4 : ℝ} {a : ℕ → ℂ}
    (hch : SatisfiesCH4 e2 e3 e4 a) (h1 : a 1 = 0) (h2 : a 2 = 0) :
    ∀ n, ∃ c : ℝ, a n = (c : ℂ) * a 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨0, by rw [hch.1]; simp⟩
    | 1 => exact ⟨0, by rw [h1]; simp⟩
    | 2 => exact ⟨0, by rw [h2]; simp⟩
    | 3 => exact ⟨1, by simp⟩
    | m + 4 =>
      obtain ⟨c2, hc2⟩ := ih (m + 2) (by omega)
      obtain ⟨c1, hc1⟩ := ih (m + 1) (by omega)
      obtain ⟨c0, hc0⟩ := ih m (by omega)
      refine ⟨-e2 * c2 + e3 * c1 - e4 * c0, ?_⟩
      rw [hch.2 (m + 4) (by omega), show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, hc2, hc1, hc0]
      push_cast; ring

/-- Sharp off-diagonal Cayley-Hamilton cutoff (`ord_0 ζ ≤ 7`):
if `a` obeys a real traceless degree-4 Cayley-Hamilton recurrence with `a_0 = 0`, then
`ζ_3 = ζ_5 = ζ_7 = 0` forces `ζ_{2m+1} = 0` for every `m ≥ 0`. -/
theorem zetaCoeff_all_zero_of_three_five_seven {e2 e3 e4 : ℝ} {a : ℕ → ℂ}
    (hch : SatisfiesCH4 e2 e3 e4 a)
    (hz3 : zetaCoeff a 1 = 0) (hz5 : zetaCoeff a 2 = 0) (hz7 : zetaCoeff a 3 = 0) :
    ∀ m : ℕ, zetaCoeff a m = 0 := by
  by_cases h12 : a 1 = 0 ∧ a 2 = 0
  · intro m
    have hspan := ch4_span_a3_of_a1_a2_zero hch h12.1 h12.2
    unfold zetaCoeff
    suffices h : (∑ j ∈ Finset.range (m + 1),
        star ((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * a (2 * j)) *
        ((((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ) : ℝ) : ℂ) *
          a (2 * (m - j) + 1))).im = 0 by
      rw [h, mul_zero]
    rw [Complex.im_sum]
    apply Finset.sum_eq_zero; intro j _
    obtain ⟨c1, hc1⟩ := hspan (2 * j)
    obtain ⟨c2, hc2⟩ := hspan (2 * (m - j) + 1)
    rw [hc1, hc2]
    have hprod : star (a 3) * a 3 = ((Complex.normSq (a 3) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hrew :
        star ((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ) : ℝ) : ℂ) * ((c1 : ℂ) * a 3)) *
        (((((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ) : ℝ) : ℂ)) * ((c2 : ℂ) * a 3)) =
        (((((-1 : ℝ) ^ j / ((2 * j).factorial : ℝ)) * c1 *
          ((-1 : ℝ) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℝ)) * c2 *
          Complex.normSq (a 3) : ℝ)) : ℂ) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      push_cast
      calc
        (starRingEnd ℂ) (a 3) * (c1 : ℂ) * ((-1) ^ j / ((2 * j).factorial : ℂ)) *
          ((-1) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℂ) * ((c2 : ℂ) * a 3))
          = ((-1) ^ j / ((2 * j).factorial : ℂ)) * (c1 : ℂ) *
              ((-1) ^ (m - j) / ((2 * (m - j) + 1).factorial : ℂ)) * (c2 : ℂ) *
              ((starRingEnd ℂ) (a 3) * a 3) := by ring
        _ = _ := by
          rw [show (starRingEnd ℂ) (a 3) * a 3 = ((Complex.normSq (a 3) : ℝ) : ℂ) from hprod]
    rw [hrew, Complex.ofReal_im]
  · -- Pick unit phase `u` making both `u * a 1` and `u * a 2` real using `hz3`.
    have hz3_eq : (star (a 2) * a 1).im = 0 := by
      unfold zetaCoeff at hz3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hz3
      rw [show 2 * 0 = 0 by decide, show 2 * 1 = 2 by decide,
        show 2 * (1 - 1) + 1 = 1 by decide, hch.1] at hz3
      norm_num [Nat.factorial, Complex.add_im, Complex.mul_im, Complex.mul_re,
        Complex.star_def] at hz3
      have him : (star (a 2) * a 1).im = (a 2).re * (a 1).im - (a 2).im * (a 1).re := by
        simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      linarith
    have hex_u : ∃ u : ℂ, star u * u = 1 ∧ (u * a 1).im = 0 ∧ (u * a 2).im = 0 := by
      by_cases ha1 : a 1 = 0
      · have ha2 : a 2 ≠ 0 := fun h => h12 ⟨ha1, h⟩
        refine ⟨star (a 2) / (‖a 2‖ : ℂ), ?_, ?_, ?_⟩
        · have hns : (Complex.normSq (a 2) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr ((Complex.normSq_eq_zero.not).mpr ha2)
          rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
            div_mul_div_comm, Complex.mul_conj, ← Complex.ofReal_mul, ← sq, Complex.sq_norm]
          exact div_self hns
        · rw [ha1, mul_zero, Complex.zero_im]
        · rw [div_mul_eq_mul_div, mul_comm (star (a 2)) (a 2), Complex.star_def, Complex.mul_conj,
            ← Complex.ofReal_div, Complex.ofReal_im]
      · refine ⟨star (a 1) / (‖a 1‖ : ℂ), ?_, ?_, ?_⟩
        · have hns : (Complex.normSq (a 1) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr ((Complex.normSq_eq_zero.not).mpr ha1)
          rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
            div_mul_div_comm, Complex.mul_conj, ← Complex.ofReal_mul, ← sq, Complex.sq_norm]
          exact div_self hns
        · rw [div_mul_eq_mul_div, mul_comm (star (a 1)) (a 1), Complex.star_def, Complex.mul_conj,
            ← Complex.ofReal_div, Complex.ofReal_im]
        · have hconj : (star (a 1) * a 2).im = -(star (a 2) * a 1).im := by
            have : star (a 1) * a 2 = star (star (a 2) * a 1) := by simp [mul_comm]
            rw [this, Complex.star_def, Complex.conj_im]
          rw [div_mul_eq_mul_div, Complex.div_ofReal_im, hconj, hz3_eq, neg_zero, zero_div]
    obtain ⟨u, hu, hu1_im, hu2_im⟩ := hex_u
    let b : ℕ → ℂ := fun n => u * a n
    have hb1_im : (b 1).im = 0 := hu1_im
    have hb2_im : (b 2).im = 0 := hu2_im
    have hb_ch : SatisfiesCH4 e2 e3 e4 b := by
      refine ⟨by dsimp [b]; rw [hch.1, mul_zero], fun n hn => ?_⟩
      dsimp [b]
      rw [hch.2 n hn]; ring
    have hbz5 : zetaCoeff b 2 = 0 := by rw [zetaCoeff_scale_unit a u hu 2]; exact hz5
    have hbz7 : zetaCoeff b 3 = 0 := by rw [zetaCoeff_scale_unit a u hu 3]; exact hz7
    intro m
    rw [← zetaCoeff_scale_unit a u hu m]
    by_cases hb3_im : (b 3).im = 0
    · exact zetaCoeff_zero_of_all_real b (ch4_real_of_init_real hb_ch hb1_im hb2_im hb3_im) m
    · have hb4 : b 4 = -((e2 : ℂ) * b 2) + (e3 : ℂ) * b 1 := by
        have h := hb_ch.2 4 le_rfl
        simp only [show 4 - 2 = 2 by decide, show 4 - 3 = 1 by decide,
          show 4 - 4 = 0 by decide, hb_ch.1, mul_zero, sub_zero] at h
        exact h
      have hb4_im : (b 4).im = 0 := by
        rw [hb4]; simp [Complex.add_im, Complex.neg_im, Complex.mul_im, hb1_im, hb2_im]
      have hz5_val : zetaCoeff b 2 = (1 / 3 : ℝ) * (b 2).re * (b 3).im := by
        unfold zetaCoeff
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [show 2 * 0 = 0 by decide, show 2 * 1 = 2 by decide, show 2 * 2 = 4 by decide,
          show 2 * (2 - 1) + 1 = 3 by decide, show 2 * (2 - 2) + 1 = 1 by decide,
          hb_ch.1]
        norm_num [Nat.factorial, Complex.add_im, Complex.mul_im, Complex.mul_re,
          Complex.star_def, hb1_im, hb2_im, hb4_im]
        ring
      have hb2_re : (b 2).re = 0 := by
        rw [hz5_val] at hbz5
        have hmul : (b 2).re * (b 3).im = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_right hb3_im
      have hb2_zero : b 2 = 0 := Complex.ext hb2_re hb2_im
      have hb1_ne : b 1 ≠ 0 := by
        intro hb10
        have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact zero_ne_one hu
        have ha1 : a 1 = 0 := (mul_eq_zero.mp hb10).resolve_left hu_ne
        have ha2 : a 2 = 0 := (mul_eq_zero.mp hb2_zero).resolve_left hu_ne
        exact h12 ⟨ha1, ha2⟩
      have hb1_re_ne : (b 1).re ≠ 0 := fun h => hb1_ne (Complex.ext h hb1_im)
      have hb4' : b 4 = (e3 : ℂ) * b 1 := by rw [hb4, hb2_zero, mul_zero, neg_zero, zero_add]
      have hb6 : b 6 = -((e2 : ℂ) * ((e3 : ℂ) * b 1)) + (e3 : ℂ) * b 3 := by
        have h := hb_ch.2 6 (by decide)
        simp only [show 6 - 2 = 4 by decide, show 6 - 3 = 3 by decide,
          show 6 - 4 = 2 by decide, hb4', hb2_zero, mul_zero, sub_zero] at h
        exact h
      have hb6_im : (b 6).im = e3 * (b 3).im := by
        rw [hb6]; simp [Complex.add_im, Complex.neg_im, Complex.mul_im, hb1_im]
      have hz7_val : zetaCoeff b 3 = -(1 / 45 : ℝ) * e3 * (b 1).re * (b 3).im := by
        unfold zetaCoeff
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        rw [show 2 * 0 = 0 by decide, show 2 * 1 = 2 by decide, show 2 * 2 = 4 by decide,
          show 2 * 3 = 6 by decide, show 2 * (3 - 2) + 1 = 3 by decide,
          show 2 * (3 - 3) + 1 = 1 by decide, hb_ch.1, hb2_zero]
        have hb4_re : (b 4).re = e3 * (b 1).re := by
          rw [hb4']; simp [Complex.mul_re, hb1_im]
        norm_num [Nat.factorial, Complex.add_im, Complex.mul_im, Complex.mul_re,
          Complex.star_def, hb1_im, hb4_im, hb4_re, hb6_im]
        ring
      have he3_zero : e3 = 0 := by
        rw [hz7_val] at hbz7
        have h1 : e3 * ((b 1).re * (b 3).im) = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hb1_re_ne hb3_im)
      have hb_ch0 : SatisfiesCH4 e2 0 e4 b := he3_zero ▸ hb_ch
      exact zetaCoeff_zero_of_even_zero b (ch4_even_zero_of_e3_zero hb_ch0 hb2_zero) m

private lemma mul_cubics (t a1 a2 a3 b1 b2 b3 : ℝ) :
    t ^ 6 - (a1 + b1) * t ^ 5 + (a2 + a1 * b1 + b2) * t ^ 4 -
      (a3 + a2 * b1 + a1 * b2 + b3) * t ^ 3 + (a3 * b1 + a2 * b2 + a1 * b3) * t ^ 2 -
      (a3 * b2 + a2 * b3) * t + a3 * b3 =
    (t ^ 3 - a1 * t ^ 2 + a2 * t - a3) * (t ^ 3 - b1 * t ^ 2 + b2 * t - b3) := by
  ring

private lemma six_point_annihilator (x0 x1 x2 x3 x4 x5 : ℝ) :
    ∃ s1 s2 s3 s4 s5 s6 : ℝ,
      ∀ t : ℝ, (t = x0 ∨ t = x1 ∨ t = x2 ∨ t = x3 ∨ t = x4 ∨ t = x5) →
        t ^ 6 = s1 * t ^ 5 - s2 * t ^ 4 + s3 * t ^ 3 - s4 * t ^ 2 + s5 * t - s6 := by
  set a1 := x0 + x1 + x2
  set a2 := x0 * x1 + x0 * x2 + x1 * x2
  set a3 := x0 * x1 * x2
  set b1 := x3 + x4 + x5
  set b2 := x3 * x4 + x3 * x5 + x4 * x5
  set b3 := x3 * x4 * x5
  refine ⟨a1 + b1, a2 + a1 * b1 + b2, a3 + a2 * b1 + a1 * b2 + b3,
    a3 * b1 + a2 * b2 + a1 * b3, a3 * b2 + a2 * b3, a3 * b3, ?_⟩
  intro t ht
  have hp1 : t ^ 3 - a1 * t ^ 2 + a2 * t - a3 = (t - x0) * (t - x1) * (t - x2) := by
    dsimp only [a1, a2, a3]; ring
  have hp2 : t ^ 3 - b1 * t ^ 2 + b2 * t - b3 = (t - x3) * (t - x4) * (t - x5) := by
    dsimp only [b1, b2, b3]; ring
  have hprod := mul_cubics t a1 a2 a3 b1 b2 b3
  have hzero : (t - x0) * (t - x1) * (t - x2) * ((t - x3) * (t - x4) * (t - x5)) = 0 := by
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> ring
  rw [hp1, hp2, hzero] at hprod
  linarith

private lemma power_rec_step (s1 s2 s3 s4 s5 s6 x w : ℝ) (m : ℕ)
    (hr : x ^ 6 = s1 * x ^ 5 - s2 * x ^ 4 + s3 * x ^ 3 - s4 * x ^ 2 + s5 * x - s6) :
    w * x ^ (m + 6) =
      s1 * (w * x ^ (m + 5)) - s2 * (w * x ^ (m + 4)) + s3 * (w * x ^ (m + 3)) -
      s4 * (w * x ^ (m + 2)) + s5 * (w * x ^ (m + 1)) - s6 * (w * x ^ m) := by
  rw [pow_add x m 6, hr, pow_add x m 5, pow_add x m 4, pow_add x m 3, pow_add x m 2, pow_succ x m]
  ring

private lemma six_power_sum_zero (x0 x1 x2 x3 x4 x5 w0 w1 w2 w3 w4 w5 : ℝ)
    (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, f k =
      2 * (w0 * x0 ^ k + w1 * x1 ^ k + w2 * x2 ^ k + w3 * x3 ^ k + w4 * x4 ^ k + w5 * x5 ^ k))
    (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 0)
    (h4 : f 4 = 0) (h5 : f 5 = 0) (h6 : f 6 = 0) :
    ∀ k : ℕ, 1 ≤ k → f k = 0 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, hroot⟩ := six_point_annihilator x0 x1 x2 x3 x4 x5
  have r0 := hroot x0 (Or.inl rfl)
  have r1 := hroot x1 (Or.inr (Or.inl rfl))
  have r2 := hroot x2 (Or.inr (Or.inr (Or.inl rfl)))
  have r3 := hroot x3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have r4 := hroot x4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have r5 := hroot x5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hrec : ∀ m : ℕ,
      f (m + 6) =
        s1 * f (m + 5) - s2 * f (m + 4) + s3 * f (m + 3) -
        s4 * f (m + 2) + s5 * f (m + 1) - s6 * f m := by
    intro m
    simp only [hf]
    have e0 := power_rec_step s1 s2 s3 s4 s5 s6 x0 w0 m r0
    have e1 := power_rec_step s1 s2 s3 s4 s5 s6 x1 w1 m r1
    have e2 := power_rec_step s1 s2 s3 s4 s5 s6 x2 w2 m r2
    have e3 := power_rec_step s1 s2 s3 s4 s5 s6 x3 w3 m r3
    have e4 := power_rec_step s1 s2 s3 s4 s5 s6 x4 w4 m r4
    have e5 := power_rec_step s1 s2 s3 s4 s5 s6 x5 w5 m r5
    linarith
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => omega
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | m + 7 =>
      rw [show m + 7 = (m + 1) + 6 by omega, hrec (m + 1),
        ih (m + 6) (by omega) (by omega), ih (m + 5) (by omega) (by omega),
        ih (m + 4) (by omega) (by omega), ih (m + 3) (by omega) (by omega),
        ih (m + 2) (by omega) (by omega), ih (m + 1) (by omega) (by omega)]
      ring

/-- Sharp six-gap Bohr cutoff (`ord_0 D ≤ 12`):
if the first six even diagonal gap moments vanish (`D_2 = D_4 = ... = D_12 = 0`), then
`D_{2k} = 0` for every `k ≥ 1`. -/
theorem diagGapMoment_all_zero_of_first_six (lam p q : Fin 4 → ℝ)
    (h1 : diagGapMoment lam p q 1 = 0) (h2 : diagGapMoment lam p q 2 = 0)
    (h3 : diagGapMoment lam p q 3 = 0) (h4 : diagGapMoment lam p q 4 = 0)
    (h5 : diagGapMoment lam p q 5 = 0) (h6 : diagGapMoment lam p q 6 = 0) :
    ∀ k : ℕ, 1 ≤ k → diagGapMoment lam p q k = 0 := by
  have hexpand : ∀ k : ℕ, diagGapMoment lam p q k =
      2 * ((p 0 * p 1 - q 0 * q 1) * ((lam 0 - lam 1) ^ 2) ^ k +
           (p 0 * p 2 - q 0 * q 2) * ((lam 0 - lam 2) ^ 2) ^ k +
           (p 0 * p 3 - q 0 * q 3) * ((lam 0 - lam 3) ^ 2) ^ k +
           (p 1 * p 2 - q 1 * q 2) * ((lam 1 - lam 2) ^ 2) ^ k +
           (p 1 * p 3 - q 1 * q 3) * ((lam 1 - lam 3) ^ 2) ^ k +
           (p 2 * p 3 - q 2 * q 3) * ((lam 2 - lam 3) ^ 2) ^ k) := by
    intro k
    unfold diagGapMoment
    simp only [Fin.sum_univ_four, Finset.sum_filter,
      show ¬((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
      show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
      show ¬((1 : Fin 4) < 0) by decide, show ¬((1 : Fin 4) < 1) by decide,
      show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
      show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
      show ¬((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
      show ¬((3 : Fin 4) < 0) by decide, show ¬((3 : Fin 4) < 1) by decide,
      show ¬((3 : Fin 4) < 2) by decide, show ¬((3 : Fin 4) < 3) by decide,
      ↓reduceIte, add_zero, zero_add, pow_mul]
    ring
  exact six_power_sum_zero
    ((lam 0 - lam 1) ^ 2) ((lam 0 - lam 2) ^ 2) ((lam 0 - lam 3) ^ 2)
    ((lam 1 - lam 2) ^ 2) ((lam 1 - lam 3) ^ 2) ((lam 2 - lam 3) ^ 2)
    (p 0 * p 1 - q 0 * q 1) (p 0 * p 2 - q 0 * q 2) (p 0 * p 3 - q 0 * q 3)
    (p 1 * p 2 - q 1 * q 2) (p 1 * p 3 - q 1 * q 3) (p 2 * p 3 - q 2 * q 3)
    (diagGapMoment lam p q) hexpand h1 h2 h3 h4 h5 h6

/-- Combined order-19 finite-jet cutoff: for the odd Cauchy product
`Δ_{2N+1} = (1/4) ∑_{m=1}^{N-1} ζ_{2m+1} * ((-1)^{N-m-1} / (2(N-m))!) D_{2(N-m)}`,
vanishing through order 19 (`N = 1, ..., 9`, i.e., degrees `3, 5, ..., 19`) forces
`Δ_{2N+1} = 0` for all `N ≥ 1`. -/
def leakageOddCoeff (a : ℕ → ℂ) (lam p q : Fin 4 → ℝ) (N : ℕ) : ℝ :=
  (1 / 4 : ℝ) * ∑ m ∈ Finset.Ico 1 N,
    zetaCoeff a m * (((-1 : ℝ) ^ (N - m - 1) / ((2 * (N - m)).factorial : ℝ)) *
      diagGapMoment lam p q (N - m))

theorem order19_finite_jet_cutoff {e2 e3 e4 : ℝ} {a : ℕ → ℂ}
    (hch : SatisfiesCH4 e2 e3 e4 a) (lam p q : Fin 4 → ℝ)
    (hjet : ∀ N : ℕ, 1 ≤ N → N ≤ 9 → leakageOddCoeff a lam p q N = 0) :
    ∀ N : ℕ, leakageOddCoeff a lam p q N = 0 := by
  -- If all ζ_{2m+1} = 0 for m ∈ {1,2,3} OR all D_{2k} = 0 for k ∈ {1..6}, done;
  -- otherwise take the minimal m₀ ∈ {1,2,3} with ζ_{2m₀+1} ≠ 0 and minimal k₀ ∈ {1..6}
  -- with D_{2k₀} ≠ 0; then N₀ = m₀ + k₀ ≤ 9 gives Δ_{2N₀+1} ≠ 0, contradiction!
  by_cases hz : zetaCoeff a 1 = 0 ∧ zetaCoeff a 2 = 0 ∧ zetaCoeff a 3 = 0
  · intro N
    unfold leakageOddCoeff
    have hall := zetaCoeff_all_zero_of_three_five_seven hch hz.1 hz.2.1 hz.2.2
    simp [hall]
  · by_cases hd : diagGapMoment lam p q 1 = 0 ∧ diagGapMoment lam p q 2 = 0 ∧
        diagGapMoment lam p q 3 = 0 ∧ diagGapMoment lam p q 4 = 0 ∧
        diagGapMoment lam p q 5 = 0 ∧ diagGapMoment lam p q 6 = 0
    · intro N
      unfold leakageOddCoeff
      have hall := diagGapMoment_all_zero_of_first_six lam p q
        hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
      suffices h : ∑ m ∈ Finset.Ico 1 N,
          zetaCoeff a m * (((-1 : ℝ) ^ (N - m - 1) / ((2 * (N - m)).factorial : ℝ)) *
            diagGapMoment lam p q (N - m)) = 0 by
        rw [h, mul_zero]
      apply Finset.sum_eq_zero; intro m hm
      have hmn : 1 ≤ N - m := by have := (Finset.mem_Ico.mp hm).2; omega
      rw [hall (N - m) hmn, mul_zero, mul_zero]
    · exfalso
      have hex_m : ∃ m₀ ∈ ({1, 2, 3} : Finset ℕ), zetaCoeff a m₀ ≠ 0 ∧
          ∀ m : ℕ, 1 ≤ m → m < m₀ → zetaCoeff a m = 0 := by
        by_cases h1 : zetaCoeff a 1 ≠ 0
        · exact ⟨1, by decide, h1, fun m hm1 hm2 => by omega⟩
        · push Not at h1
          by_cases h2 : zetaCoeff a 2 ≠ 0
          · exact ⟨2, by decide, h2, fun m hm1 hm2 => by
              have : m = 1 := by omega
              subst this; exact h1⟩
          · push Not at h2
            have h3 : zetaCoeff a 3 ≠ 0 := fun h3 => hz ⟨h1, h2, h3⟩
            exact ⟨3, by decide, h3, fun m hm1 hm2 => by
              have : m = 1 ∨ m = 2 := by omega
              rcases this with rfl | rfl <;> assumption⟩
      have hex_k : ∃ k₀ ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ), diagGapMoment lam p q k₀ ≠ 0 ∧
          ∀ k : ℕ, 1 ≤ k → k < k₀ → diagGapMoment lam p q k = 0 := by
        by_cases h1 : diagGapMoment lam p q 1 ≠ 0
        · exact ⟨1, by decide, h1, fun k hk1 hk2 => by omega⟩
        · push Not at h1
          by_cases h2 : diagGapMoment lam p q 2 ≠ 0
          · exact ⟨2, by decide, h2, fun k hk1 hk2 => by
              have : k = 1 := by omega
              subst this; exact h1⟩
          · push Not at h2
            by_cases h3 : diagGapMoment lam p q 3 ≠ 0
            · exact ⟨3, by decide, h3, fun k hk1 hk2 => by
                have : k = 1 ∨ k = 2 := by omega
                rcases this with rfl | rfl <;> assumption⟩
            · push Not at h3
              by_cases h4 : diagGapMoment lam p q 4 ≠ 0
              · exact ⟨4, by decide, h4, fun k hk1 hk2 => by
                  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
                  rcases this with rfl | rfl | rfl <;> assumption⟩
              · push Not at h4
                by_cases h5 : diagGapMoment lam p q 5 ≠ 0
                · exact ⟨5, by decide, h5, fun k hk1 hk2 => by
                    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
                    rcases this with rfl | rfl | rfl | rfl <;> assumption⟩
                · push Not at h5
                  have h6 : diagGapMoment lam p q 6 ≠ 0 :=
                    fun h6 => hd ⟨h1, h2, h3, h4, h5, h6⟩
                  exact ⟨6, by decide, h6, fun k hk1 hk2 => by
                    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
                    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption⟩
      obtain ⟨m₀, hm₀_mem, hm₀_ne, hm₀_min⟩ := hex_m
      obtain ⟨k₀, hk₀_mem, hk₀_ne, hk₀_min⟩ := hex_k
      have hm₀_bounds : 1 ≤ m₀ ∧ m₀ ≤ 3 := by fin_cases hm₀_mem <;> omega
      have hk₀_bounds : 1 ≤ k₀ ∧ k₀ ≤ 6 := by fin_cases hk₀_mem <;> omega
      have hN0 := hjet (m₀ + k₀) (by omega) (by omega)
      unfold leakageOddCoeff at hN0
      have hsingle :
          ∑ m ∈ Finset.Ico 1 (m₀ + k₀),
            zetaCoeff a m * (((-1 : ℝ) ^ (m₀ + k₀ - m - 1) / ((2 * (m₀ + k₀ - m)).factorial : ℝ)) *
              diagGapMoment lam p q (m₀ + k₀ - m)) =
          zetaCoeff a m₀ * (((-1 : ℝ) ^ (k₀ - 1) / ((2 * k₀).factorial : ℝ)) *
            diagGapMoment lam p q k₀) := by
        rw [Finset.sum_eq_single m₀]
        · rw [show m₀ + k₀ - m₀ = k₀ by omega]
        · intro m hm hne
          have hmb := Finset.mem_Ico.mp hm
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [hm₀_min m hmb.1 hlt, zero_mul]
          · rw [hk₀_min (m₀ + k₀ - m) (by omega) (by omega), mul_zero, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_Ico.mpr ⟨hm₀_bounds.1, by omega⟩) hnot
      rw [hsingle] at hN0
      have hfac_ne : ((-1 : ℝ) ^ (k₀ - 1) / ((2 * k₀).factorial : ℝ)) ≠ 0 := by
        apply div_ne_zero
        · exact pow_ne_zero _ (by norm_num)
        · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hprod_ne : (1 / 4 : ℝ) * (zetaCoeff a m₀ *
          (((-1 : ℝ) ^ (k₀ - 1) / ((2 * k₀).factorial : ℝ)) * diagGapMoment lam p q k₀)) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_ne_zero hm₀_ne (mul_ne_zero hfac_ne hk₀_ne))
      exact hprod_ne hN0

example :
    ∀ N : ℕ,
      leakageOddCoeff (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) N = 0 :=
  order19_finite_jet_cutoff (e2 := 0) (e3 := 0) (e4 := 0)
    ⟨rfl, fun _ _ => by simp⟩
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ => by unfold leakageOddCoeff zetaCoeff; simp)

end D5.S3.Quantum.Thermal.ObservableLeakageOrder19Cutoff
