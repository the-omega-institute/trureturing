/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscExact
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscExact
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a complex tau the one-disc condition |tau|^k < Re h^k(1) for every k >= 1, where h(s) = tau s + 2, implies its instances k = 2 and k = 3, and for Re tau <= 0 it is implied by them; these instances are (Im tau)^2 < 1 + Re tau and |tau|^3 + (2 + 3 Re tau) |tau|^2 < (1 + Re tau)(2 + 4 (Re tau)^2); the proof rests on a nesting lemma (if h^m of the closed unit disc about 1 lies in a combination of its earlier images whose weights sum to at most 1, those after the first being nonnegative with sum at most 1, the condition is decided by the instances k < m, and k = m when the weights sum to the weight of the first image), and for an embedding sigma of Q(lam) with Re sigma(lam) <= 0 the two inequalities, written in Re sigma(lam), Im sigma(lam) and |sigma(lam)|, imply that the rational starts reaching 1 or 2 on the mirror line are exactly those of the trivial list. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
`OneDisc τ` of `MirrorConjugateDisc` asks `‖τ‖ ^ k < Re h^[k] 1` for every `k ≥ 1`, where
`h s = τ * s + 2`; with it, the frozen `mirrorStep_hits_iff_of_oneDisc` settles the mirror line for
a conjugate `y` of `lam` with `Re y ≤ 0` and `OneDisc y⁻¹`. This module decides `OneDisc τ` on the
closed left half-plane by two of these inequalities.

`oneDisc_iff_of_nest` reduces `OneDisc τ` to finitely many instances: if the disc `h^[m] D`
(`D` the closed unit disc about `1`) lies in the combination `∑ j < m, μ j • h^[j] D` of the
earlier discs, with weights of sum at most `1` and the weights `μ j`, `1 ≤ j`, nonnegative of sum
at most `1`, then `OneDisc τ` is decided by the instances `k < m`, together with `k = m` when the
weights sum to `μ 0`. `oneDisc_iff_of_re_nonpos` shows that the instances `k = 2` and `k = 3`,
written as two real inequalities, are necessary for every `τ` and sufficient for `Re τ ≤ 0`; the
sufficiency uses the nesting lemma with three explicit families of weights.
`mirrorStep_hits_iff_of_re_nonpos` is the resulting hitting criterion for rational starts, written
in `σ lam` rather than its inverse.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact

open IntermediateField Complex Finset
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

/-! ### Nesting lemma -/

/-- The defect `d k = e (k + m) - ∑ j < m, μ j * e (k + j)` satisfies `d (k + 1) = τ * d k`
when `e (i + 1) = τ * e i + 2` and the weights sum to `1`; hence `d k = τ ^ k * d 0`. -/
private theorem nest_rec (τ : ℂ) (e : ℕ → ℂ) (he : ∀ i, e (i + 1) = τ * e i + 2) {m : ℕ}
    (μ : ℕ → ℝ) (hsum : ∑ j ∈ Finset.range m, μ j = 1) (k : ℕ) :
    e (k + m) - ∑ j ∈ Finset.range m, (μ j : ℂ) * e (k + j)
      = τ ^ k * (e m - ∑ j ∈ Finset.range m, (μ j : ℂ) * e j) := by
  have hsumC : ∑ j ∈ Finset.range m, (μ j : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  induction k with
  | zero => simp only [zero_add, pow_zero, one_mul]
  | succ k ih =>
    simp only [Nat.add_right_comm k 1, he]
    have hs : ∑ j ∈ Finset.range m, (μ j : ℂ) * (τ * e (k + j) + 2)
        = τ * ∑ j ∈ Finset.range m, (μ j : ℂ) * e (k + j)
          + 2 * ∑ j ∈ Finset.range m, (μ j : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs, hsumC, pow_succ]
    linear_combination τ * ih

/-- Weighted margin inequality: with `M j = (e j).re - ‖τ‖ ^ j` and weights summing to `1`,
`∑ j < m, μ j * M (k + j) ≤ M (k + m)` under the convex nesting condition. -/
private theorem margin_conv (τ : ℂ) {m : ℕ} (μ : ℕ → ℝ) (hsum : ∑ j ∈ Finset.range m, μ j = 1)
    (hnest : ‖(fun s : ℂ => τ * s + 2)^[m] 1
          - ∑ j ∈ Finset.range m, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖ + ‖τ‖ ^ m
        ≤ ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j) (k : ℕ) :
    ∑ j ∈ Finset.range m, μ j * (((fun s : ℂ => τ * s + 2)^[k + j] 1).re - ‖τ‖ ^ (k + j)) ≤
      ((fun s : ℂ => τ * s + 2)^[k + m] 1).re - ‖τ‖ ^ (k + m) := by
  set e := fun j : ℕ => (fun s : ℂ => τ * s + 2)^[j] 1 with he
  have hrec : ∀ i, e (i + 1) = τ * e i + 2 := fun i => by
    change (fun s : ℂ => τ * s + 2)^[i + 1] 1 = τ * (fun s : ℂ => τ * s + 2)^[i] 1 + 2
    rw [Function.iterate_succ_apply']
  set D := e m - ∑ j ∈ Finset.range m, (μ j : ℂ) * e j with hD
  have key : e (k + m) = ∑ j ∈ Finset.range m, (μ j : ℂ) * e (k + j) + τ ^ k * D := by
    have := nest_rec τ e hrec μ hsum k
    rw [hD]; linear_combination this
  have hA : (e (k + m)).re = ∑ j ∈ Finset.range m, μ j * (e (k + j)).re + (τ ^ k * D).re := by
    rw [key, Complex.add_re, Complex.re_sum]
    simp only [Complex.re_ofReal_mul]
  have hB : -(‖τ‖ ^ k * ‖D‖) ≤ (τ ^ k * D).re := by
    have := Complex.abs_re_le_norm (τ ^ k * D)
    rw [norm_mul, norm_pow] at this
    linarith [neg_abs_le (τ ^ k * D).re]
  have hk0 : 0 ≤ ‖τ‖ ^ k := pow_nonneg (norm_nonneg _) k
  have hC : ‖τ‖ ^ k * ‖D‖ ≤
      ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ (k + j) - ‖τ‖ ^ (k + m) := by
    have h1 : ‖D‖ ≤ ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j - ‖τ‖ ^ m := by
      rw [hD]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hk0
    have h3 : ‖τ‖ ^ k * (∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j - ‖τ‖ ^ m) =
        ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ (k + j) - ‖τ‖ ^ (k + m) := by
      rw [mul_sub, Finset.mul_sum, pow_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]; ring
    linarith
  change ∑ j ∈ Finset.range m, μ j * ((e (k + j)).re - ‖τ‖ ^ (k + j)) ≤
    (e (k + m)).re - ‖τ‖ ^ (k + m)
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Nonnegative weights with positive total against positive values give a positive sum. -/
private theorem sum_mul_pos (s : Finset ℕ) (μ x : ℕ → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j)
    (hx : ∀ j ∈ s, 0 < x j) (hs : 0 < ∑ j ∈ s, μ j) : 0 < ∑ j ∈ s, μ j * x j := by
  have hex : ∃ j ∈ s, 0 < μ j := by
    by_contra hc
    push Not at hc
    have := Finset.sum_nonpos hc
    linarith
  obtain ⟨j, hj, hμj⟩ := hex
  exact Finset.sum_pos' (fun i hi => mul_nonneg (hμ i hi) (hx i hi).le)
    ⟨j, hj, mul_pos hμj (hx j hj)⟩

/-- The nesting lemma for nonnegative weights summing to `1`. -/
private theorem oneDisc_iff_of_nest_one (τ : ℂ) {m : ℕ} (μ : ℕ → ℝ)
    (hμ : ∀ j < m, 0 ≤ μ j) (hsum : ∑ j ∈ Finset.range m, μ j = 1)
    (hnest : ‖(fun s : ℂ => τ * s + 2)^[m] 1
          - ∑ j ∈ Finset.range m, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖ + ‖τ‖ ^ m
        ≤ ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j) :
    OneDisc τ ↔ ∀ k : ℕ, 1 ≤ k → (k < m ∨ (k = m ∧ μ 0 = 1)) →
      ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re := by
  constructor
  · intro H k hk _
    exact H k hk
  · intro H n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases lt_trichotomy n m with hnm | rfl | hnm
      · exact H n hn (Or.inl hnm)
      · by_cases h0 : μ 0 = 1
        · exact H n hn (Or.inr ⟨rfl, h0⟩)
        · obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
          have step := margin_conv τ μ hsum hnest 0
          rw [Finset.sum_range_succ'] at step hsum
          simp only [zero_add, Function.iterate_zero, id_eq, Complex.one_re, pow_zero,
            sub_self, mul_zero, add_zero] at step
          have hnn : 0 ≤ ∑ i ∈ Finset.range m', μ (i + 1) :=
            Finset.sum_nonneg fun i hi => hμ (i + 1) (by simp at hi; omega)
          have hpos := sum_mul_pos (Finset.range m') (fun i => μ (i + 1))
            (fun i => ((fun s : ℂ => τ * s + 2)^[i + 1] 1).re - ‖τ‖ ^ (i + 1))
            (fun i hi => hμ (i + 1) (by simp at hi; omega))
            (fun i hi => by
              simp at hi
              have := ih (i + 1) (by omega) (by omega)
              exact sub_pos.mpr this)
            (by
              have : μ 0 < 1 := lt_of_le_of_ne (by linarith) h0
              linarith)
          linarith
      · set k := n - m with hk
        have step := margin_conv τ μ hsum hnest k
        rw [show k + m = n by omega] at step
        have hpos := sum_mul_pos (Finset.range m) μ
          (fun j => ((fun s : ℂ => τ * s + 2)^[k + j] 1).re - ‖τ‖ ^ (k + j))
          (fun j hj => hμ j (by simpa using hj))
          (fun j hj => by
            simp at hj
            have := ih (k + j) (by omega) (by omega)
            exact sub_pos.mpr this)
          (by rw [hsum]; norm_num)
        linarith

/-- **Nesting lemma.** If the disc `h^[m] (D)` lies in the combination
`∑ j < m, μ j • h^[j] (D)` of the earlier discs (`D` the closed unit disc about `1`), with the
weights `μ j`, `1 ≤ j`, nonnegative and of sum at most `1`, and all weights of sum at most `1`,
then `OneDisc τ` is decided by its instances `k < m`, together with `k = m` when the weights sum
to `μ 0`. Raising `μ 0` by `1 - ∑ μ j` reduces it to weights summing to `1`. -/
theorem oneDisc_iff_of_nest (τ : ℂ) {m : ℕ} (μ : ℕ → ℝ)
    (hμ : ∀ j < m, 1 ≤ j → 0 ≤ μ j)
    (htail : ∑ j ∈ Finset.range m, μ j - μ 0 ≤ 1)
    (hsum : ∑ j ∈ Finset.range m, μ j ≤ 1)
    (hnest : ‖(fun s : ℂ => τ * s + 2)^[m] 1
          - ∑ j ∈ Finset.range m, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖ + ‖τ‖ ^ m
        ≤ ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j) :
    OneDisc τ ↔ ∀ k : ℕ, 1 ≤ k → (k < m ∨ (k = m ∧ ∑ j ∈ Finset.range m, μ j = μ 0)) →
      ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exfalso; simp at hnest; linarith
  set s := ∑ j ∈ Finset.range m, μ j with hs
  set μ' : ℕ → ℝ := fun j => if j = 0 then μ 0 + (1 - s) else μ j with hμ'
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have split : ∀ f : ℕ → ℂ, ∑ j ∈ Finset.range (m' + 1), (μ' j : ℂ) * f j
      = ∑ j ∈ Finset.range (m' + 1), (μ j : ℂ) * f j + ((1 - s : ℝ) : ℂ) * f 0 := by
    intro f
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => (μ j : ℂ) * f j)]
    simp [μ']; ring
  have splitR : ∀ f : ℕ → ℝ, ∑ j ∈ Finset.range (m' + 1), μ' j * f j
      = ∑ j ∈ Finset.range (m' + 1), μ j * f j + (1 - s) * f 0 := by
    intro f
    rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => μ j * f j)]
    simp [μ']; ring
  have hsum' : ∑ j ∈ Finset.range (m' + 1), μ' j = 1 := by
    have := splitR (fun _ => 1); simp only [mul_one] at this; rw [this]; ring
  have hμ'0 : ∀ j < m' + 1, 0 ≤ μ' j := by
    intro j hj; by_cases h : j = 0
    · subst h; simp [μ']; linarith
    · simp only [hμ', h, ↓reduceIte]; exact hμ j hj (by omega)
  have hnest' : ‖(fun s : ℂ => τ * s + 2)^[m' + 1] 1
          - ∑ j ∈ Finset.range (m' + 1), (μ' j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖
          + ‖τ‖ ^ (m' + 1) ≤ ∑ j ∈ Finset.range (m' + 1), μ' j * ‖τ‖ ^ j := by
    rw [split, splitR]
    simp only [Function.iterate_zero, id_eq, mul_one, pow_zero]
    have h1 : 0 ≤ 1 - s := by linarith
    have := norm_sub_le ((fun s : ℂ => τ * s + 2)^[m' + 1] 1
          - ∑ j ∈ Finset.range (m' + 1), (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1)
          (((1 - s : ℝ) : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, sub_sub] at this
    linarith
  rw [oneDisc_iff_of_nest_one τ μ' hμ'0 hsum' hnest']
  have key : μ' 0 = 1 ↔ s = μ 0 := by
    simp only [hμ', ↓reduceIte]; constructor <;> intro h <;> linarith
  simp only [key]

/-! ### Iterates and real coordinates -/

private theorem iter_three (τ : ℂ) :
    (fun s : ℂ => τ * s + 2)^[1] 1 = τ + 2 ∧
    (fun s : ℂ => τ * s + 2)^[2] 1 = τ ^ 2 + 2 * τ + 2 ∧
    (fun s : ℂ => τ * s + 2)^[3] 1 = τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id] <;> ring

private theorem iter_four (τ : ℂ) :
    (fun s : ℂ => τ * s + 2)^[4] 1 = τ ^ 4 + 2 * τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]; ring

private theorem re_sq (τ : ℂ) : (τ ^ 2).re = τ.re ^ 2 - τ.im ^ 2 := by
  rw [sq, Complex.mul_re]; ring

private theorem re_cube (τ : ℂ) : (τ ^ 3).re = τ.re ^ 3 - 3 * τ.re * τ.im ^ 2 := by
  rw [pow_succ, sq, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring

private theorem re_e2 (τ : ℂ) :
    (τ ^ 2 + 2 * τ + 2).re = τ.re ^ 2 - τ.im ^ 2 + 2 * τ.re + 2 := by
  simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
    sub_zero, re_sq]

private theorem re_e3 (τ : ℂ) :
    (τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2).re
      = τ.re ^ 3 - 3 * τ.re * τ.im ^ 2 + 2 * (τ.re ^ 2 - τ.im ^ 2) + 2 * τ.re + 2 := by
  simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.im_ofNat, zero_mul,
    sub_zero, re_sq, re_cube]

private theorem normSq_eq (τ : ℂ) : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-- `k = 2` instance in real coordinates. -/
private theorem c2_iff (τ : ℂ) :
    ‖τ‖ ^ 2 < τ.re ^ 2 - τ.im ^ 2 + 2 * τ.re + 2 ↔ τ.im ^ 2 < 1 + τ.re := by
  rw [normSq_eq]; constructor <;> intro h <;> linarith

/-- `k = 3` instance in real coordinates. -/
private theorem c3_iff (τ : ℂ) :
    ‖τ‖ ^ 3 < τ.re ^ 3 - 3 * τ.re * τ.im ^ 2 + 2 * (τ.re ^ 2 - τ.im ^ 2) + 2 * τ.re + 2 ↔
      ‖τ‖ ^ 3 + (2 + 3 * τ.re) * ‖τ‖ ^ 2 < (1 + τ.re) * (2 + 4 * τ.re ^ 2) := by
  rw [normSq_eq]; constructor <;> intro h <;> nlinarith

/-- `τ` is a root of `x ^ 2 - 2 (Re τ) x + ‖τ‖ ^ 2`. -/
private theorem quad (τ : ℂ) : τ ^ 2 - 2 * (τ.re : ℂ) * τ + ((‖τ‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rw [normSq_eq]; apply Complex.ext <;> simp [sq] <;> ring

/-- `‖(1 + τ) * (τ + ‖τ‖ ^ 2)‖ = ‖τ‖ * (1 + 2 Re τ + ‖τ‖ ^ 2)`. -/
private theorem norm_cert (τ : ℂ) :
    ‖(1 + τ) * (τ + ((‖τ‖ ^ 2 : ℝ) : ℂ))‖ = ‖τ‖ * (1 + 2 * τ.re + ‖τ‖ ^ 2) := by
  have hn := normSq_eq τ
  have h1 : ‖1 + τ‖ ^ 2 = 1 + 2 * τ.re + ‖τ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; linear_combination (-1 : ℝ) * hn
  have h2 : ‖τ + ((‖τ‖ ^ 2 : ℝ) : ℂ)‖ ^ 2 = ‖τ‖ ^ 2 * (1 + 2 * τ.re + ‖τ‖ ^ 2) := by
    rw [Complex.sq_norm (τ + _), Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (-1 : ℝ) * hn
  have hq : 0 ≤ 1 + 2 * τ.re + ‖τ‖ ^ 2 := by rw [← h1]; positivity
  rw [norm_mul]
  refine (pow_left_inj₀ (by positivity) (mul_nonneg (norm_nonneg _) hq) two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, h1, h2]; ring

/-! ### Explicit nesting certificates of orders 3 and 4 -/

/-- Nesting certificate of order `3` with explicit weights. -/
private theorem nest3 (τ : ℂ) (μ0 μ1 μ2 : ℝ) (h0 : 0 ≤ μ0) (h1 : 0 ≤ μ1) (h2 : 0 ≤ μ2)
    (hs : μ0 + μ1 + μ2 = 1) (hne : μ0 ≠ 1)
    (hnest : ‖τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2
        - ((μ0 : ℂ) + (μ1 : ℂ) * (τ + 2) + (μ2 : ℂ) * (τ ^ 2 + 2 * τ + 2))‖ + ‖τ‖ ^ 3
      ≤ μ0 + μ1 * ‖τ‖ + μ2 * ‖τ‖ ^ 2)
    (c1 : ‖τ‖ < τ.re + 2) (c2 : ‖τ‖ ^ 2 < τ.re ^ 2 - τ.im ^ 2 + 2 * τ.re + 2) : OneDisc τ := by
  obtain ⟨e1, e2, e3⟩ := iter_three τ
  let μ : ℕ → ℝ := fun j => if j = 0 then μ0 else if j = 1 then μ1 else μ2
  have hsC : ∑ j ∈ Finset.range 3, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1
      = (μ0 : ℂ) + (μ1 : ℂ) * (τ + 2) + (μ2 : ℂ) * (τ ^ 2 + 2 * τ + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      Function.iterate_zero_apply, e1, e2]
    simp [μ]
  have hsR : ∑ j ∈ Finset.range 3, μ j * ‖τ‖ ^ j = μ0 + μ1 * ‖τ‖ + μ2 * ‖τ‖ ^ 2 := by
    simp [μ, Finset.sum_range_succ]
  refine (oneDisc_iff_of_nest τ (m := 3) μ ?_ ?_ ?_ ?_).mpr ?_
  · intro j hj _
    interval_cases j <;> simpa [μ]
  · simp [μ, Finset.sum_range_succ]; linarith
  · simp [μ, Finset.sum_range_succ]; linarith
  · rw [hsC, hsR, e3]; exact hnest
  · intro k hk hk'
    rcases hk' with hk3 | ⟨_, h⟩
    · interval_cases k
      · rw [e1, pow_one, Complex.add_re, Complex.re_ofNat]; exact c1
      · rw [e2, re_e2]; exact c2
    · exact (hne (by simp [μ, Finset.sum_range_succ] at h; linarith)).elim

/-- Nesting certificate of order `4` with explicit weights. -/
private theorem nest4 (τ : ℂ) (μ0 μ1 μ2 μ3 : ℝ) (h0 : 0 ≤ μ0) (h1 : 0 ≤ μ1) (h2 : 0 ≤ μ2)
    (h3 : 0 ≤ μ3) (hs : μ0 + μ1 + μ2 + μ3 = 1) (hne : μ0 ≠ 1)
    (hnest : ‖τ ^ 4 + 2 * τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2
        - ((μ0 : ℂ) + (μ1 : ℂ) * (τ + 2) + (μ2 : ℂ) * (τ ^ 2 + 2 * τ + 2)
          + (μ3 : ℂ) * (τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2))‖ + ‖τ‖ ^ 4
      ≤ μ0 + μ1 * ‖τ‖ + μ2 * ‖τ‖ ^ 2 + μ3 * ‖τ‖ ^ 3)
    (c1 : ‖τ‖ < τ.re + 2) (c2 : ‖τ‖ ^ 2 < τ.re ^ 2 - τ.im ^ 2 + 2 * τ.re + 2)
    (c3 : ‖τ‖ ^ 3 < τ.re ^ 3 - 3 * τ.re * τ.im ^ 2 + 2 * (τ.re ^ 2 - τ.im ^ 2) + 2 * τ.re + 2) :
    OneDisc τ := by
  obtain ⟨e1, e2, e3⟩ := iter_three τ
  have e4 := iter_four τ
  let μ : ℕ → ℝ := fun j =>
    if j = 0 then μ0 else if j = 1 then μ1 else if j = 2 then μ2 else μ3
  have hsC : ∑ j ∈ Finset.range 4, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1
      = (μ0 : ℂ) + (μ1 : ℂ) * (τ + 2) + (μ2 : ℂ) * (τ ^ 2 + 2 * τ + 2)
          + (μ3 : ℂ) * (τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, Function.iterate_zero_apply, e1, e2, e3]
    simp [μ]
  have hsR : ∑ j ∈ Finset.range 4, μ j * ‖τ‖ ^ j
      = μ0 + μ1 * ‖τ‖ + μ2 * ‖τ‖ ^ 2 + μ3 * ‖τ‖ ^ 3 := by
    simp [μ, Finset.sum_range_succ]
  refine (oneDisc_iff_of_nest τ (m := 4) μ ?_ ?_ ?_ ?_).mpr ?_
  · intro j hj _
    interval_cases j <;> simpa [μ]
  · simp [μ, Finset.sum_range_succ]; linarith
  · simp [μ, Finset.sum_range_succ]; linarith
  · rw [hsC, hsR, e4]; exact hnest
  · intro k hk hk'
    rcases hk' with hk4 | ⟨_, h⟩
    · interval_cases k
      · rw [e1, pow_one, Complex.add_re, Complex.re_ofNat]; exact c1
      · rw [e2, re_e2]; exact c2
      · rw [e3, re_e3]; exact c3
    · exact (hne (by simp [μ, Finset.sum_range_succ] at h; linarith)).elim

/-! ### The three families -/

/-- Family A: `-1 < Re τ ≤ -1/2`, order `3`, weights `(r, 1 - r, 0)`, `r = 2 ‖τ‖² (1 + Re τ)`. -/
private theorem famA (τ : ℂ) (ha1 : -1 < τ.re) (ha2 : τ.re ≤ -1 / 2)
    (C2 : τ.im ^ 2 < 1 + τ.re) : OneDisc τ := by
  have hn := normSq_eq τ
  have hρ0 := norm_nonneg τ
  have haρ : 0 ≤ τ.re + ‖τ‖ := by
    linarith [neg_abs_le τ.re, Complex.abs_re_le_norm τ]
  have hn1 : ‖τ‖ ^ 2 < 1 := by nlinarith
  have hr0 : 0 ≤ 2 * ‖τ‖ ^ 2 * (1 + τ.re) := mul_nonneg (by positivity) (by linarith)
  have hr1 : 2 * ‖τ‖ ^ 2 * (1 + τ.re) < 1 := by nlinarith
  have c1 : ‖τ‖ < τ.re + 2 := by nlinarith
  refine nest3 τ (2 * ‖τ‖ ^ 2 * (1 + τ.re)) (1 - 2 * ‖τ‖ ^ 2 * (1 + τ.re)) 0 hr0
    (by linarith) le_rfl (by ring) hr1.ne ?_ c1 ((c2_iff τ).mpr C2)
  have hQ := quad τ
  have hD : τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2
      - (((2 * ‖τ‖ ^ 2 * (1 + τ.re) : ℝ) : ℂ)
        + ((1 - 2 * ‖τ‖ ^ 2 * (1 + τ.re) : ℝ) : ℂ) * (τ + 2)
        + ((0 : ℝ) : ℂ) * (τ ^ 2 + 2 * τ + 2))
      = ((1 + 2 * τ.re : ℝ) : ℂ) * ((1 + τ) * (τ + ((‖τ‖ ^ 2 : ℝ) : ℂ))) := by
    push_cast at hQ ⊢
    linear_combination (1 + τ) * hQ
  rw [hD, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (show 1 + 2 * τ.re ≤ 0 by linarith), norm_cert]
  have hpos : 0 ≤ 2 * ‖τ‖ * ((1 + τ.re) * (τ.re + ‖τ‖) + (1 + τ.re + τ.re ^ 2 - ‖τ‖ ^ 2)) :=
    mul_nonneg (by positivity)
      (add_nonneg (mul_nonneg (by linarith) haρ) (by nlinarith))
  nlinarith [hpos]

/-- Family B: `-1/2 ≤ Re τ ≤ 0`, `P ≥ 0`, order `4`, exact nesting with weights
`(n (1 + 2a), -2a (1 + 2a + n), P, 0)`. -/
private theorem famB (τ : ℂ) (ha2 : -1 / 2 ≤ τ.re) (ha0 : τ.re ≤ 0)
    (hB : ‖τ‖ ^ 2 ≤ 1 + 2 * τ.re + 4 * τ.re ^ 2) (C2 : τ.im ^ 2 < 1 + τ.re)
    (C3 : ‖τ‖ ^ 3 + (2 + 3 * τ.re) * ‖τ‖ ^ 2 < (1 + τ.re) * (2 + 4 * τ.re ^ 2)) :
    OneDisc τ := by
  have hn := normSq_eq τ
  have hρ0 := norm_nonneg τ
  have haρ : 0 ≤ ‖τ‖ - τ.re := by linarith [le_abs_self τ.re, Complex.abs_re_le_norm τ]
  have hn1 : ‖τ‖ ^ 2 < 1 := by nlinarith
  have hρ1 : ‖τ‖ ≤ 1 := by nlinarith
  have c1 : ‖τ‖ < τ.re + 2 := by linarith
  have hμ0 : ‖τ‖ ^ 2 * (1 + 2 * τ.re) < 1 := by nlinarith
  refine nest4 τ (‖τ‖ ^ 2 * (1 + 2 * τ.re)) (-2 * τ.re * (1 + 2 * τ.re + ‖τ‖ ^ 2))
    (1 + 2 * τ.re + 4 * τ.re ^ 2 - ‖τ‖ ^ 2) 0 (mul_nonneg (by positivity) (by linarith))
    (mul_nonneg (by nlinarith) (by nlinarith)) (by linarith) le_rfl (by ring) hμ0.ne ?_
    c1 ((c2_iff τ).mpr C2) ((c3_iff τ).mpr C3)
  have hQ := quad τ
  have hD : τ ^ 4 + 2 * τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2
      - (((‖τ‖ ^ 2 * (1 + 2 * τ.re) : ℝ) : ℂ)
        + ((-2 * τ.re * (1 + 2 * τ.re + ‖τ‖ ^ 2) : ℝ) : ℂ) * (τ + 2)
        + ((1 + 2 * τ.re + 4 * τ.re ^ 2 - ‖τ‖ ^ 2 : ℝ) : ℂ) * (τ ^ 2 + 2 * τ + 2)
        + ((0 : ℝ) : ℂ) * (τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2)) = 0 := by
    push_cast at hQ ⊢
    linear_combination (1 + τ) * (τ + 1 + 2 * (τ.re : ℂ)) * hQ
  rw [hD, norm_zero, zero_add]
  have hpos : 0 ≤ (1 - ‖τ‖) * (2 * ‖τ‖ * (‖τ‖ - τ.re) * (‖τ‖ + 1 + 2 * τ.re)) :=
    mul_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (by positivity) haρ) (by linarith))
  nlinarith [hpos]

/-- Family C: `-1/2 ≤ Re τ ≤ 0`, `P ≤ 0`, order `4`, weights `(r, 1 - r, 0, 0)` with
`r = n ((2a + 1) ^ 2 + 1 - n)`. -/
private theorem famC (τ : ℂ) (ha2 : -1 / 2 ≤ τ.re) (ha0 : τ.re ≤ 0)
    (hC : 1 + 2 * τ.re + 4 * τ.re ^ 2 ≤ ‖τ‖ ^ 2) (C2 : τ.im ^ 2 < 1 + τ.re)
    (C3 : ‖τ‖ ^ 3 + (2 + 3 * τ.re) * ‖τ‖ ^ 2 < (1 + τ.re) * (2 + 4 * τ.re ^ 2)) :
    OneDisc τ := by
  have hn := normSq_eq τ
  have hρ0 := norm_nonneg τ
  have haρ : 0 ≤ τ.re + ‖τ‖ := by
    linarith [neg_abs_le τ.re, Complex.abs_re_le_norm τ]
  have hn1 : ‖τ‖ ^ 2 < 1 := by nlinarith
  have c1 : ‖τ‖ < τ.re + 2 := by nlinarith
  have hw : 0 < (2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2 := by nlinarith [sq_nonneg (2 * τ.re + 1)]
  have hw1 : (2 * τ.re + 1) ^ 2 ≤ 1 := by nlinarith
  have hr0 : 0 ≤ ‖τ‖ ^ 2 * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2) :=
    mul_nonneg (by positivity) hw.le
  have hr1 : ‖τ‖ ^ 2 * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2) < 1 := by
    have : ‖τ‖ ^ 2 * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2) ≤ ‖τ‖ ^ 2 * (2 - ‖τ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [sq_nonneg (1 - ‖τ‖ ^ 2)]
  refine nest4 τ (‖τ‖ ^ 2 * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2))
    (1 - ‖τ‖ ^ 2 * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2)) 0 0 hr0 (by linarith) le_rfl le_rfl
    (by ring) hr1.ne ?_ c1 ((c2_iff τ).mpr C2) ((c3_iff τ).mpr C3)
  have hQ := quad τ
  have hD : τ ^ 4 + 2 * τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2
      - (((‖τ‖ ^ 2 * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2) : ℝ) : ℂ)
        + ((1 - ‖τ‖ ^ 2 * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2) : ℝ) : ℂ) * (τ + 2)
        + ((0 : ℝ) : ℂ) * (τ ^ 2 + 2 * τ + 2)
        + ((0 : ℝ) : ℂ) * (τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2))
      = ((1 + 2 * τ.re + 4 * τ.re ^ 2 - ‖τ‖ ^ 2 : ℝ) : ℂ)
          * ((1 + τ) * (τ + ((‖τ‖ ^ 2 : ℝ) : ℂ))) := by
    push_cast at hQ ⊢
    linear_combination (1 + τ) * (τ + 1 + 2 * (τ.re : ℂ)) * hQ
  rw [hD, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (show 1 + 2 * τ.re + 4 * τ.re ^ 2 - ‖τ‖ ^ 2 ≤ 0 by linarith), norm_cert]
  have hM3 : 0 < (1 + τ.re) * (2 + 4 * τ.re ^ 2) - (2 + 3 * τ.re) * ‖τ‖ ^ 2 - ‖τ‖ ^ 3 := by
    linarith
  have hpos : 0 ≤ ‖τ‖ * (((1 + τ.re) * (2 + 4 * τ.re ^ 2) - (2 + 3 * τ.re) * ‖τ‖ ^ 2
      - ‖τ‖ ^ 3) + (τ.re + ‖τ‖) * ((2 * τ.re + 1) ^ 2 + 1 - ‖τ‖ ^ 2)) :=
    mul_nonneg hρ0 (add_nonneg hM3.le (mul_nonneg haρ hw.le))
  nlinarith [hpos]

/-! ### Main theorems -/

/-- **Exact one-disc region on the closed left half-plane.** For every `τ`, `OneDisc τ` implies
the instances `k = 2` and `k = 3` in real form; for `Re τ ≤ 0` these two imply `OneDisc τ`. -/
theorem oneDisc_iff_of_re_nonpos (τ : ℂ) :
    (OneDisc τ → τ.im ^ 2 < 1 + τ.re ∧
      ‖τ‖ ^ 3 + (2 + 3 * τ.re) * ‖τ‖ ^ 2 < (1 + τ.re) * (2 + 4 * τ.re ^ 2)) ∧
    (τ.re ≤ 0 → τ.im ^ 2 < 1 + τ.re ∧
      ‖τ‖ ^ 3 + (2 + 3 * τ.re) * ‖τ‖ ^ 2 < (1 + τ.re) * (2 + 4 * τ.re ^ 2) → OneDisc τ) := by
  obtain ⟨-, e2, e3⟩ := iter_three τ
  constructor
  · intro H
    have h2 := H 2 (by norm_num)
    have h3 := H 3 (by norm_num)
    rw [e2, re_e2] at h2
    rw [e3, re_e3] at h3
    exact ⟨(c2_iff τ).mp h2, (c3_iff τ).mp h3⟩
  · rintro hre ⟨C2, C3⟩
    have ha1 : -1 < τ.re := by nlinarith [sq_nonneg τ.im]
    rcases le_or_gt τ.re (-1 / 2) with ha | ha
    · exact famA τ ha1 ha C2
    · rcases le_total (‖τ‖ ^ 2) (1 + 2 * τ.re + 4 * τ.re ^ 2) with hB | hC
      · exact famB τ ha.le hre hB C2 C3
      · exact famC τ ha.le hre hC C2 C3

/-- **Hitting criterion.** If `σ lam` lies in the closed left half-plane and its inverse satisfies
the two inequalities of `oneDisc_iff_of_re_nonpos` (multiplied out), the rational starts reaching
`1` or `2` under `mirrorStep lam` are exactly `q = 1` and the solutions of
`4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_re_nonpos {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (hre : (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0)
    (h2 : (σ (AdjoinSimple.gen ℚ lam)).im ^ 2
        < ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4
          + (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2)
    (h3 : ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4
          + 3 * (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2
        < 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 6
          + 2 * (σ (AdjoinSimple.gen ℚ lam)).re * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 4
          + 4 * (σ (AdjoinSimple.gen ℚ lam)).re ^ 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 2
          + 4 * (σ (AdjoinSimple.gen ℚ lam)).re ^ 3) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  set y := σ (AdjoinSimple.gen ℚ lam) with hy
  have hr : 0 < ‖y‖ := by
    rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h] at h2; nlinarith [sq_nonneg y.im]
  have hN : Complex.normSq y = ‖y‖ ^ 2 := (Complex.sq_norm y).symm
  have hre' : y⁻¹.re = y.re / ‖y‖ ^ 2 := by rw [Complex.inv_re, hN]
  have him' : y⁻¹.im = -y.im / ‖y‖ ^ 2 := by rw [Complex.inv_im, hN]
  have hnorm : ‖y⁻¹‖ = ‖y‖⁻¹ := norm_inv y
  have hτre : y⁻¹.re ≤ 0 := by
    rw [hre']; exact div_nonpos_of_nonpos_of_nonneg hre (by positivity)
  have C2 : y⁻¹.im ^ 2 < 1 + y⁻¹.re := by
    rw [hre', him', ← sub_pos]
    have e : 1 + y.re / ‖y‖ ^ 2 - (-y.im / ‖y‖ ^ 2) ^ 2
        = (‖y‖ ^ 4 + y.re * ‖y‖ ^ 2 - y.im ^ 2) / ‖y‖ ^ 4 := by
      field_simp
    rw [e]; exact div_pos (by linarith) (by positivity)
  have C3 : ‖y⁻¹‖ ^ 3 + (2 + 3 * y⁻¹.re) * ‖y⁻¹‖ ^ 2
      < (1 + y⁻¹.re) * (2 + 4 * y⁻¹.re ^ 2) := by
    rw [hre', hnorm, ← sub_pos]
    have e : (1 + y.re / ‖y‖ ^ 2) * (2 + 4 * (y.re / ‖y‖ ^ 2) ^ 2)
          - (‖y‖⁻¹ ^ 3 + (2 + 3 * (y.re / ‖y‖ ^ 2)) * ‖y‖⁻¹ ^ 2)
        = (2 * ‖y‖ ^ 6 + 2 * y.re * ‖y‖ ^ 4 + 4 * y.re ^ 2 * ‖y‖ ^ 2 + 4 * y.re ^ 3
            - (‖y‖ ^ 3 + 2 * ‖y‖ ^ 4 + 3 * y.re * ‖y‖ ^ 2)) / ‖y‖ ^ 6 := by
      field_simp; ring
    rw [e]; exact div_pos (by linarith) (by positivity)
  have H := (oneDisc_iff_of_re_nonpos y⁻¹).2 hτre ⟨C2, C3⟩
  exact mirrorStep_hits_iff_of_oneDisc σ H hre q

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscExact
