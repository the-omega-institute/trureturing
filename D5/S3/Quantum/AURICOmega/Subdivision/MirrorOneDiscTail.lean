/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscTail
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For a complex tau and h(s) = tau s + 2, translating by the fixed point p = 2 / (1 - tau) (tau != 1) conjugates h to multiplication by tau; the condition |tau| < 1 together with the one-disc condition |tau|^k < Re h^k(1) for every k >= 1 is equivalent to a finite certificate, namely a K with the instances 1 <= k < K and the tail inequality |tau|^K (1 + |1 - p|) < Re p; and the instances hold for every k from some index on exactly when |tau| < 1 or tau is a real number at least 1. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
`OneDisc τ` of `MirrorConjugateDisc` asks `‖τ‖ ^ k < Re h^[k] 1` for every `k ≥ 1`, where
`h s = τ * s + 2`; the instance `k` is called the layer `k`. This module describes the tail of the
layers through the fixed point `p = 2 / (1 - τ)` of `h`.

`semiconj_fix` is the one-step conjugacy: `s ↦ s - p` semiconjugates `h` to `s ↦ τ * s`. Each use
of the iterated identity `h^[k] 1 - p = τ ^ k * (1 - p)` is obtained from it at the use site by
Mathlib's `Function.Semiconj.iterate_right` and `mul_left_iterate`.
`exists_tail_iff` shows that `‖τ‖ < 1` together with `OneDisc τ` is decided by finitely many
layers and one tail inequality at the fixed point. `tail_layers_iff` shows that all layers from
some index on hold exactly when `‖τ‖ < 1` or `τ` is a real number `≥ 1`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail

open Complex
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc

/-- **One-step conjugacy at the fixed point.** For `τ ≠ 1`, translating by the fixed point
`p = 2 / (1 - τ)` of `h s = τ * s + 2` turns `h` into multiplication by `τ`:
`h s - p = τ * (s - p)`. -/
theorem semiconj_fix (τ : ℂ) (hτ1 : τ ≠ 1) :
    Function.Semiconj (fun s : ℂ => s - 2 / (1 - τ)) (fun s : ℂ => τ * s + 2)
      (fun s : ℂ => τ * s) := by
  have h1 : (1 : ℂ) - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ1)
  intro s
  field_simp
  ring

/-- For `‖τ‖ < 1` the fixed point has positive real part. -/
private theorem re_fix_pos (τ : ℂ) (hlt : ‖τ‖ < 1) : 0 < (2 / (1 - τ)).re := by
  have ha : τ.re < 1 := lt_of_le_of_lt (Complex.re_le_norm τ) hlt
  have h1 : (1 : ℂ) - τ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have e : (2 / (1 - τ)).re = 2 * (1 - τ.re) / Complex.normSq (1 - τ) := by
    simp [Complex.div_re]
  rw [e]
  exact div_pos (by linarith) (Complex.normSq_pos.mpr h1)

/-- For `1 ≤ ‖τ‖` and `τ ≠ 1` the fixed point has real part at most `1`. -/
private theorem re_fix_le_one (τ : ℂ) (hge : 1 ≤ ‖τ‖) (hτ1 : τ ≠ 1) :
    (2 / (1 - τ)).re ≤ 1 := by
  have h1 : (1 : ℂ) - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ1)
  have hN : 0 < Complex.normSq (1 - τ) := Complex.normSq_pos.mpr h1
  have e : (2 / (1 - τ)).re = 2 * (1 - τ.re) / Complex.normSq (1 - τ) := by
    simp [Complex.div_re]
  have hn : Complex.normSq (1 - τ) = 1 - 2 * τ.re + ‖τ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    ring
  rw [e, div_le_one hN, hn]
  nlinarith

/-- For `‖τ‖ < 1` the tail inequality holds at some index. -/
private theorem exists_tail (τ : ℂ) (hlt : ‖τ‖ < 1) :
    ∃ K : ℕ, ‖τ‖ ^ K * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re := by
  have hc : 0 < (2 / (1 - τ)).re / (1 + ‖1 - 2 / (1 - τ)‖) :=
    div_pos (re_fix_pos τ hlt) (by positivity)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hc hlt
  exact ⟨K, by rwa [lt_div_iff₀ (by positivity)] at hK⟩

/-- The tail inequality at `K` propagates to every `k ≥ K` when `‖τ‖ ≤ 1`. -/
private theorem tail_mono (τ : ℂ) (hτ : ‖τ‖ ≤ 1) {K k : ℕ} (hKk : K ≤ k)
    (ht : ‖τ‖ ^ K * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re) :
    ‖τ‖ ^ k * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re := by
  have hpow : ‖τ‖ ^ k ≤ ‖τ‖ ^ K := pow_le_pow_of_le_one (norm_nonneg _) hτ hKk
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow (by positivity)) ht

/-- The layer `k` from the tail inequality at `k`. -/
private theorem layer_of_tail (τ : ℂ) (hτ1 : τ ≠ 1) (k : ℕ)
    (ht : ‖τ‖ ^ k * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re) :
    ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re := by
  set p : ℂ := 2 / (1 - τ) with hp
  have e : (fun s : ℂ => τ * s + 2)^[k] 1 - p = τ ^ k * (1 - p) := by
    have := (semiconj_fix τ hτ1).iterate_right k 1
    simp only [mul_left_iterate] at this
    exact this
  have hre : ((fun s : ℂ => τ * s + 2)^[k] 1).re = p.re + (τ ^ k * (1 - p)).re := by
    rw [← Complex.add_re, ← e]; ring_nf
  have hle : -‖τ ^ k * (1 - p)‖ ≤ (τ ^ k * (1 - p)).re := by
    have := Complex.abs_re_le_norm (τ ^ k * (1 - p))
    linarith [neg_abs_le (τ ^ k * (1 - p)).re]
  rw [norm_mul, norm_pow] at hle
  rw [hre]
  nlinarith

/-- **Oscillation.** If `τ` is not a nonnegative real number, then for every `w` the sequence
`Re (τ ^ k * w)` is `≤ 0` at some index beyond any `N`. -/
private theorem exists_re_nonpos (τ w : ℂ) (h : τ.im ≠ 0 ∨ τ.re < 0) (N : ℕ) :
    ∃ k, N ≤ k ∧ (τ ^ k * w).re ≤ 0 := by
  have hq : τ ^ 2 = ((2 * τ.re : ℝ) : ℂ) * τ - ((‖τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.add_conj, Complex.sq_norm, ← Complex.mul_conj]; ring
  have hn0 : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    linarith [Complex.sq_norm_sub_sq_re τ]
  by_contra hc
  push Not at hc
  set a := τ.re with ha
  set b := τ.im with hb
  set n := ‖τ‖ ^ 2 with hnd
  set x : ℕ → ℝ := fun k => (τ ^ k * w).re with hxd
  have hx : ∀ k, N ≤ k → 0 < x k := hc
  have hrec : ∀ k, x (k + 2) = 2 * a * x (k + 1) - n * x k := by
    intro k
    have e : τ ^ (k + 2) * w
        = ((2 * a : ℝ) : ℂ) * (τ ^ (k + 1) * w) - ((n : ℝ) : ℂ) * (τ ^ k * w) := by
      linear_combination τ ^ k * w * hq
    simp only [hxd]
    rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  -- a uniform lower bound `c` for `(r - a) ^ 2 + b ^ 2` over `r > 0`
  obtain ⟨c, hc0, hcr⟩ : ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → c ≤ (r - a) ^ 2 + b ^ 2 := by
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact ⟨a ^ 2, by nlinarith, fun r hr => by nlinarith [sq_nonneg b]⟩
    · have hb0 : b ≠ 0 := by
        rcases h with h | h
        · exact h
        · exact absurd h (not_lt.mpr ha0)
      exact ⟨b ^ 2, by positivity, fun r _ => by nlinarith [sq_nonneg (r - a)]⟩
  set r : ℕ → ℝ := fun k => x (k + 1) / x k with hrd
  have hr : ∀ k, N ≤ k → 0 < r k := fun k hk => div_pos (hx (k + 1) (by omega)) (hx k hk)
  have hstep : ∀ k, N ≤ k → r (k + 1) = r k - ((r k - a) ^ 2 + b ^ 2) / r k := by
    intro k hk
    have h0 := hx k hk
    have h1 := hx (k + 1) (by omega)
    simp only [hrd]
    rw [show k + 1 + 1 = k + 2 by omega, hrec k, hn0]
    field_simp
    ring
  set R := r N with hR
  have hR0 : 0 < R := hr N le_rfl
  have hbound : ∀ j : ℕ, r (N + j) ≤ R - j * c / R := by
    intro j
    induction j with
    | zero => simp [hR]
    | succ j ih =>
      have hrj := hr (N + j) (by omega)
      have hrjR : r (N + j) ≤ R := by
        have : 0 ≤ (j : ℝ) * c / R := by positivity
        linarith
      have h1 : c / R ≤ ((r (N + j) - a) ^ 2 + b ^ 2) / r (N + j) :=
        le_trans (div_le_div_of_nonneg_left hc0.le hrj hrjR)
          (div_le_div_of_nonneg_right (hcr _ hrj) hrj.le)
      rw [show N + (j + 1) = N + j + 1 by omega, hstep (N + j) (by omega)]
      push_cast
      have e : R - (j + 1) * c / R = R - j * c / R - c / R := by ring
      rw [e]
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (R ^ 2 / c)
  have hpos := hr (N + j) (by omega)
  have hb := hbound j
  have : R < j * c / R := by
    rw [div_lt_iff₀ hc0] at hj
    rw [lt_div_iff₀ hR0]
    nlinarith
  linarith

/-- **Finite tail certificate.** `‖τ‖ < 1` together with `OneDisc τ` is exactly the existence of a
`K` with the layers `1 ≤ k < K` and the tail inequality `‖τ‖ ^ K * (1 + ‖1 - p‖) < Re p` at the
fixed point `p = 2 / (1 - τ)`. -/
theorem exists_tail_iff (τ : ℂ) :
    (∃ K : ℕ, (∀ k : ℕ, 1 ≤ k → k < K → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re) ∧
        ‖τ‖ ^ K * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re) ↔
      ‖τ‖ < 1 ∧ OneDisc τ := by
  constructor
  · rintro ⟨K, hs, ht⟩
    have hlt : ‖τ‖ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ ‖τ‖ ^ K := one_le_pow₀ hge
      have hp1 : 1 + ‖1 - 2 / (1 - τ)‖ < (2 / (1 - τ)).re := by
        nlinarith [norm_nonneg (1 - 2 / (1 - τ))]
      have hq : (2 / (1 - τ)).re ≤ 1 + ‖1 - 2 / (1 - τ)‖ := by
        have := Complex.abs_re_le_norm (1 - 2 / (1 - τ))
        rw [Complex.sub_re, Complex.one_re] at this
        linarith [neg_abs_le (1 - (2 / (1 - τ)).re)]
      linarith
    have hτ1 : τ ≠ 1 := by
      intro h; rw [h, norm_one] at hlt; exact lt_irrefl _ hlt
    refine ⟨hlt, fun k hk => ?_⟩
    rcases lt_or_ge k K with hkK | hKk
    · exact hs k hk hkK
    · exact layer_of_tail τ hτ1 k (tail_mono τ hlt.le hKk ht)
  · rintro ⟨hlt, hD⟩
    obtain ⟨K, hK⟩ := exists_tail τ hlt
    exact ⟨K, fun k hk _ => hD k hk, hK⟩

/-- **Eventual layers.** All layers from some index on hold exactly when `‖τ‖ < 1`, or `τ` is a
real number `≥ 1`. -/
theorem tail_layers_iff (τ : ℂ) :
    (∃ N : ℕ, ∀ k : ℕ, N ≤ k → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re) ↔
      ‖τ‖ < 1 ∨ (τ.im = 0 ∧ 1 ≤ τ.re) := by
  constructor
  · rintro ⟨N, hN⟩
    by_cases hlt : ‖τ‖ < 1
    · exact Or.inl hlt
    right
    push Not at hlt
    by_contra hne
    have hor : τ.im ≠ 0 ∨ τ.re < 0 := by
      by_cases hb : τ.im = 0
      · right
        have ha : τ.re < 1 := by
          by_contra h; push Not at h; exact hne ⟨hb, h⟩
        have hn : ‖τ‖ ^ 2 = τ.re ^ 2 := by
          linarith [Complex.sq_norm_sub_sq_re τ, sq_eq_zero_iff.mpr hb]
        nlinarith
      · exact Or.inl hb
    have hτ1 : τ ≠ 1 := by
      intro h; apply hne; rw [h]; simp
    obtain ⟨k, hk, hkre⟩ := exists_re_nonpos τ (1 - 2 / (1 - τ)) hor N
    set p : ℂ := 2 / (1 - τ) with hp
    have e : (fun s : ℂ => τ * s + 2)^[k] 1 - p = τ ^ k * (1 - p) := by
      have := (semiconj_fix τ hτ1).iterate_right k 1
      simp only [mul_left_iterate] at this
      exact this
    have hre : ((fun s : ℂ => τ * s + 2)^[k] 1).re = p.re + (τ ^ k * (1 - p)).re := by
      rw [← Complex.add_re, ← e]; ring_nf
    have hp1 := re_fix_le_one τ hlt hτ1
    have hpow : 1 ≤ ‖τ‖ ^ k := one_le_pow₀ hlt
    have := hN k hk
    rw [hre] at this
    linarith
  · rintro (hlt | ⟨hb, ha⟩)
    · have hτ1 : τ ≠ 1 := by
        intro h; rw [h, norm_one] at hlt; exact lt_irrefl _ hlt
      obtain ⟨N, hK⟩ := exists_tail τ hlt
      exact ⟨N, fun k hk => layer_of_tail τ hτ1 k (tail_mono τ hlt.le hk hK)⟩
    · have hτ : τ = ((-(-τ.re) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hb]
      have hD : OneDisc τ := by
        rw [hτ]; exact (oneDisc_neg_real_iff (-τ.re)).mpr (by linarith)
      exact ⟨1, fun k hk => hD k hk⟩

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscTail
