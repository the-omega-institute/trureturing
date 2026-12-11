/- GID: D5/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscRegion
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Subdivision/MirrorOneDiscRegion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With h s = tau * s + 2 the one-disc condition says that each image h^k(D) of the closed disc D of radius 1 about 1, the closed disc of radius |tau|^k about h^k(1), lies in the open right half-plane; it is equivalent, for |tau| < 1, to finitely many such checks plus a tail inequality, it holds for all tau in the closed left half-plane of norm rho exactly when rho^3 + 2 rho^2 < 2, it is decided by finitely many checks when h^m(D) lies in a convex combination of the earlier discs, and on the disc |tau + 1/2| <= 1/2 it holds exactly for tau != -1; so a conjugate y of lam with Re y <= 0 and 1 + 2|y| < 2|y|^3, or with Re y <= -1, gives the complete classification of the rational starts that reach 1 or 2. -/

import D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
With `h s = τ * s + 2` and `e k = h^[k] 1`, the one-disc condition `OneDisc τ` of
`MirrorConjugateDisc` is `‖τ‖ ^ k < Re (e k)` for every `k ≥ 1`. Geometrically, `h^[k]` maps the
closed disc `D` of radius `1` about `1` onto the closed disc of radius `‖τ‖ ^ k` about `e k`, and
`OneDisc τ` says that each of these discs lies in the open right half-plane. With `τ = 1 / y` for
a conjugate `y = σ lam`, the frozen `mirrorStep_hits_iff_of_oneDisc` turns `OneDisc τ` and
`Re y ≤ 0` into the complete classification of the rational starts that reach `1` or `2`.

The fixed point `p = 2 / (1 - τ)` of `h` gives `e k - p = τ ^ k * (1 - p)` (`iter_sub_fix`), hence
`Re (e k) ≥ Re p - ‖τ‖ ^ k * ‖1 - p‖`. `exists_tail_iff` turns this into a finite certificate:
finitely many checks below `K` and a tail inequality at `K`, which exists exactly when `‖τ‖ < 1`
and `OneDisc τ`. On the closed left half-plane the checks `k = 1, 2, 3` and the tail at `K = 4`
follow from `‖τ‖ ^ 3 + 2 * ‖τ‖ ^ 2 < 2`; on the imaginary axis this bound is also necessary
(`oneDisc_mul_I_iff`), so it is the exact norm bound (`forall_oneDisc_iff`).

From `h^[k] s - h^[k] s' = τ ^ k * (s - s')`, if `h^[m] D` lies in the convex combination
`∑ μ j • h^[j] D` of the earlier discs, then the margins `M k = Re (e k) - ‖τ‖ ^ k` satisfy
`∑ μ j * M (k + j) ≤ M (k + m)`, and `OneDisc τ` is decided by its first instances
(`oneDisc_iff_of_nest`). For `m = 2` and `μ = (1, 0)` the nesting condition is the disc
`‖τ + 1/2‖ ≤ 1/2`, where `OneDisc τ` holds exactly for `τ ≠ -1` (`oneDisc_iff_ne_of_normSq_le`).
For `τ = 1 / y` this disc is the half-plane `Re y ≤ -1`.
-/

namespace D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion

open IntermediateField Complex Metric Finset
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorLineAddress
open D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc
open scoped Real

/-- The norm bound `ρ ^ 3 + 2 * ρ ^ 2 < 2` forces `ρ < 21 / 25`. -/
private theorem lt_of_cubic_lt (ρ : ℝ) (hτ : ρ ^ 3 + 2 * ρ ^ 2 < 2) : ρ < 21 / 25 := by
  by_contra h
  push Not at h
  have h2 : (21 / 25 : ℝ) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  have h3 : (21 / 25 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
  norm_num at h2 h3
  linarith

/-- The check `k = 1` on the closed left half-plane, in real coordinates. -/
private theorem margin_one (a ρ : ℝ) (ha : -ρ ≤ a)
    (hτ : ρ ^ 3 + 2 * ρ ^ 2 < 2) : ρ < 2 + a := by
  have := lt_of_cubic_lt ρ hτ
  linarith

/-- The check `k = 2` on the closed left half-plane, in real coordinates. -/
private theorem margin_two (a b ρ : ℝ) (hρ0 : 0 ≤ ρ) (hn : ρ ^ 2 = a ^ 2 + b ^ 2)
    (hτ : ρ ^ 3 + 2 * ρ ^ 2 < 2) : ρ ^ 2 < a ^ 2 - b ^ 2 + 2 * a + 2 := by
  have h := lt_of_cubic_lt ρ hτ
  have hn' : ρ ^ 2 < 3 / 4 := by nlinarith
  nlinarith [sq_nonneg (a + 1 / 2)]

/-- The check `k = 3` on the closed left half-plane, in real coordinates. -/
private theorem margin_three (a b ρ : ℝ) (hρ0 : 0 ≤ ρ) (hn : ρ ^ 2 = a ^ 2 + b ^ 2) (ha0 : a ≤ 0)
    (hτ : ρ ^ 3 + 2 * ρ ^ 2 < 2) :
    ρ ^ 3 < a ^ 3 - 3 * a * b ^ 2 + 2 * (a ^ 2 - b ^ 2) + 2 * a + 2 := by
  have hρ := lt_of_cubic_lt ρ hτ
  set n := ρ ^ 2 with hndef
  set t := -a with ht
  have hb : b ^ 2 = n - a ^ 2 := by linarith
  have ht0 : 0 ≤ t := by linarith
  have htρ : t ≤ ρ := by
    have : t ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg b]
    by_contra hc
    push Not at hc
    nlinarith
  have hG : 0 < 2 - 2 * n - ρ * n := by
    have : ρ ^ 3 = ρ * n := by rw [hndef]; ring
    linarith
  have hgoal : a ^ 3 - 3 * a * b ^ 2 + 2 * (a ^ 2 - b ^ 2) + 2 * a + 2 - ρ ^ 3
      = (2 - 2 * n - ρ * n) - t * (2 - 4 * t + 4 * t ^ 2 - 3 * n) := by
    rw [hb, ht]; rw [hndef]; ring
  suffices 0 < (2 - 2 * n - ρ * n) - t * (2 - 4 * t + 4 * t ^ 2 - 3 * n) by linarith
  rcases le_or_gt 2 (3 * n) with h3 | h3
  · have ht1 : t < 1 := by linarith
    have : 2 - 4 * t + 4 * t ^ 2 - 3 * n ≤ 0 := by nlinarith
    nlinarith
  · have hρ56 : ρ < 5 / 6 := by nlinarith
    have hGb : 2 - 2 * n - ρ * n ≥ 2 - 2 * n - 5 / 6 * n := by
      have : 0 ≤ n := by positivity
      nlinarith
    have ht56 : t < 5 / 6 := by linarith
    have hu : 0 < 2 - 3 * n := by linarith
    nlinarith [mul_pos hu (show (0 : ℝ) < 17 / 18 - t by linarith),
      mul_nonneg (sq_nonneg t) (show (0 : ℝ) ≤ 1 - t by linarith)]


/-- The size of the tail at `K = 4`: `ρ ^ 4 * (1 + ρ ^ 2) < 1`. -/
private theorem tail_of_cubic_lt (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hτ : ρ ^ 3 + 2 * ρ ^ 2 < 2) :
    ρ ^ 4 * (1 + ρ ^ 2) < 1 := by
  have hρ := lt_of_cubic_lt ρ hτ
  have h4 : ρ ^ 4 ≤ (21 / 25 : ℝ) ^ 4 := pow_le_pow_left₀ hρ0 hρ.le 4
  have h2 : ρ ^ 2 ≤ (21 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hρ0 hρ.le 2
  calc ρ ^ 4 * (1 + ρ ^ 2) ≤ (21 / 25 : ℝ) ^ 4 * (1 + (21 / 25 : ℝ) ^ 2) := by
        apply mul_le_mul h4 (by linarith) (by positivity) (by positivity)
    _ < 1 := by norm_num

/-- The first three iterates of `h` at `1`. -/
private theorem iterate_one_two_three (τ : ℂ) :
    (fun s : ℂ => τ * s + 2)^[1] 1 = τ + 2 ∧
    (fun s : ℂ => τ * s + 2)^[2] 1 = τ ^ 2 + 2 * τ + 2 ∧
    (fun s : ℂ => τ * s + 2)^[3] 1 = τ ^ 3 + 2 * τ ^ 2 + 2 * τ + 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id] <;> ring

/-- Real part of a square. -/
private theorem re_sq_eq (τ : ℂ) : (τ ^ 2).re = τ.re ^ 2 - τ.im ^ 2 := by
  rw [sq, Complex.mul_re]; ring

/-- Real part of a cube. -/
private theorem re_cube_eq (τ : ℂ) : (τ ^ 3).re = τ.re ^ 3 - 3 * τ.re * τ.im ^ 2 := by
  rw [pow_succ, sq, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring

/-- Real part of a double. -/
private theorem re_two_mul_eq (z : ℂ) : (2 * z).re = 2 * z.re := by simp

/-- Real part of the fixed point `2 / (1 - τ)`. -/
private theorem re_fixedPoint (τ : ℂ) :
    (2 / (1 - τ)).re = 2 * (1 - τ.re) / Complex.normSq (1 - τ) := by
  simp [Complex.div_re]

/-- A certificate gives `OneDisc τ`: the checks below `K` are given, and for `k ≥ K` the
identity `e k - p = τ ^ k * (1 - p)` and the tail inequality give the check. -/
private theorem oneDisc_of_certificate (τ : ℂ) (hτ : ‖τ‖ ≤ 1) (hτ1 : τ ≠ 1) (K : ℕ)
    (hsmall : ∀ k : ℕ, 1 ≤ k → k < K → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re)
    (htail : ‖τ‖ ^ K * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re) : OneDisc τ := by
  intro k hk
  rcases lt_or_ge k K with hkK | hKk
  · exact hsmall k hk hkK
  set p : ℂ := 2 / (1 - τ) with hp
  have e := iter_sub_fix τ 1 hτ1 k
  rw [← hp] at e
  have hre : ((fun s : ℂ => τ * s + 2)^[k] 1).re = p.re + (τ ^ k * (1 - p)).re := by
    rw [← Complex.add_re, ← e]; ring_nf
  have hle : -‖τ ^ k * (1 - p)‖ ≤ (τ ^ k * (1 - p)).re := by
    have := Complex.abs_re_le_norm (τ ^ k * (1 - p))
    linarith [neg_abs_le (τ ^ k * (1 - p)).re]
  rw [norm_mul, norm_pow] at hle
  have hpow : ‖τ‖ ^ k ≤ ‖τ‖ ^ K := pow_le_pow_of_le_one (norm_nonneg _) hτ hKk
  have hm : ‖τ‖ ^ k * ‖1 - p‖ ≤ ‖τ‖ ^ K * ‖1 - p‖ :=
    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  rw [hre]
  nlinarith

/-- Finite certificate. `OneDisc τ` with `‖τ‖ < 1` is exactly the existence of a `K`
with the finite checks below `K` and the tail inequality at `K`. -/
theorem exists_tail_iff (τ : ℂ) :
    (∃ K : ℕ, (∀ k : ℕ, 1 ≤ k → k < K → ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re) ∧
        ‖τ‖ ^ K * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re) ↔
      ‖τ‖ < 1 ∧ OneDisc τ := by
  have hn : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  constructor
  · rintro ⟨K, hs, ht⟩
    have hlt : ‖τ‖ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ ‖τ‖ ^ K := one_le_pow₀ hge
      have hp1 : 1 < (2 / (1 - τ)).re := by nlinarith [norm_nonneg (1 - 2 / (1 - τ))]
      rw [re_fixedPoint] at hp1
      have hN : 0 < Complex.normSq (1 - τ) := by
        rcases (Complex.normSq_nonneg (1 - τ)).lt_or_eq with h | h
        · exact h
        · rw [← h, div_zero] at hp1; norm_num at hp1
      rw [lt_div_iff₀ hN, Complex.normSq_apply] at hp1
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at hp1
      nlinarith
    have hτ1 : τ ≠ 1 := by
      intro h; rw [h, norm_one] at hlt; exact lt_irrefl _ hlt
    exact ⟨hlt, oneDisc_of_certificate τ hlt.le hτ1 K hs ht⟩
  · rintro ⟨hlt, hD⟩
    have ha : τ.re < 1 := lt_of_le_of_lt (Complex.re_le_norm τ) hlt
    have h1 : (1 : ℂ) - τ ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hN : 0 < Complex.normSq (1 - τ) := Complex.normSq_pos.mpr h1
    have hp : 0 < (2 / (1 - τ)).re := by
      rw [re_fixedPoint]; exact div_pos (by linarith) hN
    have hc : 0 < (2 / (1 - τ)).re / (1 + ‖1 - 2 / (1 - τ)‖) := div_pos hp (by positivity)
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hc hlt
    refine ⟨K, fun k hk _ => hD k hk, ?_⟩
    rwa [lt_div_iff₀ (by positivity)] at hK

/-- Pointwise form: on the closed left half-plane, `‖τ‖ ^ 3 + 2 * ‖τ‖ ^ 2 < 2` implies
`OneDisc τ`. The cases `k = 1, 2, 3` are checked directly, the tail goes through `exists_tail_iff`
with `K = 4`. -/
private theorem oneDisc_of_re_nonpos (τ : ℂ) (hre : τ.re ≤ 0)
    (hτ : ‖τ‖ ^ 3 + 2 * ‖τ‖ ^ 2 < 2) : OneDisc τ := by
  have hρ0 : 0 ≤ ‖τ‖ := norm_nonneg τ
  have hn : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have ha : -‖τ‖ ≤ τ.re := (abs_le.mp (Complex.abs_re_le_norm τ)).1
  obtain ⟨e1, e2, e3⟩ := iterate_one_two_three τ
  have hsmall : ∀ k : ℕ, 1 ≤ k → k < 4 →
      ‖τ‖ ^ k < ((fun s : ℂ => τ * s + 2)^[k] 1).re := by
    intro k hk hk4
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
    · rw [e1, pow_one]
      simp only [Complex.add_re, Complex.re_ofNat]
      linarith [margin_one τ.re ‖τ‖ ha hτ]
    · rw [e2]
      simp only [Complex.add_re, Complex.re_ofNat, re_two_mul_eq, re_sq_eq]
      linarith [margin_two τ.re τ.im ‖τ‖ hρ0 hn hτ]
    · rw [e3]
      simp only [Complex.add_re, Complex.re_ofNat, re_two_mul_eq, re_sq_eq, re_cube_eq]
      linarith [margin_three τ.re τ.im ‖τ‖ hρ0 hn hre hτ]
  have hτ1 : τ ≠ 1 := by
    intro h; rw [h] at hre; norm_num at hre
  have h1 : (1 : ℂ) - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτ1)
  have hu : 0 < ‖1 - τ‖ := norm_pos_iff.mpr h1
  have hnp : ‖1 - 2 / (1 - τ)‖ = ‖1 + τ‖ / ‖1 - τ‖ := by
    have e : 1 - 2 / (1 - τ) = -(1 + τ) / (1 - τ) := by
      field_simp; ring
    rw [e, norm_div, norm_neg]
  have hre' : (2 / (1 - τ)).re = 2 * (1 - τ.re) / ‖1 - τ‖ ^ 2 := by
    rw [re_fixedPoint, Complex.sq_norm]
  have hm : ‖1 - τ‖ ^ 2 = 1 - 2 * τ.re + ‖τ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hn]; simp; ring
  have huv : ‖1 - τ‖ * ‖1 + τ‖ ≤ 1 + ‖τ‖ ^ 2 := by
    rw [← norm_mul]
    have : (1 - τ) * (1 + τ) = 1 - τ ^ 2 := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]
  have htail : ‖τ‖ ^ 4 * (1 + ‖1 - 2 / (1 - τ)‖) < (2 / (1 - τ)).re := by
    rw [hnp, hre', lt_div_iff₀ (by positivity)]
    have e : ‖τ‖ ^ 4 * (1 + ‖1 + τ‖ / ‖1 - τ‖) * ‖1 - τ‖ ^ 2
        = ‖τ‖ ^ 4 * (‖1 - τ‖ ^ 2 + ‖1 - τ‖ * ‖1 + τ‖) := by
      field_simp
    rw [e, hm]
    have hx := tail_of_cubic_lt ‖τ‖ hρ0 hτ
    have hx0 : 0 ≤ ‖τ‖ ^ 4 := pow_nonneg hρ0 4
    have hx1 : ‖τ‖ ^ 4 < 1 := by nlinarith [sq_nonneg ‖τ‖]
    nlinarith [mul_le_mul_of_nonneg_left huv hx0,
      mul_nonneg (show 0 ≤ -τ.re by linarith) (show 0 ≤ 1 - ‖τ‖ ^ 4 by linarith)]
  exact ((exists_tail_iff τ).mp ⟨4, hsmall, htail⟩).2

/-- On the imaginary axis, `OneDisc (ρ * I)` holds exactly when `|ρ| ^ 3 + 2 * ρ ^ 2 < 2`; the
check `k = 3` is the bound itself. -/
theorem oneDisc_mul_I_iff (ρ : ℝ) : OneDisc ((ρ : ℂ) * Complex.I) ↔ |ρ| ^ 3 + 2 * ρ ^ 2 < 2 := by
  have hnorm : ‖(ρ : ℂ) * Complex.I‖ = |ρ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  constructor
  · intro H
    have h3 := H 3 (by norm_num)
    rw [(iterate_one_two_three _).2.2, hnorm] at h3
    simp only [Complex.add_re, Complex.re_ofNat, re_two_mul_eq, re_sq_eq, re_cube_eq] at h3
    simp at h3
    linarith
  · intro h
    refine oneDisc_of_re_nonpos _ (by simp) ?_
    rw [hnorm, sq_abs]
    exact h

/-- The norm bound on the closed left half-plane. Every `τ` with `Re τ ≤ 0` and
`‖τ‖ = ρ` satisfies `OneDisc τ` exactly when `ρ ^ 3 + 2 * ρ ^ 2 < 2`. -/
theorem forall_oneDisc_iff (ρ : ℝ) :
    (∀ τ : ℂ, τ.re ≤ 0 → ‖τ‖ = ρ → OneDisc τ) ↔ ρ ^ 3 + 2 * ρ ^ 2 < 2 := by
  constructor
  · intro H
    rcases lt_or_ge ρ 0 with hρ | hρ
    · nlinarith [mul_nonneg (sq_nonneg (ρ + 4 / 3)) (show (0 : ℝ) ≤ 2 / 3 - ρ by linarith)]
    · have hnorm : ‖(ρ : ℂ) * Complex.I‖ = ρ := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hρ]
      have h := (oneDisc_mul_I_iff ρ).mp (H _ (by simp) hnorm)
      rwa [abs_of_nonneg hρ] at h
  · intro h τ hre hn
    exact oneDisc_of_re_nonpos τ hre (by rw [hn]; exact h)

/-- From `1 + 2 * ‖y‖ < 2 * ‖y‖ ^ 3` and `Re y ≤ 0`: `OneDisc y⁻¹`. -/
private theorem oneDisc_inv_of_left (y : ℂ) (hre : y.re ≤ 0)
    (hn : 1 + 2 * ‖y‖ < 2 * ‖y‖ ^ 3) : OneDisc y⁻¹ := by
  have hy : 0 < ‖y‖ := by
    rcases (norm_nonneg y).lt_or_eq with h | h
    · exact h
    · rw [← h] at hn; norm_num at hn
  refine (forall_oneDisc_iff ‖y⁻¹‖).mpr ?_ _ ?_ rfl
  · rw [norm_inv]
    have e : ‖y‖⁻¹ ^ 3 + 2 * ‖y‖⁻¹ ^ 2 = (1 + 2 * ‖y‖) / ‖y‖ ^ 3 := by
      field_simp
    rw [e, div_lt_iff₀ (pow_pos hy 3)]
    linarith
  · rw [Complex.inv_re]
    exact div_nonpos_of_nonpos_of_nonneg hre (Complex.normSq_nonneg y)

/-- Left half-plane criterion. If `σ lam` lies in the closed left half-plane and
`1 + 2 * ‖σ lam‖ < 2 * ‖σ lam‖ ^ 3`, the rational starts reaching `1` or `2` under
`mirrorStep lam` are exactly `q = 1` and the solutions of `4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_left {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (hre : (σ (AdjoinSimple.gen ℚ lam)).re ≤ 0)
    (hn : 1 + 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ < 2 * ‖σ (AdjoinSimple.gen ℚ lam)‖ ^ 3) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 :=
  mirrorStep_hits_iff_of_oneDisc σ (oneDisc_inv_of_left _ hre hn) hre q

/-- Iterates of `h` contract differences by `τ ^ k`. -/
private theorem iterate_sub_iterate (τ s s' : ℂ) (k : ℕ) :
    (fun s : ℂ => τ * s + 2)^[k] s - (fun s : ℂ => τ * s + 2)^[k] s' = τ ^ k * (s - s') := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [pow_succ]
    linear_combination τ * ih

/-- Weighted margin inequality: with `M j = (e j).re - ‖τ‖ ^ j` and weights summing to `1`,
`∑ j < m, μ j * M (k + j) ≤ M (k + m)` under the convex nesting condition. -/
private theorem weighted_margin_le (τ : ℂ) {m : ℕ} (μ : ℕ → ℝ)
    (hsum : ∑ j ∈ Finset.range m, μ j = 1)
    (hnest : ‖(fun s : ℂ => τ * s + 2)^[m] 1
          - ∑ j ∈ Finset.range m, (μ j : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1‖ + ‖τ‖ ^ m
        ≤ ∑ j ∈ Finset.range m, μ j * ‖τ‖ ^ j) (k : ℕ) :
    ∑ j ∈ Finset.range m, μ j * (((fun s : ℂ => τ * s + 2)^[k + j] 1).re - ‖τ‖ ^ (k + j)) ≤
      ((fun s : ℂ => τ * s + 2)^[k + m] 1).re - ‖τ‖ ^ (k + m) := by
  set e := fun j : ℕ => (fun s : ℂ => τ * s + 2)^[j] 1 with he
  have hj : ∀ j, e (k + j) = e k + τ ^ k * (e j - 1) := by
    intro j
    have := iterate_sub_iterate τ ((fun s : ℂ => τ * s + 2)^[j] 1) 1 k
    simp only [he]
    rw [Function.iterate_add_apply]
    linear_combination this
  have hsumC : ∑ j ∈ Finset.range m, (μ j : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  set D := e m - ∑ j ∈ Finset.range m, (μ j : ℂ) * e j with hD
  have hexp : ∑ j ∈ Finset.range m, (μ j : ℂ) * e (k + j) =
      e k * ∑ j ∈ Finset.range m, (μ j : ℂ) +
        τ ^ k * (∑ j ∈ Finset.range m, (μ j : ℂ) * e j - ∑ j ∈ Finset.range m, (μ j : ℂ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hj j]; ring
  have key : e (k + m) = ∑ j ∈ Finset.range m, (μ j : ℂ) * e (k + j) + τ ^ k * D := by
    rw [hexp, hsumC, hj m, hD]; ring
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
  show ∑ j ∈ Finset.range m, μ j * ((e (k + j)).re - ‖τ‖ ^ (k + j)) ≤
    (e (k + m)).re - ‖τ‖ ^ (k + m)
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Nonnegative weights with positive total against positive values give a positive sum. -/
private theorem weighted_sum_pos (s : Finset ℕ) (μ x : ℕ → ℝ) (hμ : ∀ j ∈ s, 0 ≤ μ j)
    (hx : ∀ j ∈ s, 0 < x j) (hs : 0 < ∑ j ∈ s, μ j) : 0 < ∑ j ∈ s, μ j * x j := by
  have hex : ∃ j ∈ s, 0 < μ j := by
    by_contra hc
    push Not at hc
    have := Finset.sum_nonpos hc
    linarith
  obtain ⟨j, hj, hμj⟩ := hex
  exact Finset.sum_pos' (fun i hi => mul_nonneg (hμ i hi) (hx i hi).le)
    ⟨j, hj, mul_pos hμj (hx j hj)⟩

/-- Nesting criterion. If the disc `h^[m] (D)` lies in the convex combination
`∑ j < m, μ j • h^[j] (D)` of the earlier discs (`D` the closed unit disc about `1`), then
`OneDisc τ` is decided by its instances `k < m`, together with `k = m` when `μ 0 = 1`. -/
theorem oneDisc_iff_of_nest (τ : ℂ) {m : ℕ} (μ : ℕ → ℝ)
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
          have step := weighted_margin_le τ μ hsum hnest 0
          rw [Finset.sum_range_succ'] at step hsum
          simp only [zero_add, Function.iterate_zero, id_eq, Complex.one_re, pow_zero,
            sub_self, mul_zero, add_zero] at step
          have hnn : 0 ≤ ∑ i ∈ Finset.range m', μ (i + 1) :=
            Finset.sum_nonneg fun i hi => hμ (i + 1) (by simp at hi; omega)
          have hpos := weighted_sum_pos (Finset.range m') (fun i => μ (i + 1))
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
        have step := weighted_margin_le τ μ hsum hnest k
        rw [show k + m = n by omega] at step
        have hpos := weighted_sum_pos (Finset.range m) μ
          (fun j => ((fun s : ℂ => τ * s + 2)^[k + j] 1).re - ‖τ‖ ^ (k + j))
          (fun j hj => hμ j (by simpa using hj))
          (fun j hj => by
            simp at hj
            have := ih (k + j) (by omega) (by omega)
            exact sub_pos.mpr this)
          (by rw [hsum]; norm_num)
        linarith

/-- On the closed disc `‖τ + 1/2‖ ≤ 1/2` (i.e. `‖τ‖ ^ 2 ≤ -Re τ`),
`OneDisc τ` holds exactly when `τ ≠ -1`. -/
theorem oneDisc_iff_ne_of_normSq_le (τ : ℂ) (h : ‖τ‖ ^ 2 ≤ -τ.re) : OneDisc τ ↔ τ ≠ -1 := by
  obtain ⟨e1, e2, -⟩ := iterate_one_two_three τ
  constructor
  · rintro H rfl
    have := H 1 le_rfl
    rw [e1] at this
    norm_num at this
  · intro hne
    have hn : ‖τ‖ ^ 2 = τ.re ^ 2 + τ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hρ0 : 0 ≤ ‖τ‖ := norm_nonneg τ
    have ha0 : τ.re ≤ 0 := by nlinarith [sq_nonneg ‖τ‖]
    have ha1 : -1 ≤ τ.re := by nlinarith [sq_nonneg τ.im]
    have hρ1 : ‖τ‖ ≤ 1 := by nlinarith
    have ha1' : -1 < τ.re := by
      rcases ha1.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        apply hne
        have hb : τ.im = 0 := by
          have : τ.im ^ 2 ≤ 0 := by rw [← h'] at h; nlinarith
          exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg _))
        apply Complex.ext <;> simp [← h', hb]
    have hnest : ‖(fun s : ℂ => τ * s + 2)^[2] 1 - 1‖ + ‖τ‖ ^ 2 ≤ 1 := by
      rw [e2]
      have : τ ^ 2 + 2 * τ + 2 - 1 = (τ + 1) ^ 2 := by ring
      rw [this, norm_pow, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      nlinarith
    have hs1 : ∑ j ∈ Finset.range 2,
        (((if j = 0 then 1 else 0 : ℝ)) : ℂ) * (fun s : ℂ => τ * s + 2)^[j] 1 = 1 := by
      simp [Finset.sum_range_succ]
    have hs2 : ∑ j ∈ Finset.range 2, (if j = 0 then 1 else 0 : ℝ) * ‖τ‖ ^ j = 1 := by
      simp
    refine (oneDisc_iff_of_nest τ (m := 2) (fun j => if j = 0 then 1 else 0)
      (fun j _ => by split_ifs <;> norm_num) (by simp)
      (by rw [hs1, hs2]; exact hnest)).mpr ?_
    intro k hk hk2
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [e1, pow_one]
      simp only [Complex.add_re, Complex.re_ofNat]
      linarith
    · rw [e2]
      simp only [Complex.add_re, Complex.re_ofNat, re_two_mul_eq, re_sq_eq]
      nlinarith

/-- Half-plane criterion. If `σ lam` lies in the half-plane `Re ≤ -1`, the rational starts
reaching `1` or `2` under `mirrorStep lam` are exactly `q = 1` and the solutions of
`4 * (-2) ^ k * (q - 1) = q + 2`. -/
theorem mirrorStep_hits_iff_of_re_le_neg_one {lam : ℝ} (σ : ℚ⟮lam⟯ →+* ℂ)
    (hre : (σ (AdjoinSimple.gen ℚ lam)).re ≤ -1) (q : ℚ) :
    (∃ n : ℕ, (mirrorStep lam)^[n] (q : ℝ) = 1 ∨ (mirrorStep lam)^[n] (q : ℝ) = 2) ↔
      q = 1 ∨ ∃ k : ℕ, 4 * (-2) ^ k * (q - 1) = q + 2 := by
  set y := σ (AdjoinSimple.gen ℚ lam) with hy
  by_cases hy1 : y = -1
  · have hgen : AdjoinSimple.gen ℚ lam = -1 := by
      apply σ.injective
      rw [← hy, hy1, map_neg, map_one]
    have hl : lam = -1 := by
      have := congrArg (fun x : ℚ⟮lam⟯ => (x : ℝ)) hgen
      simpa [AdjoinSimple.coe_gen] using this
    exact mirrorStep_hits_iff (Or.inl (by linarith)) q
  · have hy0 : y ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hre; linarith
    have hN : 0 < Complex.normSq y := Complex.normSq_pos.mpr hy0
    have hdisc : ‖y⁻¹‖ ^ 2 ≤ -y⁻¹.re := by
      rw [Complex.sq_norm, Complex.normSq_inv, Complex.inv_re, ← neg_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    have hne : y⁻¹ ≠ -1 := by
      intro h'
      apply hy1
      rw [← inv_inv y, h', inv_neg, inv_one]
    have H := (oneDisc_iff_ne_of_normSq_le y⁻¹ hdisc).mpr hne
    exact mirrorStep_hits_iff_of_oneDisc σ H (by linarith) q

end D5.S3.Quantum.AURICOmega.Subdivision.MirrorOneDiscRegion
