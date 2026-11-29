/- GID: D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/SquareResonanceTail
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/SquareResonanceTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform power saving for the weighted square resonances of Jacobi polynomial moments. -/

module

public import Mathlib.Algebra.Group.Even
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import OmegaBuild.Commands

/-! # Weighted square resonance tails -/

compile_only_with_mathlib

set_option autoImplicit false

open Finset

private theorem exists_eq_mul_sq_of_isSquare_mul {a b : ℕ} (ha : 0 < a) (h : IsSquare (a * b)) :
    ∃ (v : ℕ × ℕ × ℕ), v.1 * v.2.1 ^ 2 = a ∧ v.1 * v.2.2 ^ 2 = b := by
  obtain ⟨l, r, hl, hr, hrl, hfree⟩ := Nat.sq_mul_squarefree_of_pos ha
  obtain ⟨q, hq⟩ := h.exists_sq
  have hrq : r ^ 2 ∣ q ^ 2 := ⟨l * b, by rw [← hq, ← hrl, mul_assoc]⟩
  obtain ⟨u, hu⟩ := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp hrq
  have hlu : l * b = u ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hr 2)
    calc
      r ^ 2 * (l * b) = q ^ 2 := by rw [← mul_assoc, hrl, hq]
      _ = r ^ 2 * u ^ 2 := by rw [hu, mul_pow]
  obtain ⟨s, hs⟩ := (hfree.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
    (hlu ▸ dvd_mul_right l b)
  refine ⟨(l, r, s), (mul_comm _ _).trans hrl, ?_⟩
  apply Nat.mul_left_cancel hl
  calc
    l * (l * s ^ 2) = u ^ 2 := by rw [hs, mul_pow, pow_two l, mul_assoc]
    _ = l * b := hlu.symm

private theorem exists_sum_square_rpow_le {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ A > (0 : ℝ), ∀ (k : ℕ), 0 < k → ∀ P : Finset (ℕ × ℕ),
      (∀ p ∈ P, 0 < p.1 ∧ IsSquare (k * (p.1 * p.2))) →
      (∑ p ∈ P, (↑(p.1 * p.2) : ℝ) ^ (-σ)) ≤ (k : ℝ) ^ σ * A := by
  classical
  let f (n : ℕ) : ℝ := (n : ℝ) ^ (-2 * σ)
  let F (v : ℕ × ℕ × ℕ) : ℝ := f v.1 * (f v.2.1 * f v.2.2)
  have hf : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hf₀ : 0 ≤ f := fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hF₀ : ∀ v, 0 ≤ F v := fun v ↦ mul_nonneg (hf₀ _) (mul_nonneg (hf₀ _) (hf₀ _))
  have hF : Summable F :=
    hf.mul_of_nonneg (hf.mul_of_nonneg hf hf₀ hf₀) hf₀ (fun v ↦ mul_nonneg (hf₀ _) (hf₀ _))
  have htotal : 0 ≤ ∑' v, F v := tsum_nonneg hF₀
  refine ⟨1 + ∑' v, F v, by linarith, ?_⟩
  intro k hk P hP
  have hrepr (p : P) : ∃ v : ℕ × ℕ × ℕ, v.1 * v.2.1 ^ 2 = k * p.val.1 ∧
      v.1 * v.2.2 ^ 2 = p.val.2 :=
    exists_eq_mul_sq_of_isSquare_mul (Nat.mul_pos hk (hP p p.property).1)
      (by simpa only [mul_assoc] using (hP p p.property).2)
  choose repr hr hs using hrepr
  have hinj : Function.Injective repr := by
    intro p q hpq
    apply Subtype.ext
    apply Prod.ext
    · exact Nat.mul_left_cancel hk ((hr p).symm.trans (hpq ▸ hr q))
    · exact (hs p).symm.trans (hpq ▸ hs q)
  have hweight (p : P) :
      (↑(p.val.1 * p.val.2) : ℝ) ^ (-σ) = (k : ℝ) ^ σ * F (repr p) := by
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hprod : (k : ℝ) * (↑(p.val.1 * p.val.2) : ℝ) =
        ((repr p).1 * ((repr p).2.1 * (repr p).2.2) : ℕ) ^ (2 : ℕ) := by
      exact_mod_cast (calc
        k * (p.val.1 * p.val.2) = (k * p.val.1) * p.val.2 := (mul_assoc _ _ _).symm
        _ = _ := by rw [← hr p, ← hs p]; ring)
    have hscale : (k : ℝ) ^ (-σ) * (↑(p.val.1 * p.val.2) : ℝ) ^ (-σ) = F (repr p) := by
      rw [← Real.mul_rpow hk'.le (by positivity), hprod, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      simp only [Nat.cast_ofNat, Nat.cast_mul, mul_neg, neg_mul, F, f]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [← hscale, ← mul_assoc, ← Real.rpow_add hk', add_neg_cancel, Real.rpow_zero, one_mul]
  calc
    _ = ∑ p ∈ P.attach, (↑(p.val.1 * p.val.2) : ℝ) ^ (-σ) := (sum_attach _ _).symm
    _ = (k : ℝ) ^ σ * ∑ v ∈ P.attach.image repr, F v := by
      rw [sum_image hinj.injOn, mul_sum]
      exact sum_congr rfl fun p _ ↦ hweight p
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hF.sum_le_tsum _ (fun v _ ↦ hF₀ v)).trans (by linarith)) (by positivity)

/-- For `0 ≤ γ < 2σ - 1`, the square-resonant part of the Jacobi second moment
with power weights is at most `C * Y ^ (-γ)` for every finite set of naturals at least `Y > 0`.
The constant depends only on `σ` and `γ`. -/
public theorem sum_squareResonance_rpow_tail_le {σ γ : ℝ} (hγ : 0 ≤ γ)
    (hγσ : γ < 2 * σ - 1) :
    ∃ C > (0 : ℝ), ∀ Y : ℝ, 0 < Y → ∀ S : Finset ℕ, (∀ n ∈ S, Y ≤ (n : ℝ)) →
      (∑ p ∈ (S ×ˢ S).filter
        (fun p ↦ IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2))),
        (↑(p.1 * p.2) : ℝ) ^ (-σ)) ≤ C * Y ^ (-γ) := by
  classical
  let τ := σ - γ / 2
  have hτ : 1 / 2 < τ := by dsimp [τ]; linarith
  obtain ⟨A, hA, hbound⟩ := exists_sum_square_rpow_le hτ
  refine ⟨(1 + (2 : ℝ) ^ τ) * A, by positivity, ?_⟩
  intro Y hY₀ S hS
  let R₁ (p : ℕ × ℕ) := IsSquare (p.1 * p.2)
  let R₂ (p : ℕ × ℕ) := IsSquare (2 * (p.1 * p.2))
  let R := (S ×ˢ S).filter (fun p ↦ R₁ p ∨ R₂ p)
  let w (p : ℕ × ℕ) : ℝ := (↑(p.1 * p.2) : ℝ) ^ (-τ)
  have hn {p : ℕ × ℕ} (hp : p ∈ S ×ˢ S) : 0 < p.1 := by
    exact_mod_cast hY₀.trans_le (hS _ (mem_product.mp hp).1)
  have hcut (p : ℕ × ℕ) (hp : p ∈ R) :
      (↑(p.1 * p.2) : ℝ) ^ (-σ) ≤ Y ^ (-γ) * w p := by
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
    have hprod : Y * Y ≤ (↑(p.1 * p.2) : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul (hS _ hp₁) (hS _ hp₂) hY₀.le (Nat.cast_nonneg _)
    have hprod₀ : 0 < (↑(p.1 * p.2) : ℝ) := (mul_pos hY₀ hY₀).trans_le hprod
    have hpow : (Y * Y) ^ (-(γ / 2)) = Y ^ (-γ) := by
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hY₀.le]
      congr 1
      push_cast
      ring
    rw [show -σ = -(γ / 2) + -τ by dsimp [τ]; ring, Real.rpow_add hprod₀]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_nonpos (mul_pos hY₀ hY₀) hprod (by linarith)).trans_eq hpow)
      (by positivity)
  have h₁ : (∑ p ∈ (S ×ˢ S).filter R₁, w p) ≤ A := by
    simpa only [Nat.cast_one, Real.one_rpow, one_mul] using
      hbound 1 Nat.one_pos _ (fun p hp ↦
        ⟨hn (mem_filter.mp hp).1, by simpa only [one_mul] using (mem_filter.mp hp).2⟩)
  have h₂ : (∑ p ∈ (S ×ˢ S).filter R₂, w p) ≤ (2 : ℝ) ^ τ * A := by
    simpa only [Nat.cast_ofNat] using
      hbound 2 (by decide) _ (fun p hp ↦ ⟨hn (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have hsum : (∑ p ∈ R, w p) ≤ (1 + (2 : ℝ) ^ τ) * A := by
    calc
      _ ≤ (∑ p ∈ (S ×ˢ S).filter R₁, w p) + ∑ p ∈ (S ×ˢ S).filter R₂, w p := by
        simp only [R, sum_filter, ← sum_add_distrib]
        apply sum_le_sum
        intro p _
        have hw : 0 ≤ w p := by dsimp [w]; positivity
        by_cases h₁ : R₁ p <;> by_cases h₂ : R₂ p <;> simp [h₁, h₂, hw]
      _ ≤ _ := by rw [add_mul, one_mul]; exact add_le_add h₁ h₂
  calc
    _ ≤ ∑ p ∈ R, Y ^ (-γ) * w p := sum_le_sum hcut
    _ = Y ^ (-γ) * ∑ p ∈ R, w p := (mul_sum ..).symm
    _ ≤ Y ^ (-γ) * ((1 + (2 : ℝ) ^ τ) * A) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := mul_comm _ _
