/- GID: D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/SourceQuestion
   generality: I
   mirror-B: D5/B/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/SourceQuestion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Feldman's zeta-tail partial quotients and their Pell specialization. -/

import D5.S1.Recurrence.PellCompanionGcd
import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.ContinuedFractionPrefix
import D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail.SmallIndex
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Feldman's zeta-tail continued fraction

The regular continued fraction of the square root of half the zeta tail has
the prefix in equation (11) for every `N ≥ 2`. At `N = 1` the third
positive-index partial quotient is one. The Pell-index conclusion includes
the first index `N₁ = 3` of [Feldman, §6.3(1)](https://arxiv.org/html/2607.04077v1#S6.I2.i1).
-/

namespace D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail

open D5.S1.Recurrence.PellCompanionGcd
open scoped BigOperators

private theorem zeta_three_real_series :
    (riemannZeta 3).re = ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) ^ 3) := by
  have hz :
      riemannZeta 3 = ∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℂ) ^ (3 : ℕ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, ← Complex.cpow_natCast, Nat.cast_ofNat]
      using zeta_eq_tsum_one_div_nat_add_one_cpow (s := 3) (by norm_num)
  have hcast :
      riemannZeta 3 = Complex.ofReal (∑' j : ℕ, 1 / (((j + 1 : ℕ) : ℝ) ^ 3)) := by
    rw [hz, Complex.ofReal_tsum]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
  simpa only [Complex.ofReal_re] using congrArg Complex.re hcast

/-- The reciprocal-cube tail equals half the difference between ζ(3) and its first `N` terms. -/
theorem halfTail_eq_zeta_three_sub_sum (N : ℕ) :
    halfTail N =
      ((riemannZeta 3).re - ∑ j ∈ Finset.Icc 1 N, 1 / ((j : ℝ) ^ 3)) / 2 := by
  let f (j : ℕ) : ℝ := 1 / (j : ℝ) ^ 3
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (3 : ℕ))
  have hs : Summable (fun j : ℕ ↦ f (j + 1)) := (summable_nat_add_iff 1).mpr hf
  have hsum : (∑ j ∈ Finset.range N, f (j + 1)) = ∑ j ∈ Finset.Icc 1 N, f j := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sub _ (by omega),
      Finset.sum_range_succ']
    simp
  rw [halfTail, zeta_three_real_series, ← hsum]
  change (∑' j, f (N + j + 1)) / 2 =
    ((∑' j, f (j + 1)) - ∑ j ∈ Finset.range N, f (j + 1)) / 2
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  simp only [Nat.add_comm N]

/-- Feldman's `g(N) = √((ζ(3) − S_N) / 2)`. -/
noncomputable def zetaTailSqrt (N : ℕ) : ℝ :=
  Real.sqrt (((riemannZeta 3).re - ∑ j ∈ Finset.Icc 1 N, 1 / ((j : ℝ) ^ 3)) / 2)

/-- The first four entries of the regular continued fraction of the actual zeta tail. -/
theorem zeta_tail_prefix (N : ℕ) (hN : 1 ≤ N) :
    let cf := GenContFract.of (zetaTailSqrt N)
    cf.h = 0 ∧
      cf.s.get? 0 = some ⟨1, (2 * N + 1 : ℝ)⟩ ∧
      cf.s.get? 1 = some ⟨1, 2 * (2 * N + 1 : ℝ)⟩ ∧
      cf.s.get? 2 = some ⟨1, if N = 1 then 1 else (((12 * N + 6) / 19 : ℕ) : ℝ)⟩ := by
  change _ ∧ _ ∧ _ ∧ _
  have hSqrt : zetaTailSqrt N = Real.sqrt (halfTail N) := by
    rw [zetaTailSqrt, halfTail_eq_zeta_three_sub_sum]
  rw [hSqrt]
  by_cases h₁ : N = 1
  · subst N
    obtain ⟨x, hx, heq, hfloor⟩ := small_window
    rw [heq]
    have h := sqrt_mobSq_prefix 3 (by decide) x hx
    norm_num [hfloor] at h ⊢
    exact h
  · have h₂ : 2 ≤ N := by omega
    obtain ⟨x, hx, heq, hfloor⟩ := floor_window N h₂ (halfTail_bounds N hN)
    rw [heq]
    simpa only [ite_eq_right h₁, hfloor, Int.cast_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] using
      sqrt_mobSq_prefix (2 * N + 1) (by omega) x hx

/-- Feldman's index from the companion sequence with `Q 0 = Q 1 = 1`. -/
def pellIndex (k : ℕ) : ℕ := (Q (2 * k + 1) - 1) / 2

private theorem two_mul_pellIndex_add_one (k : ℕ) :
    2 * pellIndex k + 1 = Q (2 * k + 1) := by
  obtain ⟨m, hm⟩ := companion_odd (2 * k + 1)
  unfold pellIndex
  omega

private theorem pellIndex_ge_three (k : ℕ) (hk : 1 ≤ k) : 3 ≤ pellIndex k := by
  have hQ : Monotone Q := monotone_nat_of_le_succ fun n ↦ by
    rw [(pell_companion_step n).2]
    omega
  have h₃ : 7 ≤ Q 3 := by decide
  have hq := h₃.trans (hQ (show 3 ≤ 2 * k + 1 by omega))
  have hidx := two_mul_pellIndex_add_one k
  omega

/-- At each author Pell index, the first two partial quotients are `Q (2*k+1)`
and twice that number. The third is the floor of six times that number divided by 19. -/
theorem pell_zeta_tail_prefix (k : ℕ) (hk : 1 ≤ k) :
    let cf := GenContFract.of (zetaTailSqrt (pellIndex k))
    cf.h = 0 ∧
      cf.s.get? 0 = some ⟨1, (Q (2 * k + 1) : ℝ)⟩ ∧
      cf.s.get? 1 = some ⟨1, 2 * (Q (2 * k + 1) : ℝ)⟩ ∧
      cf.s.get? 2 = some ⟨1, (((6 * Q (2 * k + 1)) / 19 : ℕ) : ℝ)⟩ := by
  have hN := pellIndex_ge_three k hk
  have h₁ : pellIndex k ≠ 1 := by omega
  have hq := two_mul_pellIndex_add_one k
  have hqReal : (2 * pellIndex k + 1 : ℝ) = (Q (2 * k + 1) : ℝ) := by
    exact_mod_cast hq
  have hthird : 12 * pellIndex k + 6 = 6 * Q (2 * k + 1) := by omega
  simpa only [ite_eq_right h₁, hqReal, hthird] using zeta_tail_prefix (pellIndex k) (by omega)

/- Admission basis: open-problem-resolution (#36631). -/

end D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail
