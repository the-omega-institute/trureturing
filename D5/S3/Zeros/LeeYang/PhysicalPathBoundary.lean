/- GID: D5/S3/Zeros/LeeYang/PhysicalPathBoundary
   generality: G
   mirror-B: D5/B/S3/Zeros/LeeYang/PhysicalPathBoundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A disk-stable real seed admits a unit-circle reciprocal completion. -/

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators
open Polynomial

namespace D5.S3.Zeros.LeeYang.PhysicalPathBoundary

private lemma linear_factor_comparison (a z : ℂ) (ha : 1 ≤ ‖a‖) (hz : ‖z‖ ≤ 1) :
    ‖1 - a * z‖ ≤ ‖star z - a‖ := by
  have ha' : 1 ≤ ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hz' : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have hid : ‖star z - a‖ ^ 2 - ‖1 - a * z‖ ^ 2 =
      (‖a‖ ^ 2 - 1) * (1 - ‖z‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im]
    ring
  have h := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hz')
  nlinarith [norm_nonneg (1 - a * z), norm_nonneg (star z - a)]

private lemma root_product_comparison (s : Multiset ℂ) (z : ℂ) (hz0 : z ≠ 0)
    (hz : ‖z‖ ≤ 1) (hs : ∀ a ∈ s, 1 ≤ ‖a‖) :
    ‖z‖ ^ s.card * ‖(s.map (fun a => z⁻¹ - a)).prod‖ ≤
      ‖(s.map (fun a => star z - a)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ ‖a‖ := hs a (by simp)
    have hs' : ∀ a ∈ s, 1 ≤ ‖a‖ := fun a h => hs a (by simp [h])
    have hf : ‖z‖ * ‖z⁻¹ - a‖ ≤ ‖star z - a‖ := by
      rw [← norm_mul]
      have heq : z * (z⁻¹ - a) = 1 - a * z := by field_simp
      rw [heq]
      exact linear_factor_comparison a z ha hz
    simpa only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons,
      norm_mul, pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul hf (ih hs') (by positivity) (by positivity)

/-- Comparison of a disk-stable real polynomial with its reciprocal evaluation. -/
theorem reciprocal_norm_comparison (p : ℝ[X])
    (hstable : ∀ w : ℂ, ‖w‖ < 1 → aeval w p ≠ 0)
    (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ ≤ 1) :
    ‖z‖ ^ p.natDegree * ‖aeval z⁻¹ p‖ ≤ ‖aeval z p‖ := by
  let q := p.map (algebraMap ℝ ℂ)
  have hq : q.Splits := IsAlgClosed.splits q
  have hs : ∀ a ∈ q.roots, 1 ≤ ‖a‖ := by
    intro a ha
    by_contra h
    have hr := Polynomial.isRoot_of_mem_roots ha
    exact hstable a (lt_of_not_ge h) (by simpa [q, IsRoot, eval_map_algebraMap] using hr)
  have hd : q.roots.card = p.natDegree := by
    rw [← hq.natDegree_eq_card_roots]
    exact Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
  have h := root_product_comparison q.roots z hz0 hz hs
  have h' := mul_le_mul_of_nonneg_left h (norm_nonneg q.leadingCoeff)
  rw [hd] at h'
  have hc : ‖aeval (star z) p‖ = ‖aeval z p‖ := by
    simpa using congrArg norm (Polynomial.aeval_conj p z)
  have heval (w : ℂ) : ‖aeval w p‖ = ‖q.leadingCoeff‖ *
      ‖(q.roots.map (fun a => w - a)).prod‖ := by
    rw [← eval_map_algebraMap, hq.eval_eq_prod_roots, norm_mul]
  calc
    _ = ‖q.leadingCoeff‖ *
        (‖z‖ ^ p.natDegree * ‖(q.roots.map (fun a => z⁻¹ - a)).prod‖) := by
      rw [heval]
      ring
    _ ≤ _ := h'
    _ = ‖aeval (star z) p‖ := (heval (star z)).symm
    _ = _ := hc

/-- A real disk-stable seed and a strictly higher reciprocal completion. -/
theorem reciprocal_completion (p : ℝ[X])
    (hstable : ∀ w : ℂ, ‖w‖ < 1 → aeval w p ≠ 0)
    (M : ℕ) (hM : p.natDegree < M) (z : ℂ)
    (heq : aeval z p + z ^ M * aeval z⁻¹ p = 0) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by
    intro h; subst z
    have hM0 : M ≠ 0 := by omega
    apply hstable 0 (by simp)
    simpa [hM0] using heq
  have exclude : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 →
      aeval w p + w ^ M * aeval w⁻¹ p ≠ 0 := by
    intro w hw0 hw hroot
    have hpos : 0 < ‖aeval w p‖ := norm_pos_iff.mpr (hstable w hw)
    have hc := reciprocal_norm_comparison p hstable w hw0 hw.le
    have hpow : ‖w‖ ^ (M - p.natDegree) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hw (by omega)
    have hnorm : ‖aeval w p‖ = ‖w‖ ^ M * ‖aeval w⁻¹ p‖ := by
      have he : aeval w p = -(w ^ M * aeval w⁻¹ p) := by linear_combination hroot
      rw [he, norm_neg, norm_mul, norm_pow]
    have hd : M = (M - p.natDegree) + p.natDegree := by omega
    have hle : ‖aeval w p‖ ≤ ‖w‖ ^ (M - p.natDegree) * ‖aeval w p‖ := by
      calc
        ‖aeval w p‖ = ‖w‖ ^ (M - p.natDegree) *
            (‖w‖ ^ p.natDegree * ‖aeval w⁻¹ p‖) := by
          calc
            _ = ‖w‖ ^ M * ‖aeval w⁻¹ p‖ := hnorm
            _ = _ := by rw [← mul_assoc, ← pow_add, ← hd]
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    nlinarith
  apply le_antisymm
  · by_contra h
    have hzgt : 1 < ‖z‖ := lt_of_not_ge h
    have hinv : ‖z⁻¹‖ < 1 := by simpa [norm_inv] using inv_lt_one_of_one_lt₀ hzgt
    have hroot : aeval z⁻¹ p + (z⁻¹) ^ M * aeval (z⁻¹)⁻¹ p = 0 := by
      have he := congrArg (fun t : ℂ => (z⁻¹) ^ M * t) heq
      simpa [mul_add, mul_assoc, ← mul_pow, hz0, add_comm] using he
    exact exclude z⁻¹ (inv_ne_zero hz0) hinv hroot
  · by_contra h
    exact exclude z hz0 (lt_of_not_ge h) heq

end D5.S3.Zeros.LeeYang.PhysicalPathBoundary
