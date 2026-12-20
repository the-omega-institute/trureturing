/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/StretchedOrbitMixing
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/StretchedOrbitMixing
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential]
   utility: none
   digest: Exact path mixing from stretched moments on the positive phase-orbit closure. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
import D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing

import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveTimeConvexity

/-! Exact native path mixing from stretched complex moments on the phase-orbit closure. -/

open Set
open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing

open PrimePowerRelations PositiveOrbitTransfer

/-- Exact stretched sum and difference moments on the positive phase-orbit
closure give a finite uniform mixing law for the native path. -/
theorem mixing_of_stretched_phase_moments {q k₀ : ℕ} (hq : Odd q)
    (w₀ : Fin k₀ → ℝ) (z : Fin k₀ → PathIndex q → Circle) (stretch : ℝ)
    (hstretch : 1 < stretch) (hw₀ : ∀ a, 0 ≤ w₀ a) (hmass₀ : (∑ a, w₀ a) = 1)
    (hz : ∀ a, z a ∈ closure (phaseOrbit q '' Ioi 0))
    (hconj : ∀ i j, i ≠ j →
      (∑ a, (w₀ a : ℂ) * ((z a i : ℂ) * conj (z a j : ℂ))) =
        (-stretch / ((q - 1 : ℕ) : ℝ) : ℝ))
    (hsum : ∀ i j, (∑ a, (w₀ a : ℂ) * ((z a i : ℂ) * (z a j : ℂ))) = 0) :
    let N := q - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ (N / 2) ^ 2 + 1 ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  classical
  intro N
  obtain ⟨d, hd⟩ := hq
  have hNq : N + 1 = q := by dsimp [N]; omega
  have hNeven : Even N := ⟨d, by omega⟩
  have hm : q / 2 = N / 2 := by omega
  let target (ij : PathIndex q × PathIndex q) : ℝ :=
    if ij.1 < ij.2 then -(1 / (N : ℝ)) else 0
  have hmean : (∑ j, w₀ j • phaseMoments (z j)) = stretch • target := by
    funext ij
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phaseMoments, target]
    by_cases hij : ij.1 < ij.2
    · have h := congrArg Complex.re (hconj _ _ (ne_of_lt hij))
      simp only [Complex.re_sum,
        Complex.re_ofReal_mul, Complex.ofReal_re] at h
      simp only [hij, ite_true]
      simpa only [div_eq_mul_inv, one_mul, mul_neg, neg_mul] using h
    · have h := congrArg Complex.re (hsum ij.1 ij.2)
      simp only [Complex.re_sum,
        Complex.re_ofReal_mul, Complex.zero_re] at h
      simpa only [hij, ite_false, mul_zero] using h
  have htimeCompose : phaseMoments ∘ phaseOrbit q = timeMoments q :=
    funext phaseMoments_phaseOrbit
  have hzero := zero_mem_intrinsicInterior_timeMoments (q := q) ⟨d, hd⟩
  rw [← htimeCompose] at hzero
  have h := PositiveTimeConvexity.exists_positive_time_law_of_stretch
    (continuous_phaseMoments q) hzero z w₀ target stretch hz hw₀ hmass₀ hstretch hmean
  rw [htimeCompose] at h
  obtain ⟨k, hk, hbound, t, w, htinj, ht, hw, hmass, htime⟩ := h
  have hqbound : k ≤ (q / 2) ^ 2 + 1 := by
    simpa [Fintype.card_prod, PathIndex, Fintype.card_coe, Nat.card_Icc, pow_two] using hbound
  have hread (i j : PathIndex q) :
      (∑ l, w l * Real.cos (momentFrequency q (i, j) * t l)) = target (i, j) := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, timeMoments] using
      congrFun htime (i, j)
  have hdiff_lt (i j : PathIndex q) (hij : i < j) :
      (∑ l, w l * Real.cos ((frequency q i - frequency q j) * t l)) = -(1 / (N : ℝ)) := by
    simpa only [momentFrequency, target, hij, ite_true] using hread i j
  have hdiff (i j : PathIndex q) :
      (∑ l, w l * Real.cos ((frequency q i - frequency q j) * t l)) =
        if i = j then 1 else -(1 / (N : ℝ)) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simpa only [ne_of_lt hij, ite_false] using hdiff_lt i j hij
    · simpa only [sub_self, zero_mul, Real.cos_zero, mul_one, ite_true]
    · simpa only [ne_of_gt hji, ite_false, ← neg_sub (frequency q i) (frequency q j),
        neg_mul, Real.cos_neg] using hdiff_lt j i hji
  have hsum_ge (i j : PathIndex q) (hij : ¬ i < j) :
      (∑ l, w l * Real.cos ((frequency q i + frequency q j) * t l)) = 0 := by
    simpa only [momentFrequency, target, hij, ite_false] using hread i j
  have hsum_all (i j : PathIndex q) :
      (∑ l, w l * Real.cos ((frequency q i + frequency q j) * t l)) = 0 := by
    by_cases hij : i < j
    · simpa only [add_comm (frequency q j) (frequency q i)] using hsum_ge j i (not_lt_of_gt hij)
    · exact hsum_ge i j hij
  refine ⟨k, t, w, hk, by simpa only [← hm] using hqbound, htinj, ht, hw, hmass, ?_⟩
  apply uniform_average_mixing_of_frequency_moments hNeven t w
  · rw [hNq]
    exact hdiff
  · rw [hNq]
    exact hsum_all

end D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedOrbitMixing
