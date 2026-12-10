/- GID: D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing
   generality: G
   mirror-B: D5/B/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerMixing
   mirror-E: none(waiver:symbolic-path-mixing)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential]
   utility: none
   digest: Finite positive uniform average mixing laws for odd prime-power path moduli. -/

import D5.S3.Quantum.Dynamics.PathUniformMixing.StretchedPhaseLaw
import D5.S3.Quantum.Dynamics.PathUniformMixing.PositiveOrbitTransfer
import D5.S3.Quantum.Dynamics.PathUniformMixing.ProjectorMixing

/-! An infinite family for Viren's uniform average mixing question in Section 7. -/

open scoped BigOperators ComplexConjugate

namespace D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerMixing

open PrimePowerRelations PositiveOrbitTransfer

/-- Transport the complex moments on the folded torus to the moments used by the
native path projector. -/
private theorem mixing_of_stretched_phase_moments {p e : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let q := p ^ (e + 1)
    let h := p ^ e
    let N := q - 1
    ∀ {k₀ : ℕ} (w₀ : Fin k₀ → ℝ) (z₀ : Fin k₀ → PathIndex q → ℂ) (stretch : ℝ),
      1 < stretch → (∀ a, 0 ≤ w₀ a) → (∑ a, w₀ a) = 1 → (∀ a i, ‖z₀ a i‖ = 1) →
      (∀ a r, 1 ≤ r → r ≤ h / 2 →
        (∏ i ∈ Finset.univ.filter (fun i : PathIndex q => foldedResidue h i.val = r),
          z₀ a i) = 1) →
      (∀ i j, i ≠ j →
        (∑ a, (w₀ a : ℂ) * (z₀ a i * conj (z₀ a j))) = (-stretch / (N : ℝ) : ℝ)) →
      (∀ i j, (∑ a, (w₀ a : ℂ) * (z₀ a i * z₀ a j)) = 0) →
      ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ (N / 2) ^ 2 + 1 ∧
        Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
        ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  classical
  intro q h N k₀ w₀ z₀ stretch hstretch hw₀ hmass₀ hunit hblock hconj hsum
  have hqpos : 0 < q := pow_pos hp.pos _
  have hNq : N + 1 = q := by dsimp [N]; omega
  obtain ⟨d, hd⟩ : Odd q := hpodd.pow
  have hNeven : Even N := ⟨d, by omega⟩
  have hm : q / 2 = N / 2 := by omega
  let target (ij : PathIndex q × PathIndex q) : ℝ :=
    if ij.1 < ij.2 then -(1 / (N : ℝ)) else 0
  let z (j : Fin k₀) (i : PathIndex q) : Circle :=
    ⟨z₀ j i, mem_sphere_zero_iff_norm.mpr (hunit j i)⟩
  have hz (j : Fin k₀) : z j ∈ foldedPhaseTorus q (p ^ e) := by
    intro r hr
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
    apply Circle.coe_injective
    change Circle.coeHom (∏ i ∈ Finset.univ.filter
      (fun i : PathIndex q => foldedResidue (p ^ e) i.val = r), z j i) = 1
    rw [map_prod]
    exact hblock j r hr₁ hr₂
  have hmean : (∑ j, w₀ j • phaseMoments (z j)) = stretch • target := by
    funext ij
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phaseMoments, target]
    by_cases hij : ij.1 < ij.2
    · have h := congrArg Complex.re (hconj _ _ (ne_of_lt hij))
      simp only [Complex.re_sum,
        Complex.re_ofReal_mul, Complex.ofReal_re] at h
      simp only [hij, ite_true]
      simpa only [div_eq_mul_inv, one_mul, mul_neg, neg_mul, z] using h
    · have h := congrArg Complex.re (hsum ij.1 ij.2)
      simp only [Complex.re_sum,
        Complex.re_ofReal_mul, Complex.zero_re] at h
      simpa only [hij, ite_false, mul_zero, z] using h
  obtain ⟨k, hk, hbound, t, w, htinj, ht, hw, hmass, htime⟩ :=
    exists_positive_time_law hp hpodd (e := e) z w₀ target stretch hz hw₀ hmass₀ hstretch hmean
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
  refine ⟨k, t, w, hk, by simpa only [← hm] using hbound, htinj, ht, hw, hmass, ?_⟩
  apply uniform_average_mixing_of_frequency_moments hNeven t w
  · rw [hNq]
    exact hdiff
  · rw [hNq]
    exact hsum_all

/-- If the path modulus is an odd prime power of exponent at least three, the
native path walk has a bounded finite law of distinct positive times with strictly
positive weights and entrywise uniform average mixing. -/
theorem result {p a : ℕ} (hp : p.Prime) (hpodd : Odd p) (ha : 3 ≤ a) :
    let q := p ^ a
    let N := q - 1
    let m := N / 2
    ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ m ^ 2 + 1 ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  obtain ⟨e, rfl : a = e + 1⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  intro q N m
  obtain ⟨d, hd⟩ : Odd q := hpodd.pow
  have hhalf : 2 * (q / 2) = N := by omega
  have hdenom : 2 * ((q / 2 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hhalf
  let stretch : ℝ :=
    (1 + 2 * ((q / 2 : ℕ) : ℝ) /
      (p * (((p ^ e / 2 : ℕ) : ℝ) + (p / 2 : ℕ)) + 2 * (p / 2 : ℕ))) / 2
  obtain ⟨_, hstretch, _, _, _, _, k₀, w₀, z₀, hw₀, hmass₀, hunit, hblock, hconj, hsum⟩ :=
    StretchedPhaseLaw.finite_stretched_phase_law hp.one_lt hpodd (e := e) (by omega)
  apply mixing_of_stretched_phase_moments (e := e) hp hpodd w₀ z₀ stretch
    hstretch hw₀ hmass₀ hunit hblock _ hsum
  intro i j hij
  rw [← hdenom]
  exact hconj i j hij

/-- The path on one fewer vertex than the square of an odd prime has a bounded
finite law of distinct positive times with strictly positive weights and
entrywise uniform average mixing. -/
theorem prime_square {p : ℕ} (hp : p.Prime) (hpodd : Odd p) :
    let N := p ^ 2 - 1
    ∃ (k : ℕ) (t w : Fin k → ℝ), 1 ≤ k ∧ k ≤ (N / 2) ^ 2 + 1 ∧
      Function.Injective t ∧ (∀ j, 0 < t j) ∧ (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧
      ∀ u v : Fin N, (∑ j, w j * mixingMatrix N (t j) u v) = 1 / (N : ℝ) := by
  have hq : p ^ 2 = p * p := pow_two p
  have hdenom : ((p ^ 2 - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), Nat.cast_pow, Nat.cast_one]
  have hphase := StretchedPhaseLaw.finite_square_stretched_phase_law hp.one_lt hpodd
  dsimp only at hphase
  rw [← hq] at hphase
  obtain ⟨hstretch, k₀, w₀, z₀, hw₀, hmass₀, hunit, hblock, hconj, hsum⟩ := hphase
  apply mixing_of_stretched_phase_moments (e := 1) hp hpodd w₀ z₀ (1 + 1 / (2 * p))
    hstretch hw₀ hmass₀ hunit _ _ hsum
  · simpa only [pow_one] using hblock
  · rw [hdenom]
    exact hconj

end D5.S3.Quantum.Dynamics.PathUniformMixing.PrimePowerMixing
