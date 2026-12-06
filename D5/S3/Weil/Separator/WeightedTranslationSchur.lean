/- GID: D5/S3/Weil/Separator/WeightedTranslationSchur
   generality: I
   mirror-B: D5/B/S3/Weil/Separator/WeightedTranslationSchur
   mirror-E: none(waiver:continuous-weighted-translation-estimate)
   anchors: []
   utility: none
   digest: Bound the native Weil prime form by a two-direction weighted translation row. -/

import D5.S3.Weil.Separator.NCellPrimeLocalization

/-! A scalar Schur argument retains both directions of each complex correlation.
The weight may vanish outside the source support. No RH result is used. -/

namespace D5.S3.Weil.Separator.WeightedTranslationSchur

open MeasureTheory Set
open D5.S3.Weil.TestFunctions D5.S3.Weil.PrimePoleTerms
open D5.S3.Weil.Separator.NCellPrimeLocalization
open scoped ComplexConjugate

noncomputable section

private theorem weighted_pair (u v : ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ≠ 0 → 0 < a) (hv : v ≠ 0 → 0 < b) :
    2 * (u * conj v).re ≤ b / a * Complex.normSq u + a / b * Complex.normSq v := by
  by_cases hu0 : u = 0
  · simp only [hu0, zero_mul, Complex.zero_re, Complex.normSq_zero, mul_zero, zero_add]
    exact mul_nonneg (div_nonneg ha hb) (Complex.normSq_nonneg v)
  by_cases hv0 : v = 0
  · simp only [hv0, map_zero, mul_zero, Complex.zero_re, add_zero]
    exact mul_nonneg (div_nonneg hb ha) (Complex.normSq_nonneg u)
  have ha' := hu hu0
  have hb' := hv hv0
  have hid : b / a * Complex.normSq u + a / b * Complex.normSq v -
      2 * (u * conj v).re =
        Complex.normSq ((b : ℂ) * u - (a : ℂ) * v) / (a * b) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    field_simp [ha'.ne', hb'.ne']
    <;> ring
  have hn : 0 ≤ Complex.normSq ((b : ℂ) * u - (a : ℂ) * v) / (a * b) :=
    div_nonneg (Complex.normSq_nonneg _) (mul_nonneg ha hb)
  linarith

/-- A nonnegative measurable ground state bounds the complete finite translation form.
Positivity is required only where the complex source is nonzero. -/
theorem finite_translation_schur {ι : Type*} (s : Finset ι) (d α : ι → ℝ)
    (hα : ∀ i ∈ s, 0 ≤ α i) (f : ℝ → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) (w : ℝ → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hpos : ∀ x, f x ≠ 0 → 0 < w x) (R : ℝ)
    (hrow : ∀ x, f x ≠ 0 →
      ∑ i ∈ s, α i * ((w (x - d i) + w (x + d i)) / w x) ≤ R) :
    2 * (∑ i ∈ s, α i * (∫ x : ℝ, f x * conj (f (x - d i))).re) ≤
      R * ∫ x : ℝ, Complex.normSq (f x) := by
  classical
  let L (i : ι) (x : ℝ) := α i * (w (x - d i) / w x) * Complex.normSq (f x)
  let U (i : ι) (x : ℝ) := α i * (w (x + d i) / w x) * Complex.normSq (f x)
  have hnonneg (i : ι) (hi : i ∈ s) (x : ℝ) : 0 ≤ L i x ∧ 0 ≤ U i x := by
    constructor
    · exact mul_nonneg (mul_nonneg (hα i hi) (div_nonneg (hw0 _) (hw0 _)))
        (Complex.normSq_nonneg _)
    · exact mul_nonneg (mul_nonneg (hα i hi) (div_nonneg (hw0 _) (hw0 _)))
        (Complex.normSq_nonneg _)
  have hpoint (x : ℝ) : ∑ i ∈ s, (L i x + U i x) ≤ R * Complex.normSq (f x) := by
    by_cases hz : f x = 0
    · simp [L, U, hz]
    · have he : (∑ i ∈ s, (L i x + U i x)) =
          (∑ i ∈ s, α i * ((w (x - d i) + w (x + d i)) / w x)) *
            Complex.normSq (f x) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [L, U]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hrow x hz) (Complex.normSq_nonneg _)
  have hm : Integrable (fun x : ℝ => Complex.normSq (f x)) :=
    (Complex.continuous_normSq.comp hf).integrable_of_hasCompactSupport
      (hc.comp_left (by simp))
  have hi (i : ι) (his : i ∈ s) : Integrable (L i) ∧ Integrable (U i) := by
    have hmeas : Measurable (L i) ∧ Measurable (U i) := by
      dsimp [L, U]
      constructor <;> fun_prop
    have hb (x : ℝ) : L i x + U i x ≤ R * Complex.normSq (f x) :=
      (Finset.single_le_sum (fun j hj => add_nonneg (hnonneg j hj x).1
        (hnonneg j hj x).2) his).trans (hpoint x)
    constructor
    · apply (hm.const_mul R).mono_nonneg hmeas.1.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => (hnonneg i his x).1
      · exact Filter.Eventually.of_forall fun x =>
          (le_add_of_nonneg_right (hnonneg i his x).2).trans (hb x)
    · apply (hm.const_mul R).mono_nonneg hmeas.2.aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun x => (hnonneg i his x).2
      · exact Filter.Eventually.of_forall fun x =>
          (le_add_of_nonneg_left (hnonneg i his x).1).trans (hb x)
  have hcorr (i : ι) : Integrable (fun x : ℝ => f x * conj (f (x - d i))) := by
    apply Continuous.integrable_of_hasCompactSupport
    · fun_prop
    · exact hc.mul_right
  have hedge (i : ι) (his : i ∈ s) :
      2 * (α i * (∫ x : ℝ, f x * conj (f (x - d i))).re) ≤
        (∫ x : ℝ, L i x) + ∫ x : ℝ, U i x := by
    have hshift := (hi i his).2.comp_sub_right (d i)
    have hp (x : ℝ) :
        2 * (α i * (f x * conj (f (x - d i))).re) ≤ L i x + U i (x - d i) := by
      have ht := mul_le_mul_of_nonneg_left
        (weighted_pair (f x) (f (x - d i)) (w x) (w (x - d i))
          (hw0 x) (hw0 _) (hpos x) (hpos _)) (hα i his)
      dsimp [L, U]
      simp only [sub_add_cancel]
      convert ht using 1 <;> ring
    calc
      _ = ∫ x : ℝ, 2 * (α i * (f x * conj (f (x - d i))).re) := by
        have hr : (∫ x : ℝ, (f x * conj (f (x - d i))).re) =
            (∫ x : ℝ, f x * conj (f (x - d i))).re := integral_re (hcorr i)
        rw [integral_const_mul, integral_const_mul, hr]
      _ ≤ ∫ x : ℝ, L i x + U i (x - d i) :=
        integral_mono ((hcorr i).re.const_mul _ |>.const_mul _)
          ((hi i his).1.add hshift) hp
      _ = _ := by
        rw [integral_add (hi i his).1 hshift, integral_sub_right_eq_self]
  calc
    _ = ∑ i ∈ s, 2 * (α i * (∫ x : ℝ, f x * conj (f (x - d i))).re) := by
      rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, ((∫ x : ℝ, L i x) + ∫ x : ℝ, U i x) :=
      Finset.sum_le_sum hedge
    _ = ∫ x : ℝ, ∑ i ∈ s, (L i x + U i x) := by
      rw [integral_finsetSum s (f := fun i x => L i x + U i x)
        (fun i his => (hi i his).1.add (hi i his).2)]
      apply Finset.sum_congr rfl
      intro i his
      exact (integral_add (hi i his).1 (hi i his).2).symm
    _ ≤ ∫ x : ℝ, R * Complex.normSq (f x) :=
      integral_mono (integrable_finsetSum s (fun i his => (hi i his).1.add (hi i his).2))
        (hm.const_mul R) hpoint
    _ = _ := integral_const_mul _ _

/-- The same weighted row controls the original prime term on a localized cell comb. -/
theorem prime_term_le_weighted_row (f : WeilTestFunction) {N : ℕ} {ε : ℝ}
    (hε : 2 * ε < 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1))
    (hs : tsupport (f : ℝ → ℂ) ⊆ nCellSupport N ε)
    (w : ℝ → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hpos : ∀ x, f x ≠ 0 → 0 < w x) (R : ℝ)
    (hrow : ∀ x, f x ≠ 0 →
      ∑ n ∈ dyadicAddresses N,
        (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((w (x - Real.log n) + w (x + Real.log n)) / w x) ≤ R) :
    (primeTerm (convolutionSquare f)).re ≤ R * ∫ x : ℝ, Complex.normSq (f x) := by
  have hb := finite_translation_schur (dyadicAddresses N)
    (fun n => Real.log n)
    (fun n => (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (fun n _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (by positivity) _))
    (f : ℝ → ℂ) f.continuous f.hasCompactSupport w hw hw0 hpos R hrow
  rw [prime_term_eq_dyadic_addresses f hε hs, Complex.re_sum]
  convert hb using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [primeSummand]
  rw [convolutionSquare_even]
  simp only [convolutionSquare_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add, add_zero, Complex.add_re]
  ring

#print axioms finite_translation_schur
#print axioms prime_term_le_weighted_row

end
end D5.S3.Weil.Separator.WeightedTranslationSchur
