import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Separator.WeightedTranslationSchur

/-! Exact source-law reconstruction for weighted translations and the native prime form. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
universe u

namespace Reg.D5.S3.Weil.Separator.WeightedTranslationSchur

open MeasureTheory Set
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.TestFunctions _root_.D5.S3.Weil.PrimePoleTerms
open _root_.D5.S3.Weil.Separator.NCellPrimeLocalization
open _root_.D5.S3.Weil.Separator.WeightedTranslationSchur
open scoped ComplexConjugate

namespace FiniteTranslations

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => (ℝ → ℂ) × ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature
    (fun _ _ p => (∫ x : ℝ, p.1 x * conj (p.1 (x - p.2))).re)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law A := ∀ {ι : Type u} (s : Finset ι) (d α : ι → ℝ),
    (∀ i ∈ s, 0 ≤ α i) →
    ∀ (f : ℝ → ℂ), Continuous f → HasCompactSupport f →
    ∀ (w : ℝ → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
    (∀ x, f x ≠ 0 → 0 < w x) → ∀ (R : ℝ),
    (∀ x, f x ≠ 0 →
      ∑ i ∈ s, α i * ((w (x - d i) + w (x + d i)) / w x) ≤ R) →
    2 * (∑ i ∈ s, α i * A.readout () () (f, d i)) ≤
      R * ∫ x : ℝ, Complex.normSq (f x)

theorem source_bridge :
    (type_of% @finite_translation_schur.{u}) ↔ (arena.{u}).Law actual := Iff.rfl

theorem actual_law : (arena.{u}).Law actual := @finite_translation_schur.{u}

end FiniteTranslations

namespace NativePrime

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => WeilTestFunction) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ f => (primeTerm (convolutionSquare f)).re)
    (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law A := ∀ (f : WeilTestFunction) {N : ℕ} {ε : ℝ},
    2 * ε < 1 / (((2 ^ (N - 1) : ℕ) : ℝ) + 1) →
    tsupport (f : ℝ → ℂ) ⊆ nCellSupport N ε →
    ∀ (w : ℝ → ℝ), Measurable w → (∀ x, 0 ≤ w x) →
    (∀ x, f x ≠ 0 → 0 < w x) → ∀ (R : ℝ),
    (∀ x, f x ≠ 0 →
      ∑ n ∈ dyadicAddresses N,
        (ArithmeticFunction.vonMangoldt n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((w (x - Real.log n) + w (x + Real.log n)) / w x) ≤ R) →
    A.readout () () f ≤ R * ∫ x : ℝ, Complex.normSq (f x)

theorem source_bridge :
    (type_of% @prime_term_le_weighted_row) ↔ arena.Law actual := Iff.rfl

theorem actual_law : arena.Law actual := prime_term_le_weighted_row

end NativePrime

example : (standardTestFunction : ℝ → ℂ) ≠ 0 := by
  intro h
  have hz := congrFun h 0
  simp at hz

example :
    2 * (∫ x : ℝ, standardTestFunction x * conj (standardTestFunction x)).re ≤
      2 * ∫ x : ℝ, Complex.normSq (standardTestFunction x) := by
  have h := finite_translation_schur ({0} : Finset ℕ) (fun _ => 0) (fun _ => 1)
    (by intro i hi; norm_num) (standardTestFunction : ℝ → ℂ)
    standardTestFunction.continuous standardTestFunction.hasCompactSupport
    (fun _ => 1) measurable_const (by intro x; norm_num)
    (by intro x hx; norm_num) 2 (by intro x hx; norm_num)
  simpa only [Finset.sum_singleton, sub_zero, one_mul] using h

private def zeroSource : WeilTestFunction where
  toFun _ := 0
  contDiff' := contDiff_const
  hasCompactSupport' := by simp [HasCompactSupport]
  even' _ := rfl

example :
    (primeTerm (convolutionSquare zeroSource)).re ≤
      0 * ∫ x : ℝ, Complex.normSq (zeroSource x) := by
  apply prime_term_le_weighted_row zeroSource (N := 0) (ε := 0)
    (by norm_num) (by
      change tsupport (fun _ : ℝ => (0 : ℂ)) ⊆ nCellSupport 0 0
      simp) (fun _ => 0) measurable_const (by intro x; norm_num)
  · intro x hx
    exact (hx rfl).elim
  · intro x hx
    exact (hx rfl).elim

#print axioms FiniteTranslations.actual_law
#print axioms NativePrime.actual_law

end Reg.D5.S3.Weil.Separator.WeightedTranslationSchur
