import Reg.Support.SingleDependentReadout
import D5.S3.Weil.Separator.WeightedTranslationSchur

/-! Exact source-law reconstruction for weighted finite complex translations. -/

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

example : (0 : ℝ) ≤ (-1 : ℝ) * ∫ x : ℝ, Complex.normSq (0 : ℂ) := by
  have h := finite_translation_schur ({0} : Finset ℕ) (fun _ => (-3 : ℝ)) (fun _ => 1)
    (by intro i hi; norm_num) (fun _ => (0 : ℂ)) continuous_const
    (by simp [HasCompactSupport]) (fun _ => 0) measurable_const
    (by intro x; norm_num) (by intro x hx; exact (hx rfl).elim)
    (-1) (by intro x hx; exact (hx rfl).elim)
  simpa only [zero_mul, integral_zero, Complex.zero_re, mul_zero, Finset.sum_const_zero] using h

#print axioms FiniteTranslations.actual_law

end Reg.D5.S3.Weil.Separator.WeightedTranslationSchur
