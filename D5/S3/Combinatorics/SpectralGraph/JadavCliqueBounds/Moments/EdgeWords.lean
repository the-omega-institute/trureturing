/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeWords
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/EdgeWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Trace, mathlib/module/Mathlib.Probability.Moments.Variance]
   utility: none
   digest: Expected products and trace expansions for finite edge words. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.GraphLaw
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.Moments.Variance

/-! Expected products and trace expansions for finite edge words. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval BigOperators

set_option autoImplicit false

namespace Jadav42427
noncomputable section
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def multiplicity {E : Type*} {k : ℕ} (w : Fin k → E) (e : E) : ℕ :=
  (Finset.univ.filter fun i ↦ w i = e).card

def wordCoeff {E : Type*} {k : ℕ} (X : E → ℝ) (w : Fin k → E) : ℝ :=
  ∏ i, X (w i)

def wordMatrix {E : Type*} (M : E → Matrix V V ℝ) :
    {k : ℕ} → (Fin k → E) → Matrix V V ℝ
  | 0, _ => 1
  | k + 1, w => M (w 0) * wordMatrix M (fun i : Fin k ↦ w i.succ)

theorem wordCoeff_group {E : Type*} [Fintype E] {k : ℕ} (X : E → ℝ) (w : Fin k → E) :
    wordCoeff X w = ∏ e, X e ^ multiplicity w e := by
  unfold wordCoeff multiplicity
  rw [← Finset.prod_fiberwise' Finset.univ w X]
  simp

theorem integral_wordCoeff (p : I) {k : ℕ} (w : Fin k → Edge V) :
    (∫ G, wordCoeff (fun e ↦ edgeVar p e G) w ∂graphLaw V p) =
      ∏ e, bernMoment p (multiplicity w e) := by
  simp_rw [wordCoeff_group]
  exact prod_edgeVar_pow p _

theorem integral_wordCoeff_singleton (p : I) {k : ℕ} (w : Fin k → Edge V)
    (e : Edge V) (he : multiplicity w e = 1) :
    (∫ G, wordCoeff (fun e ↦ edgeVar p e G) w ∂graphLaw V p) = 0 := by
  rw [integral_wordCoeff]
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [he, bernMoment_one]

theorem matrix_pow_eq_sum_word {E : Type*} [Fintype E] (X : E → ℝ)
    (M : E → Matrix V V ℝ) (k : ℕ) :
    (∑ e, X e • M e)^k =
      ∑ w : Fin k → E, wordCoeff X w • wordMatrix M w := by
  induction k with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]
    simp [wordCoeff, wordMatrix]
  | succ k ih =>
    rw [pow_succ', ih, ← (Fin.consEquiv (fun _ : Fin (k+1) ↦ E)).sum_comp,
      Fintype.sum_prod_type, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    rw [Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [mul_comm ((∏ i, X (w i))) (X e), Fin.consEquiv_apply, wordCoeff,
      Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, wordMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem trace_pow_eq_sum_word {E : Type*} [Fintype E] (X : E → ℝ)
    (M : E → Matrix V V ℝ) (k : ℕ) :
    trace ((∑ e, X e • M e)^k) =
      ∑ w : Fin k → E, wordCoeff X w * trace (wordMatrix M w) := by
  rw [matrix_pow_eq_sum_word, trace_sum]
  simp

omit [DecidableEq V] in
theorem graph_discrete : DiscreteMeasurableSpace (SimpleGraph V) where
  forall_measurableSet s := by
    have emb := SimpleGraph.measurableEmbedding_edgeSet (V := V)
    have : DiscreteMeasurableSpace (Set (Sym2 V)) :=
      ⟨fun t ↦ by
        have eqv := MeasurableEquiv.setOfPred (α := Sym2 V)
        rw [← Set.preimage_image_eq t eqv.symm.injective]
        apply eqv.symm.measurable
        exact .of_discrete⟩
    rw [← Set.preimage_image_eq s emb.injective]
    exact emb.measurable .of_discrete

local instance : DiscreteMeasurableSpace (SimpleGraph V) := graph_discrete

theorem graph_memLp (p : I) (f : SimpleGraph V → ℝ) (q : ENNReal) :
    MemLp f q (graphLaw V p) := by
  let C : ℝ := ∑ G : SimpleGraph V, ‖f G‖
  apply (memLp_const (μ := graphLaw V p) (p := q) C).mono'
    Measurable.of_discrete.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun G ↦
    Finset.single_le_sum (fun H _ ↦ norm_nonneg (f H)) (Finset.mem_univ G)

theorem integral_trace_pow (p : I) (M : Edge V → Matrix V V ℝ) (k : ℕ) :
    (∫ G, trace ((∑ e, edgeVar p e G • M e)^k) ∂graphLaw V p) =
      ∑ w : Fin k → Edge V, (∏ e, bernMoment p (multiplicity w e)) *
        trace (wordMatrix M w) := by
  simp_rw [trace_pow_eq_sum_word]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro w _
    rw [integral_mul_const, integral_wordCoeff]
  · intro w _
    exact (graph_memLp (V := V) p _ 1).integrable le_rfl

end
end Jadav42427
