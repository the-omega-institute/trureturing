/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordCovariance
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Moments/WordCovariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Trace covariance sums and cancellation for disjoint and singleton edges. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.CenteredMatrices

/-! Trace covariance sums and cancellation for disjoint and singleton edges. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped unitInterval BigOperators ProbabilityTheory

set_option autoImplicit false

namespace Jadav42427
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def momentProduct (p : I) (a : Edge V → ℕ) : ℝ :=
  ∏ e, bernMoment p (a e)

def pairWeight (p : I) (a b : Edge V → ℕ) : ℝ :=
  momentProduct p (fun e ↦ a e + b e) - momentProduct p a * momentProduct p b

theorem pairWeight_eq_zero_of_disjoint (p : I) (a b : Edge V → ℕ)
    (h : ∀ e, a e = 0 ∨ b e = 0) :
    pairWeight p a b = 0 := by
  unfold pairWeight momentProduct
  rw [← Finset.prod_mul_distrib, sub_eq_zero]
  apply Finset.prod_congr rfl
  intro e _
  rcases h e with he | he <;> simp [he, bernMoment_zero]

theorem pairWeight_eq_zero_of_singleton (p : I) (a b : Edge V → ℕ)
    (e : Edge V) (he : a e + b e = 1) :
    pairWeight p a b = 0 := by
  have zero (f : Edge V → ℕ) (hf : f e = 1) : momentProduct p f = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rw [hf, bernMoment_one]
  have hab : a e = 1 ∨ b e = 1 := by omega
  unfold pairWeight
  rw [zero _ he]
  rcases hab with h | h <;> simp [zero _ h]

theorem wordCoeff_covariance (p : I) {k l : ℕ}
    (w : Fin k → Edge V) (z : Fin l → Edge V) :
    cov[fun G ↦ wordCoeff (fun e ↦ edgeVar p e G) w,
        fun G ↦ wordCoeff (fun e ↦ edgeVar p e G) z; graphLaw V p] =
      pairWeight p (multiplicity w) (multiplicity z) := by
  rw [covariance_eq_sub (graph_memLp p _ 2) (graph_memLp p _ 2)]
  change (∫ G, wordCoeff (fun e ↦ edgeVar p e G) w *
      wordCoeff (fun e ↦ edgeVar p e G) z ∂graphLaw V p) -
    _ = _
  rw [integral_wordCoeff, integral_wordCoeff]
  simp_rw [wordCoeff_group, ← Finset.prod_mul_distrib, ← pow_add, prod_edgeVar_pow]
  rw [Finset.prod_mul_distrib]
  rfl

def wordTrace (p : I) (M : Edge V → Matrix V V ℝ) {k : ℕ}
    (w : Fin k → Edge V) (G : SimpleGraph V) : ℝ :=
  trace (wordMatrix M w) * wordCoeff (fun e ↦ edgeVar p e G) w

theorem variance_normTrace_word (p : I) (M : Edge V → Matrix V V ℝ) (k : ℕ) :
    Var[fun G ↦ normTrace k (∑ e, edgeVar p e G • M e); graphLaw V p] =
      ((Fintype.card V : ℝ)⁻¹ * (Real.sqrt (Fintype.card V : ℝ))⁻¹ ^ k)^2 *
      ∑ w : Fin k → Edge V, ∑ z : Fin k → Edge V,
        (trace (wordMatrix M w) * trace (wordMatrix M z)) *
          pairWeight p (multiplicity w) (multiplicity z) := by
  simp only [normTrace, smul_pow, trace_smul, smul_eq_mul, ← mul_assoc]
  rw [variance_const_mul]
  congr 1
  have h (G : SimpleGraph V) : trace ((∑ e, edgeVar p e G • M e)^k) =
      ∑ w : Fin k → Edge V, wordTrace p M w G := by
    rw [trace_pow_eq_sum_word]
    exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
  simp_rw [h]
  rw [variance_fun_sum (fun w ↦ graph_memLp p (wordTrace p M w) 2)]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro z _
  unfold wordTrace
  rw [covariance_const_mul_left, covariance_const_mul_right,
    wordCoeff_covariance, mul_assoc]

end
end Jadav42427
