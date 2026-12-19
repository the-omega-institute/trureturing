/- GID: D5/S3/Quantum/Information/GramGeometry/ComplexPencilGramMoment
   generality: G
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/ComplexPencilGramMoment
   mirror-E: none(waiver:kernel-checked-matrix-proof)
   anchors: []
   utility: none
   digest: Two Haar index contractions give the fourth Gram moment of a rectangular complex pencil. -/

import D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments

/-! # The rectangular pencil Gram moment from two contractions of the Haar fourth moment. -/

open Matrix MeasureTheory TopologicalSpace
noncomputable section

open scoped BigOperators
namespace D5.S3.Quantum.Information.GramGeometry.ComplexPencilGramMoment

open D5.S3.Quantum.RandomCircuits.HaarFirstColumnMoments (firstColumn_fourthMoment)

set_option warningAsError true in
/-- Haar mean of the squared Gram trace of a rectangular complex matrix pencil,
    expressed as the sum of the two marginal Gram trace squares. -/
theorem firstColumn_gram_trace_sq {d : ℕ} [NeZero d] {m n : Type*}
    [Fintype m] [Fintype n] (A : Fin d → Matrix m n ℂ) :
    (∫ u : Matrix.unitaryGroup (Fin d) ℂ,
      let P := ∑ i : Fin d, u.1 i 0 • A i
      Matrix.trace ((Pᴴ * P) * (Pᴴ * P))
        ∂(Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)))) =
      (Matrix.trace ((∑ i, (A i)ᴴ * A i) * (∑ i, (A i)ᴴ * A i)) +
       Matrix.trace ((∑ i, A i * (A i)ᴴ) * (∑ i, A i * (A i)ᴴ))) /
        ((d : ℂ) * (d + 1)) := by
  classical
  let U := Matrix.unitaryGroup (Fin d) ℂ
  let μ := Measure.haarMeasure (⊤ : PositiveCompacts U)
  let w (i : Fin d) (u : U) : ℂ := u.1 i 0
  let C (i j k l : Fin d) := Matrix.trace (((A i)ᴴ * A j) * ((A k)ᴴ * A l))
  let f (i j k l : Fin d) (u : U) := star (w i u) * w j u * star (w k u) * w l u * C i j k l
  have hw (i : Fin d) : Continuous (w i) :=
    (continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val)
  have hf (i j k l : Fin d) : Continuous (f i j k l) :=
    ((((hw i).star.mul (hw j)).mul (hw k).star).mul (hw l)).mul continuous_const
  have h_expand (u : U) :
      (let P := ∑ i, w i u • A i
       Matrix.trace ((Pᴴ * P) * (Pᴴ * P))) = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l u := by
    let P := ∑ i, w i u • A i
    have h_gram : Pᴴ * P = ∑ i, ∑ j, (star (w i u) * w j u) • ((A i)ᴴ * A j) := by
      change (∑ i, w i u • A i)ᴴ * (∑ i, w i u • A i) = _
      rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
      simp_rw [Matrix.conjTranspose_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]
    change Matrix.trace ((Pᴴ * P) * (Pᴴ * P)) = _
    rw [h_gram, Matrix.sum_mul]
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, f, C, mul_assoc]
  have h_cont_integrable (g : U → ℂ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have h_integral : (∫ u, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l u ∂μ) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∫ u, f i j k l u ∂μ := by
    simp (disch := (intros; apply h_cont_integrable; fun_prop)) only [integral_finsetSum]
  have h_replace : (∫ u : U, (let P := ∑ i, w i u • A i
                         Matrix.trace ((Pᴴ * P) * (Pᴴ * P))) ∂μ) =
      ∫ u, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l u ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall h_expand)
  change (∫ u : U, (let P := ∑ i, w i u • A i
                    Matrix.trace ((Pᴴ * P) * (Pᴴ * P))) ∂μ) = _
  rw [h_replace, h_integral]
  have h_coeff (i j k l : Fin d) : (∫ u, f i j k l u ∂μ) =
      (((if i = j ∧ k = l then 1 else 0) + (if i = l ∧ k = j then 1 else 0)) * C i j k l) /
        ((d : ℂ) * (d + 1)) := by
    change (∫ u, (star (w i u) * w j u * star (w k u) * w l u) * C i j k l ∂μ) = _
    have h : (∫ u, star (w i u) * w j u * star (w k u) * w l u ∂μ) = _ :=
      firstColumn_fourthMoment i j k l
    rw [integral_mul_const, h, div_mul_eq_mul_div₀]
  simp_rw [h_coeff, ← Finset.sum_div, add_mul, Finset.sum_add_distrib]
  refine congrArg (fun numerator : ℂ => numerator / ((d : ℂ) * (d + 1))) ?_
  simp only [ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, Finset.sum_ite_eq', Matrix.mul_sum,
    Matrix.sum_mul, trace_sum, C]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_comm (f := fun i k : Fin d =>
      Matrix.trace (((A i)ᴴ * A i) * ((A k)ᴴ * A k)))
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (A i)ᴴ (A j * ((A j)ᴴ * A i))


end D5.S3.Quantum.Information.GramGeometry.ComplexPencilGramMoment
