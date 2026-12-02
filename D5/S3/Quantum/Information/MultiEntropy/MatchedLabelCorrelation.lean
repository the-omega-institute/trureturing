/- GID: D5/S3/Quantum/Information/MultiEntropy/MatchedLabelCorrelation
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact trace-norm and information correlations of a shared classical label. -/

import D5.S3.Quantum.Foundation.FiniteTraceDistance
import D5.S3.Quantum.Information.ChenKatoBrandaoCMIRefutation

/-! Exact correlations of the bipartite state supported on equal labels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Information.MultiEntropy.MatchedLabelCorrelation

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm traceNorm_sub_orthogonal)
open D5.S3.Quantum.Divergence.QuantumRelativeEntropyDefectComposition (DensityState)
open D5.S3.Quantum.Divergence.VonNeumannEntropyPinching (vonNeumannEntropy)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Information.ChenKatoBrandaoCMIRefutation
  (entropy entropy_diagonal partialTraceLeft_diagonal partialTraceRight_diagonal)

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sum_matched (f : ι → ℝ) :
    (∑ x : ι × ι, if x.1 = x.2 then f x.1 else 0) = ∑ i, f i := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_ite_eq i (fun _ => f i)

private theorem diagonal_posSemidef {n : Type*} [DecidableEq n]
    (w : n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (Matrix.diagonal (fun i => (w i : ℂ))).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr (fun i => by exact_mod_cast hw i)

/-- The trace-norm correlation is twice the probability that two independent draws disagree. -/
theorem traceNorm_sub_product (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    traceNorm
        (Matrix.diagonal (fun x : ι × ι => if x.1 = x.2 then (p x.1 : ℂ) else 0) -
          Matrix.diagonal (fun x : ι × ι => ((p x.1 * p x.2 : ℝ) : ℂ))) =
      2 * (1 - ∑ i, p i ^ 2) := by
  have hp_le_one (i : ι) : p i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
  let positiveWeight (x : ι × ι) : ℝ := if x.1 = x.2 then p x.1 - p x.1 ^ 2 else 0
  let negativeWeight (x : ι × ι) : ℝ := if x.1 = x.2 then 0 else p x.1 * p x.2
  let P := Matrix.diagonal (fun x => (positiveWeight x : ℂ))
  let N := Matrix.diagonal (fun x => (negativeWeight x : ℂ))
  have hP : P.PosSemidef := diagonal_posSemidef positiveWeight (fun x => by
    by_cases h : x.1 = x.2
    · simpa only [positiveWeight, ite_eq_left h, pow_two] using
        (sub_nonneg.mpr (mul_le_of_le_one_right (hp x.1) (hp_le_one x.1)))
    · simp [positiveWeight, h])
  have hN : N.PosSemidef := diagonal_posSemidef negativeWeight (fun x => by
    by_cases h : x.1 = x.2
    · simp [negativeWeight, h]
    · simpa only [negativeWeight, ite_eq_right h] using (mul_nonneg (hp x.1) (hp x.2)))
  have horth : P * N = 0 := by
    dsimp only [P, N]
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    apply congrArg Matrix.diagonal
    funext x
    by_cases h : x.1 = x.2 <;> simp [positiveWeight, negativeWeight, h]
  have hdiff :
      Matrix.diagonal (fun x : ι × ι => if x.1 = x.2 then (p x.1 : ℂ) else 0) -
        Matrix.diagonal (fun x : ι × ι => ((p x.1 * p x.2 : ℝ) : ℂ)) = P - N := by
    simp only [P, N, Matrix.diagonal_sub]
    apply congrArg Matrix.diagonal
    funext x
    by_cases h : x.1 = x.2 <;>
      simp [positiveWeight, negativeWeight, h, pow_two, Complex.ofReal_mul, Complex.ofReal_sub]
  have hpositive : (∑ x, positiveWeight x) = 1 - ∑ i, p i ^ 2 := by
    calc
      (∑ x, positiveWeight x) = ∑ i, (p i - p i ^ 2) :=
        sum_matched (fun i => p i - p i ^ 2)
      _ = 1 - ∑ i, p i ^ 2 := by rw [Finset.sum_sub_distrib, hsum]
  have hproduct : (∑ x : ι × ι, p x.1 * p x.2) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      (∑ i, ∑ j, p i * p j) = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, hsum, mul_one]
      _ = 1 := hsum
  have hnegative : (∑ x, negativeWeight x) = 1 - ∑ i, p i ^ 2 := by
    have hsplit :
        (∑ x : ι × ι, ((if x.1 = x.2 then p x.1 ^ 2 else 0) + negativeWeight x)) =
          ∑ x : ι × ι, p x.1 * p x.2 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x.1 = x.2 <;> simp [negativeWeight, h, pow_two]
    rw [Finset.sum_add_distrib, sum_matched (fun i => p i ^ 2), hproduct] at hsplit
    exact eq_sub_of_add_eq' hsplit
  rw [hdiff, traceNorm_sub_orthogonal P N hP hN horth]
  simp only [P, N, Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
  rw [hpositive, hnegative]
  ring

private def matchedWeight (p : ι → ℝ) (x : ι × ι) : ℝ :=
  if x.1 = x.2 then p x.1 else 0

omit [Fintype ι] in
private theorem matched_diagonal (p : ι → ℝ) :
    Matrix.diagonal (fun x : ι × ι => if x.1 = x.2 then (p x.1 : ℂ) else 0) =
      Matrix.diagonal (fun x => (matchedWeight p x : ℂ)) := by
  apply congrArg Matrix.diagonal
  funext x
  by_cases h : x.1 = x.2 <;> simp [matchedWeight, h]

theorem partialTraceLeft_matched (p : ι → ℝ) :
    partialTraceLeft
        (Matrix.diagonal (fun x : ι × ι => if x.1 = x.2 then (p x.1 : ℂ) else 0)) =
      Matrix.diagonal (fun i => (p i : ℂ)) := by
  rw [matched_diagonal, partialTraceLeft_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  change ((∑ a : ι, if a = i then p a else 0 : ℝ) : ℂ) = (p i : ℂ)
  rw [Fintype.sum_ite_eq']

theorem partialTraceRight_matched (p : ι → ℝ) :
    partialTraceRight
        (Matrix.diagonal (fun x : ι × ι => if x.1 = x.2 then (p x.1 : ℂ) else 0)) =
      Matrix.diagonal (fun i => (p i : ℂ)) := by
  rw [matched_diagonal, partialTraceRight_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  change ((∑ b : ι, if i = b then p i else 0 : ℝ) : ℂ) = (p i : ℂ)
  exact congrArg Complex.ofReal (Fintype.sum_ite_eq i (fun _ => p i))

/-- The matched-label matrix as a normalized density state. -/
def matchedState (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    DensityState (ι × ι) := by
  let M := Matrix.diagonal (fun x : ι × ι => if x.1 = x.2 then (p x.1 : ℂ) else 0)
  refine ⟨CStarMatrix.ofMatrix M, ?_, ?_⟩
  · apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    apply Matrix.PosSemidef.nonneg
    dsimp only [M]
    rw [matched_diagonal]
    apply diagonal_posSemidef
    intro x
    by_cases h : x.1 = x.2
    · simpa only [matchedWeight, ite_eq_left h] using hp x.1
    · simp [matchedWeight, h]
  · have hw : (∑ x, matchedWeight p x) = 1 := (sum_matched p).trans hsum
    change Matrix.trace M = 1
    dsimp only [M]
    rw [matched_diagonal, Matrix.trace_diagonal, ← Complex.ofReal_sum, hw, Complex.ofReal_one]

private theorem entropy_of_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) (w : n → ℝ)
    (hw : CStarMatrix.ofMatrix.symm ρ.1 = Matrix.diagonal (fun i => (w i : ℂ))) :
    vonNeumannEntropy ρ = ∑ i, Real.negMulLog (w i) := by
  rw [← entropy_diagonal, ← hw, entropy, dite_eq_left (density_posSemidef ρ).isHermitian]
  exact entropy_eq_spectral ρ

/-- The mutual information of equal labels is the Shannon entropy of their common law. -/
theorem quantumMutualInformation_matchedState (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) :
    quantumMutualInformation (matchedState p hp hsum) = -(∑ i, p i * Real.log (p i)) := by
  let ρ := matchedState p hp hsum
  have hleft :
      CStarMatrix.ofMatrix.symm (marginalLeft ρ).1 = Matrix.diagonal (fun i => (p i : ℂ)) :=
    partialTraceLeft_matched p
  have hright :
      CStarMatrix.ofMatrix.symm (marginalRight ρ).1 = Matrix.diagonal (fun i => (p i : ℂ)) :=
    partialTraceRight_matched p
  have hjoint : vonNeumannEntropy ρ = ∑ i, Real.negMulLog (p i) := by
    rw [entropy_of_diagonal ρ (matchedWeight p) (matched_diagonal p)]
    calc
      (∑ x : ι × ι, Real.negMulLog (matchedWeight p x)) =
          ∑ x : ι × ι, if x.1 = x.2 then Real.negMulLog (p x.1) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases h : x.1 = x.2 <;> simp [matchedWeight, h]
      _ = ∑ i, Real.negMulLog (p i) := sum_matched (fun i => Real.negMulLog (p i))
  change vonNeumannEntropy (marginalRight ρ) + vonNeumannEntropy (marginalLeft ρ) -
    vonNeumannEntropy ρ = _
  rw [entropy_of_diagonal _ p hright, entropy_of_diagonal _ p hleft, hjoint]
  simp only [add_sub_cancel_right, Real.negMulLog_eq_neg, Finset.sum_neg_distrib]

end

end D5.S3.Quantum.Information.MultiEntropy.MatchedLabelCorrelation
