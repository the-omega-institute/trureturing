/- GID: D5/S3/Quantum/Measurement/ProjectiveSimulation/Covariance
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ProjectiveSimulation/Covariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Square-root singular-value bound for real response factorizations. -/

import D5.S3.Quantum.Entanglement.Witness.CorrelationMinorNormExterior

/-! The finite Schatten step for the factorization in Proposition IV.1. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)
open D5.S3.Quantum.Entanglement.Witness.CorrelationMinorNormSpectral
open D5.S3.Quantum.Entanglement.Witness.CorrelationMinorNormExterior

namespace D5.S3.Quantum.Measurement.ProjectiveSimulation

private theorem schatten_complexification {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {p : ℝ} (hp : 0 < p) :
    schattenNorm (A.map Complex.ofReal) p =
      (∑ i : Fin n, A.toEuclideanLin.singularValues i ^ p) ^ (1/p) := by
  rw [schattenNorm_eq_sum_singularValues_rpow _ hp, sum_singularValues_rpow_eq_sum_sorted]
  simp only [sorted_singularValues_ofReal]
  congr 1
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ fun i => rfl

private theorem schatten_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    schattenNorm (A.map Complex.ofReal) 1 = traceNorm A := by
  rw [schatten_complexification _ zero_lt_one, traceNorm_eq_native_sum]
  simp

/-- The sum of square roots of real singular values obeys the finite product bound. -/
theorem sqrt_singular_sum_sq_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, Real.sqrt ((A * B).toEuclideanLin.singularValues i)) ^ 2 ≤
      traceNorm A * traceNorm B := by
  have h := schattenNorm_mul_le (A.map Complex.ofReal) (B.map Complex.ofReal)
    (r := (1/2 : ℝ)) (p := 1) (q := 1) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
  have hmap : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    Matrix.map_mul (f := algebraMap ℝ ℂ) (L := A) (M := B)
  rw [← hmap,
    schatten_complexification _ (by norm_num), schatten_one, schatten_one] at h
  simpa only [Real.sqrt_eq_rpow, show (1 : ℝ) / (1/2) = 2 by norm_num,
    Real.rpow_two] using h

end D5.S3.Quantum.Measurement.ProjectiveSimulation
