/- GID: D5/S3/Quantum/AURICOmega/RetainedChildReadout/RationalReadoutGrid
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RetainedChildReadout/RationalReadoutGrid
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The common integer denominator of normalized squared-block readings is bounded by the square of the entry denominator. -/

import D5.S3.Quantum.AURICOmega.RetainedChildReadout.DensityReading
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open Matrix Unitary
open scoped ComplexOrder BigOperators

namespace D5.S3.Quantum.AURICOmega.RetainedChildReadout

private theorem density_square_trace_le_one {I : Type*} [Fintype I]
    (Y : Matrix I I ℂ) (pos : Y.PosSemidef) (mass : Y.trace = 1) :
    (Y * Y).trace.re ≤ 1 := by
  classical
  let v : I → ℝ := pos.isHermitian.eigenvalues
  let diagonalY : Matrix I I ℂ := diagonal (fun i => (v i : ℂ))
  let U := pos.isHermitian.eigenvectorUnitary
  have spectral : Y = conjStarAlgAut ℂ _ U diagonalY := pos.isHermitian.spectral_theorem
  have massReal : ∑ i, v i = 1 := by
    have massTrace := pos.isHermitian.trace_eq_sum_eigenvalues
    rw [mass] at massTrace
    change (∑ i, pos.isHermitian.eigenvalues i) = 1
    have projected := congrArg Complex.re massTrace.symm
    simpa using projected
  have squareTrace : (Y*Y).trace = ∑ i, ((v i)^2 : ℝ) := by
    rw [spectral, ← map_mul, conjStarAlgAut_apply, trace_mul_cycle,
      Unitary.coe_star_mul_self, one_mul]
    simp [diagonalY, Matrix.diagonal_mul_diagonal, trace_diagonal, pow_two]
  have each : ∀ i, (v i)^2 ≤ v i := by
    intro i
    have nonnegative : 0 ≤ v i := pos.eigenvalues_nonneg i
    have bound : v i ≤ 1 := massReal ▸ Finset.single_le_sum
      (fun j _ => pos.eigenvalues_nonneg j) (Finset.mem_univ i)
    nlinarith [mul_nonneg nonnegative (sub_nonneg.mpr bound)]
  rw [squareTrace, Complex.ofReal_re, ← massReal]
  exact Finset.sum_le_sum fun i _ => each i

/-- The squared-block table uses a single positive integer denominator
bounded by the square of the common denominator of the input entries. -/
theorem gaussian_density_grid {I H : Type*} [Fintype I] [Fintype H]
    (Y : Matrix (I × H) (I × H) ℂ)
    (positive : Y.PosSemidef) (traceOne : Y.trace = 1)
    (G : Matrix (I × H) (I × H) GaussianInt)
    (d : ℕ) (hd : 0 < d) (rational : Y = (1 / (d : ℝ) : ℝ) • G.map GaussianInt.toComplex) :
    ∃ S : ℕ, 0 < S ∧ S ≤ d^2 ∧
      ∀ i j, ∃ a : ℤ, densityReading Y i j = (a : ℝ) / S := by
  let en : ℤ := ∑ i, ∑ j, (G i j).norm
  have enNonneg : 0 ≤ en :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => GaussianInt.norm_nonneg _
  let S : ℕ := en.toNat
  have natCast : (S : ℤ) = en := Int.toNat_of_nonneg enNonneg
  have dPos : 0 < (d : ℝ) := by exact_mod_cast hd
  have dNe := dPos.ne'
  have energy : (trace (Y*Y)).re = (1/(d : ℝ))^2 * (S : ℝ) := by
    have f := frobenius_trace Y
    rw [positive.isHermitian.eq] at f
    rw [f, rational]
    unfold frobeniusSquare
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.real_smul, Complex.normSq_mul,
      Complex.normSq_ofReal, ← pow_two, ← GaussianInt.intCast_real_norm, ← Finset.mul_sum]
    refine congrArg (fun x : ℝ => (1/(d : ℝ))^2 * x) ?_
    exact_mod_cast natCast.symm
  have energyPos : 0 < (trace (Y*Y)).re := by
    have total := density_reading_total (H := H) (p := densityReading Y)
      ⟨Y, positive, traceOne, fun _ _ => rfl⟩
    have nonzero : (trace (Y*Y)).re ≠ 0 := by
      intro zero
      simp [densityReading, zero] at total
    have f := frobenius_trace Y
    rw [positive.isHermitian.eq] at f
    exact lt_of_le_of_ne (f.symm ▸ Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (Y i j)) (Ne.symm nonzero)
  have positiveS : 0 < S := by
    by_contra! h
    have z : S = 0 := by omega
    simp [energy,z] at energyPos
  have cap := density_square_trace_le_one Y positive traceOne
  rw [energy] at cap
  have boundReal : (S : ℝ) ≤ (d : ℝ)^2 := by
    rw [one_div, inv_pow, inv_mul_eq_div] at cap
    simpa using (div_le_iff₀ (sq_pos_of_pos dPos)).mp cap
  refine ⟨S, positiveS, by exact_mod_cast boundReal, ?_⟩
  intro i j
  refine ⟨∑ a : H, ∑ b : H, (G (i,a) (j,b)).norm, ?_⟩
  rw [densityReading, energy, rational]
  unfold frobeniusSquare block
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.map_apply, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal, ← pow_two, ← GaussianInt.intCast_real_norm, ← Finset.mul_sum,
    Int.cast_sum]
  field_simp

end D5.S3.Quantum.AURICOmega.RetainedChildReadout
