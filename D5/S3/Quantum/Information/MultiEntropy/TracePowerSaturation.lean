/- GID: D5/S3/Quantum/Information/MultiEntropy/TracePowerSaturation
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality in unitary trace power bounds for positive semidefinite matrices. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Analysis.RefinedBMVTracePower
import D5.S3.Zeros.CriticalPoints.SchurFrobeniusInequality
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The equality mechanism for finite replica trace powers. -/

open Matrix
open scoped MatrixOrder ComplexOrder

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.Information.MultiEntropyPositivityRefutation.CQReplica.GramTracePowerBound

open private trace_pow_triangular sq_diag_le_gram_diag from
  D5.S3.Quantum.Analysis.RefinedBMVTracePower
open private diagonal_sum from D5.S3.Zeros.CriticalPoints.SchurFrobeniusInequality

private theorem sq_rpow_half_nat (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (2 : ℕ)) ^ ((n : ℝ) / 2) = x ^ n := by
  calc
    _ = x ^ ((2 : ℝ) * ((n : ℝ) / 2)) := (Real.rpow_natCast_mul hx 2 _).symm
    _ = x ^ (n : ℝ) := by rw [show (2 : ℝ) * ((n : ℝ) / 2) = n by ring]
    _ = _ := Real.rpow_natCast x n

/-- Apply scalar Jensen to squared eigenvalues using the weights of one spectral row. -/
private theorem diag_sq_rpow_le_pow_diag {d n : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.PosSemidef) (hn : 2 ≤ n) (i : Fin d) :
    (((H ^ 2) i i).re) ^ ((n : ℝ) / 2) ≤ ((H ^ n) i i).re := by
  let U := hH.isHermitian.eigenvectorUnitary
  let eigenvalue := hH.isHermitian.eigenvalues
  let w : Fin d → ℝ := fun j ↦ ‖(U : Matrix (Fin d) (Fin d) ℂ) i j‖ ^ 2
  have hweights : ∑ j, w j = 1 := by
    have hU : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self U
    have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ (M i i).re) hU
    simpa [mul_apply, conjTranspose_apply, Complex.star_def, Complex.mul_conj',
      ← Complex.ofReal_pow, w] using hh
  have hpow (k : ℕ) : ((H ^ k) i i).re = ∑ j, w j * eigenvalue j ^ k := by
    have he : H ^ k = Unitary.conjStarAlgAut ℂ _ U
        (diagonal fun j ↦ (eigenvalue j : ℂ) ^ k) := by
      calc
        H ^ k = (Unitary.conjStarAlgAut ℂ _ U (diagonal fun j ↦ (eigenvalue j : ℂ))) ^ k :=
          congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M ^ k) hH.isHermitian.spectral_theorem
        _ = _ := by rw [← map_pow, diagonal_pow] <;> rfl
    rw [he, Unitary.conjStarAlgAut_apply, mul_apply]
    simp only [mul_diagonal, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_apply,
      Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_right_comm, Complex.mul_conj']
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, w]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w
    (fun j ↦ eigenvalue j ^ (2 : ℕ)) (fun j _ ↦ sq_nonneg _) hweights
    (fun j _ ↦ sq_nonneg _) (show 1 ≤ (n : ℝ) / 2 by linarith)
  have heigen (j : Fin d) : (eigenvalue j ^ (2 : ℕ)) ^ ((n : ℝ) / 2) = eigenvalue j ^ n :=
    sq_rpow_half_nat n _ (hH.eigenvalues_nonneg j)
  rw [hpow 2, hpow n]
  simpa only [heigen] using hj

private theorem normal_of_trace_pow_eq_of_gram_fin {d n : ℕ}
    {A G : Matrix (Fin d) (Fin d) ℂ} (hG : G.PosSemidef) (hGram : Aᴴ * A = G ^ 2)
    (hn : 2 ≤ n) (heq : ‖(A ^ n).trace‖ = (G ^ n).trace.re) :
    A * Aᴴ = Aᴴ * A := by
  obtain ⟨U, hU, hU', htri⟩ :=
    D5.S3.Zeros.CriticalPoints.SchurFrobeniusInequality.triangularize d A
  let u : Matrix.unitaryGroup (Fin d) ℂ := ⟨U, Unitary.mem_iff.mpr ⟨hU, hU'⟩⟩
  let f := Unitary.conjStarAlgAut ℂ _ (star u)
  let T := f A
  let H := f G
  have hconj (X : Matrix (Fin d) (Fin d) ℂ) : f X = Uᴴ * X * U := by
    simp only [f, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, u]
  have ht : T.IsUpperTriangular := by
    simpa only [T, hconj] using htri
  have hH : H.PosSemidef := by
    simpa only [H, hconj] using hG.conjTranspose_mul_mul_same U
  have hTGram : Tᴴ * T = H ^ 2 := by
    change star (f A) * f A = f G ^ 2
    rw [← map_star f, ← map_mul f, ← map_pow f]
    exact congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => f X) hGram
  have hftrace (X : Matrix (Fin d) (Fin d) ℂ) : (f X).trace = X.trace :=
    RefinedBMV.trace_conjugation (star u) X
  have htrace : ‖(T ^ n).trace‖ = (H ^ n).trace.re := by
    simpa only [T, H, ← map_pow f, hftrace] using heq

  let q : ℝ := (n : ℝ) / 2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by
    dsimp only [q]
    linarith
  let diagonalPower : Fin d → ℝ := fun i ↦ ‖T i i‖ ^ n
  let columnPower : Fin d → ℝ := fun i ↦ (((Tᴴ * T) i i).re) ^ q
  let psdMoment : Fin d → ℝ := fun i ↦ ((H ^ n) i i).re
  have hdiagColumn (i : Fin d) : diagonalPower i ≤ columnPower i := by
    change ‖T i i‖ ^ n ≤ (((Tᴴ * T) i i).re) ^ q
    rw [← sq_rpow_half_nat n ‖T i i‖ (norm_nonneg _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (sq_diag_le_gram_diag T i) hq.le
  have hcolumnMoment (i : Fin d) : columnPower i ≤ psdMoment i := by
    change (((Tᴴ * T) i i).re) ^ q ≤ ((H ^ n) i i).re
    rw [hTGram]
    exact diag_sq_rpow_le_pow_diag hH hn i
  have htraceDiag : ‖(T ^ n).trace‖ ≤ ∑ i, diagonalPower i := by
    rw [trace_pow_triangular T ht]
    simpa only [diagonalPower, norm_pow] using
      (norm_sum_le Finset.univ (fun i : Fin d ↦ T i i ^ n))
  have htraceMoment : ‖(T ^ n).trace‖ = ∑ i, psdMoment i := by
    simpa only [psdMoment, Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htrace
  have hsum : (∑ i, diagonalPower i) = ∑ i, columnPower i := by
    refine le_antisymm (Finset.sum_le_sum fun i _ ↦ hdiagColumn i) ?_
    calc
      _ ≤ ∑ i, psdMoment i := Finset.sum_le_sum fun i _ ↦ hcolumnMoment i
      _ = ‖(T ^ n).trace‖ := htraceMoment.symm
      _ ≤ _ := htraceDiag
  have hsame (i : Fin d) : diagonalPower i = columnPower i :=
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hdiagColumn j)).mp hsum i (Finset.mem_univ i)

  have hdiagSq (i : Fin d) : ‖T i i‖ ^ 2 = ((Tᴴ * T) i i).re := by
    have hs := hsame i
    change ‖T i i‖ ^ n = (((Tᴴ * T) i i).re) ^ q at hs
    rw [← sq_rpow_half_nat n ‖T i i‖ (norm_nonneg _)] at hs
    have hle := sq_diag_le_gram_diag T i
    have hnonneg : (0 : ℝ) ≤ ((Tᴴ * T) i i).re := (sq_nonneg _).trans hle
    exact le_antisymm hle ((Real.rpow_le_rpow_iff hnonneg (sq_nonneg _) hq).mp hs.ge)
  have hcols : (∑ i, ‖T i i‖ ^ 2) = ∑ i, ∑ j, ‖T j i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdiagSq, Matrix.mul_apply]
    simp only [conjTranspose_apply, Complex.star_def, Complex.conj_mul',
      Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdiag : T.IsDiag := (diagonal_sum d T).2.mp (hcols.trans Finset.sum_comm)
  have hnormal : T * Tᴴ = Tᴴ * T := by
    rw [← hdiag.diagonal_diag, Matrix.diagonal_conjTranspose]
    exact (Matrix.commute_diagonal _ _).eq
  apply f.injective
  change f (A * star A) = f (star A * A)
  rw [map_mul, map_mul, map_star]
  exact hnormal

private theorem normal_of_trace_pow_eq_of_gram {d : Type*} [Fintype d] [DecidableEq d]
    {A G : Matrix d d ℂ} {n : ℕ} (hG : G.PosSemidef) (hGram : Aᴴ * A = G ^ 2)
    (hn : 2 ≤ n) (heq : ‖(A ^ n).trace‖ = (G ^ n).trace.re) :
    A * Aᴴ = Aᴴ * A := by
  let e := Fintype.equivFin d
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hfstar (X : Matrix d d ℂ) : (f X)ᴴ = f Xᴴ :=
    Matrix.conjTranspose_reindex e e X
  have hftrace (X : Matrix d d ℂ) : (f X).trace = X.trace := by
    change (∑ i : Fin (Fintype.card d), X (e.symm i) (e.symm i)) = ∑ i : d, X i i
    exact e.symm.sum_comp (fun i ↦ X i i)
  have hG' : (f G).PosSemidef := hG.submatrix e.symm
  have hGram' : (f A)ᴴ * f A = f G ^ 2 := by
    rw [hfstar, ← map_mul f, hGram, map_pow f]
  have heq' : ‖(f A ^ n).trace‖ = (f G ^ n).trace.re := by
    simpa only [← map_pow f, hftrace] using heq
  have h := normal_of_trace_pow_eq_of_gram_fin hG' hGram' hn heq'
  apply f.injective
  simpa only [hfstar, ← map_mul f] using h

/-- For a positive semidefinite matrix and a unitary whose `n`th power is one,
the modulus of the replica trace power saturates exactly under commutation. -/
theorem norm_trace_unitary_mul_pow_eq_iff_commute {d : Type*} [Fintype d] [DecidableEq d]
    {G P : Matrix d d ℂ} {n : ℕ} (hG : G.PosSemidef) (hP : Pᴴ * P = 1)
    (hn : 2 ≤ n) (hPn : P ^ n = 1) :
    ‖((P * G) ^ n).trace‖ = (G ^ n).trace.re ↔ Commute P G := by
  constructor
  · intro heq
    have hGram : (P * G)ᴴ * (P * G) = G ^ 2 := by
      rw [Matrix.conjTranspose_mul, hG.isHermitian.eq, pow_two]
      calc
        (G * Pᴴ) * (P * G) = G * ((Pᴴ * P) * G) := by simp only [Matrix.mul_assoc]
        _ = G * G := by rw [hP, one_mul]
    have hnormal := normal_of_trace_pow_eq_of_gram hG hGram hn heq
    have hsq : (P * G * Pᴴ) * (P * G * Pᴴ) = G * G := by
      calc
        _ = (P * G) * ((Pᴴ * P) * (G * Pᴴ)) := by simp only [Matrix.mul_assoc]
        _ = (P * G) * (P * G)ᴴ := by
          rw [hP, one_mul, Matrix.conjTranspose_mul, hG.isHermitian.eq]
        _ = (P * G)ᴴ * (P * G) := hnormal
        _ = G * G := by simpa only [pow_two] using hGram
    have hconj : P * G * Pᴴ = G :=
      (CFC.mul_self_eq_mul_self_iff _ _ (hG.mul_mul_conjTranspose_same P).nonneg hG.nonneg).mp hsq
    change P * G = G * P
    calc
      P * G = (P * G * Pᴴ) * P := by simp only [Matrix.mul_assoc, hP, mul_one]
      _ = G * P := by rw [hconj]
  · intro hcomm
    rw [hcomm.mul_pow, hPn, one_mul]
    simpa only [Complex.ofReal_re] using
      congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hG.pow n).trace_nonneg).symm

#print axioms norm_trace_unitary_mul_pow_eq_iff_commute

end D5.S3.Quantum.Information.MultiEntropyPositivityRefutation.CQReplica.GramTracePowerBound
