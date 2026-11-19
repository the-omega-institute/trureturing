import D5.S3.Quantum.Hiai.InverseMeanVariational
import D5.S3.Quantum.Foundation.FiniteTraceDistance
import D5.S3.Quantum.QuantumChannels.PositiveFilterTransposeRefutation

/-! Schatten dual witnesses and the exact trace-power split for Wu’s kernel deficit. -/

noncomputable section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open D5.S3.Quantum.Hiai.InverseMeanVariational (norm_rpow_gram)
open D5.S3.Quantum.Foundation.FiniteTraceDistance
  (traceNorm traceNorm_eq_max_re_tr_U)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf

namespace KernelSchattenDeficit

variable {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

theorem schatten_rpow_of_psd {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm A p ^ p = (CFC.rpow A p).trace.re := by
  rw [norm_rpow_gram A hp]
  change ((Aᴴ * A) ^ (p / 2 : ℝ)).trace.re = (A ^ p).trace.re
  have hsquare : A * A = A ^ (2 : ℝ) := by
    simpa only [Nat.cast_ofNat, pow_two] using (CFC.rpow_natCast A 2 hA.nonneg).symm
  rw [hA.isHermitian.eq, hsquare,
    CFC.rpow_rpow_of_exponent_nonneg A 2 (p / 2)
      (by norm_num) (by positivity) hA.nonneg,
    show (2 : ℝ) * (p / 2) = p by ring]

private theorem schatten_of_spectral_power {A : Matrix n n ℂ}
    (hA : A.PosSemidef) {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    schattenNorm (CFC.rpow A t) p = schattenNorm A (t * p) ^ t := by
  have hAt : (CFC.rpow A t).PosSemidef :=
    (CFC.rpow_nonneg (a := A) (y := t)).posSemidef
  apply (Real.rpow_left_inj (schattenNorm_nonneg _ _)
    (Real.rpow_nonneg (schattenNorm_nonneg A (t * p)) t) hp.ne').mp
  rw [← Real.rpow_mul (schattenNorm_nonneg A (t * p)),
    schatten_rpow_of_psd hAt hp, schatten_rpow_of_psd hA (mul_pos ht hp)]
  change ((A ^ t) ^ p).trace.re = (A ^ (t * p)).trace.re
  rw [CFC.rpow_rpow_of_exponent_nonneg A t p ht.le hp.le hA.nonneg]

theorem trace_mul_le_schatten (A B : Matrix n n ℂ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 / (1 : ℝ) = 1 / p + 1 / q) :
    (A * B).trace.re ≤ schattenNorm A p * schattenNorm B q := by
  have htrace : (A * B).trace.re ≤ traceNorm (A * B) :=
    (traceNorm_eq_max_re_tr_U (A * B)).2
      ⟨(1 : Matrix.unitaryGroup n ℂ), by simp⟩
  have hone : traceNorm (A * B) = schattenNorm (A * B) 1 := by
    rw [← Real.rpow_one (schattenNorm (A * B) 1),
      norm_rpow_gram (A * B) (show (0 : ℝ) < 1 by norm_num)]
    change (CFC.sqrt ((A * B)ᴴ * (A * B))).trace.re =
      (((A * B)ᴴ * (A * B)) ^ (1 / 2 : ℝ)).trace.re
    rw [CFC.sqrt_eq_rpow]
  rw [hone] at htrace
  exact htrace.trans (schattenNorm_mul_le A B (by norm_num) hp hq hpq)

private theorem sqrt_cube {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (CFC.sqrt A) ^ (3 : ℕ) = CFC.rpow A (3 / 2) := by
  calc
    _ = CFC.rpow (CFC.sqrt A) 3 :=
      (CFC.rpow_natCast (CFC.sqrt A) 3 (CFC.sqrt_nonneg A)).symm
    _ = _ := by
      change CFC.sqrt A ^ (3 : ℝ) = A ^ (3 / 2 : ℝ)
      rw [CFC.sqrt_eq_rpow,
        CFC.rpow_rpow_of_exponent_nonneg A (1 / 2) 3
          (by norm_num) (by norm_num) hA.nonneg,
        show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num]

theorem cube_witness {Y : Matrix n n ℂ} (hY : Y.PosSemidef) :
    (Y ^ (3 : ℕ)).PosSemidef ∧
      schattenNorm (Y ^ (3 : ℕ)) (4 / 3) = schattenNorm Y 4 ^ (3 : ℝ) ∧
      (Y * Y ^ (3 : ℕ)).trace.re = schattenNorm Y 4 ^ (4 : ℝ) := by
  have hcube : CFC.rpow Y 3 = Y ^ (3 : ℕ) :=
    CFC.rpow_natCast Y 3 hY.nonneg
  have hfourth : CFC.rpow Y 4 = Y ^ (4 : ℕ) :=
    CFC.rpow_natCast Y 4 hY.nonneg
  refine ⟨hY.pow 3, ?_, ?_⟩
  · simpa only [hcube, show (3 : ℝ) * (4 / 3) = 4 by norm_num] using
      (schatten_of_spectral_power hY (t := 3) (p := 4 / 3)
        (by norm_num) (by norm_num))
  · rw [schatten_rpow_of_psd hY (show (0 : ℝ) < 4 by norm_num), hfourth]
    rw [show Y * Y ^ (3 : ℕ) = Y ^ (4 : ℕ) from (pow_succ' Y 3).symm]

theorem adjoint_bound (T : MatrixMap n m ℂ) (hT : T.IsPositive)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ A : Matrix n n ℂ, A.PosSemidef →
      schattenNorm (T A) 4 ≤ K * schattenNorm A 3)
    (H : Matrix m m ℂ) (hH : H.PosSemidef) :
    schattenNorm (T.dual H) (3 / 2) ≤ K * schattenNorm H (4 / 3) := by
  let Z := T.dual H
  let R := CFC.sqrt Z
  let z := schattenNorm Z (3 / 2)
  have hZ : Z.PosSemidef := hT.dual hH
  have hR : R.PosSemidef := (CFC.sqrt_nonneg Z).posSemidef
  have hz : 0 ≤ z := schattenNorm_nonneg Z _
  have hnorm : schattenNorm R 3 = z ^ (1 / 2 : ℝ) := by
    simpa only [R, z, CFC.sqrt_eq_rpow, CFC.rpow_eq_pow,
      show (1 / 2 : ℝ) * 3 = 3 / 2 by norm_num] using
      (schatten_of_spectral_power hZ (t := 1 / 2) (p := 3)
        (by norm_num) (by norm_num))
  have hpair : (R * Z).trace.re = z ^ (3 / 2 : ℝ) := by
    calc
      _ = (Z * R).trace.re := by rw [Matrix.trace_mul_comm]
      _ = (R ^ (3 : ℕ)).trace.re := by
        rw [show R ^ (3 : ℕ) = (R * R) * R by noncomm_ring,
          show R * R = Z from CFC.sqrt_mul_sqrt_self Z hZ.nonneg]
      _ = _ := by
        change ((CFC.sqrt Z) ^ (3 : ℕ)).trace.re = _
        rw [sqrt_cube hZ, ← schatten_rpow_of_psd hZ
          (show (0 : ℝ) < 3 / 2 by norm_num)]
  have htest : (R * Z).trace.re ≤
      (K * schattenNorm R 3) * schattenNorm H (4 / 3) := by
    change (R * T.dual H).trace.re ≤ _
    rw [← MatrixMap.Dual.trace_eq T R H]
    exact (trace_mul_le_schatten (T R) H (p := 4) (q := 4 / 3)
      (by norm_num) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (hbound R hR) (schattenNorm_nonneg H _))
  change z ≤ K * schattenNorm H (4 / 3)
  by_cases hzero : z = 0
  · rw [hzero]
    exact mul_nonneg hK (schattenNorm_nonneg H _)
  · have hpower : z ^ (3 / 2 : ℝ) = z * z ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add_of_nonneg hz (show (0 : ℝ) ≤ 1 by norm_num)
          (show (0 : ℝ) ≤ 1 / 2 by norm_num), Real.rpow_one]
    rw [hpair, hnorm, hpower, mul_right_comm K] at htest
    exact le_of_mul_le_mul_right htest
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hz (Ne.symm hzero)) _)

theorem orthogonal_projection_power_split {B Q : Matrix n n ℂ}
    (hB : B.PosSemidef) (hQ : Q.PosSemidef) (hQQ : Q * Q = Q)
    (hBQ : B * Q = 0) (htrace : Q.trace.re = 1)
    {z : ℝ} (hz : 0 ≤ z) :
    (CFC.rpow (B + z • Q) (3 / 2)).trace.re =
      (CFC.rpow B (3 / 2)).trace.re + z ^ (3 / 2 : ℝ) := by
  let S := CFC.sqrt B
  let C := Real.sqrt z • Q
  have hS : S.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hC : C.PosSemidef := hQ.smul (Real.sqrt_nonneg z)
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSQ : S * Q = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_mul, hQ.isHermitian.eq, hS.isHermitian.eq,
      Matrix.mul_assoc Q S (S * Q), ← Matrix.mul_assoc S S Q, hSS, hBQ, mul_zero]
  have hQS : Q * S = 0 := by
    simpa only [Matrix.conjTranspose_mul, hQ.isHermitian.eq,
      hS.isHermitian.eq, Matrix.conjTranspose_zero] using
      congrArg Matrix.conjTranspose hSQ
  have hCC : C * C = z • Q := by
    simp only [C, Matrix.smul_mul, Matrix.mul_smul, hQQ, smul_smul]
    rw [← pow_two, Real.sq_sqrt hz]
  have hSC : S * C = 0 := by simp only [C, Matrix.mul_smul, hSQ, smul_zero]
  have hCS : C * S = 0 := by simp only [C, Matrix.smul_mul, hQS, smul_zero]
  have hsum : (S + C) * (S + C) = B + z • Q := by
    simp only [add_mul, mul_add, hSS, hSC, hCS, hCC, add_zero, zero_add]
  have hBz := hB.add (hQ.smul hz)
  have hroot : CFC.sqrt (B + z • Q) = S + C :=
    (CFC.sqrt_eq_iff _ _ hBz.nonneg (hS.add hC).nonneg).2 hsum
  have hBS : B * S = S ^ (3 : ℕ) := by rw [← hSS]; noncomm_ring
  have hBC : B * C = 0 := by simp only [C, Matrix.mul_smul, hBQ, smul_zero]
  have hQC : Q * C = Real.sqrt z • Q := by simp only [C, Matrix.mul_smul, hQQ]
  have hcube : (S + C) ^ (3 : ℕ) =
      S ^ (3 : ℕ) + (z * Real.sqrt z) • Q := by
    calc
      _ = ((S + C) * (S + C)) * (S + C) := by noncomm_ring
      _ = (B + z • Q) * (S + C) := by rw [hsum]
      _ = _ := by
        simp only [add_mul, mul_add, hBS, hBC, Matrix.smul_mul, hQS, hQC,
          smul_zero, smul_smul, add_zero, zero_add]
  have hscalar : z * Real.sqrt z = z ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg hz (show (0 : ℝ) ≤ 1 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num), Real.rpow_one]
  rw [← sqrt_cube hBz, hroot, hcube, ← sqrt_cube hB]
  simp only [S, Matrix.trace_add, Matrix.trace_smul, Complex.add_re,
    Complex.smul_re, smul_eq_mul, htrace, mul_one, hscalar]

end KernelSchattenDeficit

#print axioms KernelSchattenDeficit.cube_witness

#print axioms KernelSchattenDeficit.adjoint_bound

#print axioms KernelSchattenDeficit.orthogonal_projection_power_split
