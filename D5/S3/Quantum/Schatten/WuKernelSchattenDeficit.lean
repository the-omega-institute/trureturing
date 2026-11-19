import D5.S3.Quantum.Schatten.WuKernelSchattenDeficitSuppliers
import D5.S3.Quantum.Lieb.PowerConvexity
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.Isometry

/-! The kernel-space Schatten deficit for positive finite complex matrix maps. -/

noncomputable section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.Lieb.PowerConvexity (convexOn_rpow)

namespace KernelSchattenDeficit

variable {n m : Type*} [Fintype n] [DecidableEq n]
  [Fintype m] [DecidableEq m]

omit [DecidableEq n] in
private theorem unit_projection (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    let Q := vecMulVec v (star v)
    Q.PosSemidef ∧ Q * Q = Q ∧ Q.trace = 1 := by
  exact ⟨Matrix.posSemidef_vecMulVec_self_star v,
    by rw [Matrix.vecMulVec_mul_vecMulVec, hv, one_smul],
    by rw [Matrix.trace_vecMulVec, dotProduct_comm, hv]⟩

private theorem schatten_of_unit_projection {Q : Matrix n n ℂ}
    (hQ : Q.PosSemidef) (hQQ : Q * Q = Q) (htr : Q.trace = 1)
    {p : ℝ} (hp : 0 < p) : schattenNorm Q p = 1 := by
  have hpow : CFC.rpow Q p = Q := by
    change Q ^ p = Q
    rw [CFC.rpow_eq_cfc_real hQ.nonneg]
    calc
      cfc (fun s : ℝ => s ^ p) Q = cfc (fun s : ℝ => s) Q := by
        apply cfc_congr
        intro s hs
        have hs' := (isIdempotentElem_iff_spectrum_subset ℝ Q
          hQ.isHermitian.isSelfAdjoint).mp hQQ hs
        rcases Set.mem_insert_iff.mp hs' with rfl | hs'
        · exact Real.zero_rpow hp.ne'
        · have hone := Set.mem_singleton_iff.mp hs'
          subst s
          exact Real.one_rpow p
      _ = Q := cfc_id' ℝ Q hQ.isHermitian.isSelfAdjoint
  apply (Real.rpow_left_inj (schattenNorm_nonneg _ _) zero_le_one hp.ne').mp
  rw [schatten_rpow_of_psd hQ hp, hpow, htr, Complex.one_re, Real.one_rpow]

private theorem trace_floor {A H : Matrix n n ℂ} {μ : ℝ}
    (hfloor : μ • (1 : Matrix n n ℂ) ≤ A) (hH : H.PosSemidef) :
    μ * H.trace.re ≤ (A * H).trace.re := by
  have h := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp hfloor).trace_mul_nonneg hH)).1
  simpa only [Matrix.sub_mul, Matrix.smul_mul, one_mul, Matrix.trace_sub,
    Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
    sub_nonneg] using h

private theorem schatten_le_psd_trace {H : Matrix n n ℂ} (hH : H.PosSemidef)
    {p : ℝ} (hp : 1 ≤ p) : schattenNorm H p ≤ H.trace.re := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have htrace0 := (Complex.nonneg_iff.mp hH.trace_nonneg).1
  have hsum : ∑ i, singularValues H i = H.trace.re := by
    have h := schattenNorm_rpow_eq_sum_singularValues H zero_lt_one
    rw [schatten_rpow_of_psd hH zero_lt_one, CFC.rpow_eq_pow, CFC.rpow_one H hH.nonneg] at h
    simpa only [Real.rpow_one] using h.symm
  apply (Real.rpow_le_rpow_iff (schattenNorm_nonneg _ _) htrace0 hp0).mp
  rw [schattenNorm_rpow_eq_sum_singularValues H hp0]
  calc
    ∑ i, singularValues H i ^ p ≤
        ∑ i, singularValues H i * H.trace.re ^ (p - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : singularValues H i ≤ H.trace.re := by
        rw [← hsum]
        exact Finset.single_le_sum
          (fun j _ => singularValues_nonneg H j) (Finset.mem_univ i)
      calc
        singularValues H i ^ p = singularValues H i ^ (1 + (p - 1)) := by
          rw [show 1 + (p - 1) = p by ring]
        _ = singularValues H i * singularValues H i ^ (p - 1) := by
          rw [Real.rpow_add_of_nonneg (singularValues_nonneg H i)
            zero_le_one (sub_nonneg.mpr hp), Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (singularValues_nonneg H i) hi (sub_nonneg.mpr hp))
          (singularValues_nonneg H i)
    _ = H.trace.re ^ p := by
      rw [← Finset.sum_mul, hsum]
      calc
        H.trace.re * H.trace.re ^ (p - 1) =
            H.trace.re ^ (1 : ℝ) * H.trace.re ^ (p - 1) := by rw [Real.rpow_one]
        _ = _ := by
          rw [← Real.rpow_add_of_nonneg htrace0 zero_le_one (sub_nonneg.mpr hp),
            show 1 + (p - 1) = p by ring]

private theorem reflection_trace_power (Z Q : Matrix n n ℂ) (hZ : Z.PosSemidef)
    (hQ : Q.PosSemidef) (hQQ : Q * Q = Q) :
    (CFC.rpow ((1 - Q) * Z * (1 - Q) + Q * Z * Q) (3 / 2)).trace.re ≤
      (CFC.rpow Z (3 / 2)).trace.re := by
  have hproj : IsStarProjection Q :=
    isStarProjection_iff'.2 ⟨hQQ, hQ.isHermitian.eq⟩
  let U : Matrix.unitaryGroup n ℂ := ⟨2 * Q - 1, hproj.two_mul_sub_one_mem_unitary⟩
  have hU : U.valᴴ = U.val := by
    change (2 * Q - 1)ᴴ = 2 * Q - 1
    rw [two_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, hQ.isHermitian.eq]
  let Z' := U.val * Z * U.valᴴ
  have hZ' : Z'.PosSemidef := hZ.mul_mul_conjTranspose_same U.val
  have hmid : (1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • Z' =
      (1 - Q) * Z * (1 - Q) + Q * Z * Q := by
    dsimp only [Z']
    rw [hU]
    change (1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • ((2 * Q - 1) * Z * (2 * Q - 1)) = _
    simp only [two_mul, sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one]
    module
  have htrace : (CFC.rpow Z' (3 / 2)).trace = (CFC.rpow Z (3 / 2)).trace := by
    rw [CFC.rpow_eq_pow, CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hZ'.nonneg,
      CFC.rpow_eq_cfc_real hZ.nonneg]
    change (cfc (fun x : ℝ => x ^ (3 / 2 : ℝ)) (U.val * Z * U.valᴴ)).trace = _
    rw [show U.valᴴ = ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) from rfl,
      Matrix.cfc_conj_unitary (A := Z), Matrix.trace_mul_cycle]
    rw [show (↑U⁻¹ : Matrix n n ℂ) * U.val = 1 from Matrix.UnitaryGroup.star_mul_self U,
      one_mul]
  have hconvex := convexOn_rpow (𝓐 := Matrix n n ℂ)
    (p := 3 / 2) (by norm_num : (3 / 2 : ℝ) ∈ Set.Icc 1 2)
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := hconvex.2 hZ.nonneg hZ'.nonneg hhalf hhalf
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  change CFC.rpow ((1 / 2 : ℝ) • Z + (1 / 2 : ℝ) • Z') (3 / 2) ≤
    (1 / 2 : ℝ) • CFC.rpow Z (3 / 2) + (1 / 2 : ℝ) • CFC.rpow Z' (3 / 2) at h
  rw [hmid] at h
  have ht := (Matrix.tracePositiveLinearMap n ℝ ℂ).monotone h
  change (CFC.rpow ((1 - Q) * Z * (1 - Q) + Q * Z * Q) (3 / 2)).trace ≤
    ((1 / 2 : ℝ) • CFC.rpow Z (3 / 2) + (1 / 2 : ℝ) • CFC.rpow Z' (3 / 2)).trace at ht
  have hre := (Complex.le_def.mp ht).1
  simp only [Matrix.trace_add, Matrix.trace_smul, htrace,
    Complex.add_re, Complex.smul_re, smul_eq_mul] at hre
  linarith only [hre]

/-- Pinching by the unit-vector projection retains the exact scalar block in the Schatten power. -/
theorem rank_one_pinching (Z : Matrix n n ℂ) (hZ : Z.PosSemidef)
    (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    let Q := vecMulVec v (star v)
    let B := (1 - Q) * Z * (1 - Q)
    schattenNorm B (3 / 2) ^ (3 / 2 : ℝ) + (Q * Z).trace.re ^ (3 / 2 : ℝ) ≤
      schattenNorm Z (3 / 2) ^ (3 / 2 : ℝ) := by
  let Q := vecMulVec v (star v)
  let P : Matrix n n ℂ := 1 - Q
  let B := P * Z * P
  let z := (Q * Z).trace.re
  obtain ⟨hQ, hQQ, hQtrace⟩ := unit_projection v hv
  have hP : P.IsHermitian := Matrix.isHermitian_one.sub hQ.isHermitian
  have hB : B.PosSemidef := by
    simpa only [hP.eq] using hZ.mul_mul_conjTranspose_same P
  have hQP : P * Q = 0 := by
    change (1 - Q) * Q = 0
    rw [sub_mul, one_mul, hQQ, sub_self]
  have hBQ : B * Q = 0 := by
    change (P * Z * P) * Q = 0
    rw [Matrix.mul_assoc (P * Z), hQP, mul_zero]
  have hz := Complex.nonneg_iff.mp (hQ.trace_mul_nonneg hZ)
  have hreal : (Q * Z).trace = (z : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using hz.2.symm)
  have hblock : Q * Z * Q = z • Q := by
    have hscalar : ((star v) ᵥ* Z) ⬝ᵥ v = (z : ℂ) := by
      simpa only [Q, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
        dotProduct_comm v] using hreal
    change (vecMulVec v (star v) * Z) * vecMulVec v (star v) = z • vecMulVec v (star v)
    rw [Matrix.vecMulVec_mul v (star v) Z, Matrix.vecMulVec_mul_vecMulVec, hscalar]
    ext i j
    simp [Matrix.vecMulVec_apply, Complex.real_smul, mul_left_comm]
  have hsplit := orthogonal_projection_power_split hB hQ hQQ hBQ
    (by rw [hQtrace, Complex.one_re]) hz.1
  have hpinch := reflection_trace_power Z Q hZ hQ hQQ
  rw [hblock, hsplit] at hpinch
  change schattenNorm B (3 / 2) ^ (3 / 2 : ℝ) + z ^ (3 / 2 : ℝ) ≤ _
  rwa [schatten_rpow_of_psd hB (by norm_num : (0 : ℝ) < 3 / 2),
    schatten_rpow_of_psd hZ (by norm_num : (0 : ℝ) < 3 / 2)]

/-- A positive matrix map with a PSD (3\to4) bound loses the stated Schatten power
on a PSD input with a unit kernel vector whose projection has the given output floor. -/
theorem kernel_schatten_deficit [Nonempty m]
    (T : MatrixMap n m ℂ) (hT : T.IsPositive)
    {K₀ μ : ℝ} (hμ : 0 ≤ μ)
    (hbound : ∀ A : Matrix n n ℂ, A.PosSemidef →
      schattenNorm (T A) 4 ≤ K₀ * schattenNorm A 3)
    (X : Matrix n n ℂ) (hX : X.PosSemidef)
    (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) (hker : X *ᵥ v = 0)
    (hfloor : μ • (1 : Matrix m m ℂ) ≤ T (vecMulVec v (star v))) :
    schattenNorm (T X) 4 ^ (3 / 2 : ℝ) ≤
      (K₀ ^ (3 / 2 : ℝ) - μ ^ (3 / 2 : ℝ)) * schattenNorm X 3 ^ (3 / 2 : ℝ) := by
  let Q := vecMulVec v (star v)
  let P : Matrix n n ℂ := 1 - Q
  obtain ⟨hQ, hQQ, hQtrace⟩ := unit_projection v hv
  have hin : schattenNorm Q 3 = 1 := schatten_of_unit_projection hQ hQQ hQtrace (by norm_num)
  have hf : μ ≤ K₀ := by
    let j : m := Classical.choice ‹Nonempty m›
    let w : m → ℂ := Pi.single j 1
    have hw : star w ⬝ᵥ w = 1 := by simp [w, Pi.star_single, dotProduct_single]
    let R := vecMulVec w (star w)
    obtain ⟨hR, hRR, hRtrace⟩ := unit_projection w hw
    have hout : schattenNorm R (4 / 3) = 1 :=
      schatten_of_unit_projection hR hRR hRtrace (by norm_num)
    have hl := trace_floor hfloor hR
    have hu := trace_mul_le_schatten (T Q) R (p := 4) (q := 4 / 3)
      (by norm_num) (by norm_num) (by norm_num)
    calc
      μ ≤ (T Q * R).trace.re := by simpa only [hRtrace, Complex.one_re, mul_one] using hl
      _ ≤ schattenNorm (T Q) 4 := by simpa only [hout, mul_one] using hu
      _ ≤ K₀ := by simpa only [hin, mul_one] using hbound Q hQ
  have hK₀ := hμ.trans hf
  have hp : (0 : ℝ) < 3 / 2 := by norm_num
  have hcoeff : 0 ≤ K₀ ^ (3 / 2 : ℝ) - μ ^ (3 / 2 : ℝ) :=
    sub_nonneg.mpr (Real.rpow_le_rpow hμ hf hp.le)
  let Y := T X
  let a := schattenNorm Y 4
  have ha : 0 ≤ a := schattenNorm_nonneg _ _
  change a ^ (3 / 2 : ℝ) ≤ _
  by_cases ha₀ : a = 0
  · rw [ha₀, Real.zero_rpow hp.ne']
    exact mul_nonneg hcoeff (Real.rpow_nonneg (schattenNorm_nonneg _ _) _)
  let H := Y ^ (3 : ℕ)
  let Z := T.dual H
  let B := P * Z * P
  let b := a ^ (3 : ℝ)
  have hb : 0 < b := Real.rpow_pos_of_pos (lt_of_le_of_ne ha (Ne.symm ha₀)) _
  obtain ⟨hH, hnormH, hYH⟩ := cube_witness (hT hX)
  have hZ : Z.PosSemidef := hT.dual hH
  have hZbound : schattenNorm Z (3 / 2) ≤ K₀ * b := by
    have h := adjoint_bound T hT hK₀ hbound H hH
    change schattenNorm Z (3 / 2) ≤ K₀ * schattenNorm (Y ^ (3 : ℕ)) (4 / 3) at h
    rw [hnormH] at h
    exact h
  have hZpow := Real.rpow_le_rpow (schattenNorm_nonneg Z _) hZbound hp.le
  rw [Real.mul_rpow hK₀ hb.le] at hZpow
  have hz : μ * b ≤ (Q * Z).trace.re := by
    calc
      μ * b ≤ μ * H.trace.re := by
        apply mul_le_mul_of_nonneg_left _ hμ
        exact hnormH.symm.le.trans (schatten_le_psd_trace hH (p := 4 / 3) (by norm_num))
      _ ≤ (T Q * H).trace.re := trace_floor hfloor hH
      _ = (Q * Z).trace.re := congrArg Complex.re (MatrixMap.Dual.trace_eq T Q H)
  have hzpow := Real.rpow_le_rpow (mul_nonneg hμ hb.le) hz hp.le
  rw [Real.mul_rpow hμ hb.le] at hzpow
  have hpinch : schattenNorm B (3 / 2) ^ (3 / 2 : ℝ) +
      (Q * Z).trace.re ^ (3 / 2 : ℝ) ≤ schattenNorm Z (3 / 2) ^ (3 / 2 : ℝ) :=
    rank_one_pinching Z hZ v hv
  have hBbound : schattenNorm B (3 / 2) ^ (3 / 2 : ℝ) ≤
      (K₀ ^ (3 / 2 : ℝ) - μ ^ (3 / 2 : ℝ)) * b ^ (3 / 2 : ℝ) := by
    rw [sub_mul]
    linarith only [hpinch, hzpow, hZpow]
  have hXQ : X * Q = 0 := by simp only [Q, Matrix.mul_vecMulVec, hker, Matrix.zero_vecMulVec]
  have hQX : Q * X = 0 := by
    have hQH : Qᴴ = Q := hQ.isHermitian.eq
    simpa only [Matrix.conjTranspose_mul, hX.isHermitian.eq, hQH,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hXQ
  have hXP : X * P = X := by
    change X * (1 - Q) = X
    rw [mul_sub, mul_one, hXQ, sub_zero]
  have hPX : P * X = X := by
    change (1 - Q) * X = X
    rw [sub_mul, one_mul, hQX, sub_zero]
  have hpair : (X * B).trace = (X * Z).trace := by
    change (X * (P * Z * P)).trace = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc X P Z, hXP,
      Matrix.trace_mul_cycle, hPX]
  have hab : a * b = a ^ (4 : ℝ) := by
    change a * a ^ (3 : ℝ) = _
    rw [show (4 : ℝ) = 1 + 3 by norm_num,
      Real.rpow_add_of_nonneg ha zero_le_one (by norm_num), Real.rpow_one]
  have hholder : a * b ≤ schattenNorm X 3 * schattenNorm B (3 / 2) := by
    calc
      a * b = (Y * H).trace.re := hab.trans hYH.symm
      _ = (X * Z).trace.re := congrArg Complex.re (MatrixMap.Dual.trace_eq T X H)
      _ = (X * B).trace.re := congrArg Complex.re hpair.symm
      _ ≤ _ := trace_mul_le_schatten X B (p := 3) (q := 3 / 2)
        (by norm_num) (by norm_num) (by norm_num)
  have hholderPow := Real.rpow_le_rpow (mul_nonneg ha hb.le) hholder hp.le
  rw [Real.mul_rpow ha hb.le,
    Real.mul_rpow (schattenNorm_nonneg _ _) (schattenNorm_nonneg _ _)] at hholderPow
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hb (3 / 2 : ℝ))
  calc
    _ ≤ schattenNorm X 3 ^ (3 / 2 : ℝ) * schattenNorm B (3 / 2) ^ (3 / 2 : ℝ) :=
      hholderPow
    _ ≤ schattenNorm X 3 ^ (3 / 2 : ℝ) *
        ((K₀ ^ (3 / 2 : ℝ) - μ ^ (3 / 2 : ℝ)) * b ^ (3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hBbound (Real.rpow_nonneg (schattenNorm_nonneg _ _) _)
    _ = _ := by ring

#print axioms rank_one_pinching
#print axioms kernel_schatten_deficit

end KernelSchattenDeficit
