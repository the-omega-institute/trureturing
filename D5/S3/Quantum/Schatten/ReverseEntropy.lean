/- GID: D5/S3/Quantum/Schatten/ReverseEntropy
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/ReverseEntropy
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Dyadic finite covers of real Schatten balls in the reverse direction. -/

import D5.S3.HilbertOperators.Approximation.FiniteSpectralTruncation
import D5.S3.Quantum.Entanglement.EntanglementBreaking.BallNet
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Nat.Log

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Schatten.ReverseEntropy

open Set Metric Module ContinuousLinearMap D5.S3.HilbertOperators.Approximation.FiniteSpectralTruncation
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

noncomputable section

/-- The ambient rectangular net uses the Euclidean operator norm and real dimension `Nk`. -/
private theorem exists_rectangular_op_net (N k : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : Finset (Matrix (Fin N) (Fin k) ℝ),
      (↑C : Set (Matrix (Fin N) (Fin k) ℝ)) ⊆ closedBall 0 1 ∧
      IsCover ε (closedBall (0 : Matrix (Fin N) (Fin k) ℝ) 1) C ∧
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ (N * k) := by
  obtain ⟨C, hC, hCover, hCard⟩ :=
    D5.S3.Quantum.Entanglement.EntanglementBreaking.exists_finset_net_unitBall
      (E := Matrix (Fin N) (Fin k) ℝ) (S := closedBall 0 1) Subset.rfl
      (show 0 < (ε : ℝ) from hε)
  refine ⟨C, hC, ?_, by simpa [Module.finrank_matrix] using hCard⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hCover x hx
  refine ⟨y, hy, ?_⟩
  change edist x y ≤ (ε : ℝ≥0∞)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hxy

/-- A product of internal factor nets introduces at most the sum of the two errors,
scaled by the first factor's radius. -/
private theorem op_mul_sub_mul_le {N k : ℕ}
    (X X' : Matrix (Fin N) (Fin k) ℝ) (Y Y' : Matrix (Fin k) (Fin N) ℝ)
    {R δ : ℝ} (hX' : ‖X'‖ ≤ R) (hY : ‖Y‖ ≤ 1)
    (hXX' : ‖X - X'‖ ≤ R * δ) (hYY' : ‖Y - Y'‖ ≤ δ) :
    ‖X * Y - X' * Y'‖ ≤ 2 * (R * δ) := by
  have hdecomp : X * Y - X' * Y' = (X - X') * Y + X' * (Y - Y') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  calc
    _ ≤ ‖(X - X') * Y‖ + ‖X' * (Y - Y')‖ := hdecomp ▸ norm_add_le _ _
    _ ≤ ‖X - X'‖ * ‖Y‖ + ‖X'‖ * ‖Y - Y'‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ R * δ * 1 + R * δ :=
      add_le_add (mul_le_mul hXX' hY (norm_nonneg _) ((norm_nonneg _).trans hXX'))
        (mul_le_mul hX' hYY' (norm_nonneg _) ((norm_nonneg _).trans hX'))
    _ = _ := by ring

/-- Two rectangular nets give a single finite family covering all products of real
contractions in the Euclidean operator norm. -/
private theorem exists_factorProduct_op_net (N k : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : Finset (Matrix (Fin N) (Fin N) ℝ),
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ (2 * N * k) ∧
      ∀ (X : Matrix (Fin N) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin N) ℝ),
        ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ∃ Z ∈ C, ‖X * Y - Z‖ ≤ 2 * (ε : ℝ) := by
  classical
  obtain ⟨A, hAint, hAcov, hAcard⟩ := exists_rectangular_op_net N k hε
  obtain ⟨B, _, hBcov, hBcard⟩ := exists_rectangular_op_net k N hε
  let C := (A ×ˢ B).image fun pair => pair.1 * pair.2
  refine ⟨C, ?_, ?_⟩
  · calc
      (C.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
        exact_mod_cast (Finset.card_image_le.trans_eq (Finset.card_product A B))
      _ ≤ (1 + 2 / (ε : ℝ)) ^ (N * k) * (1 + 2 / (ε : ℝ)) ^ (k * N) :=
        mul_le_mul hAcard hBcard (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, Nat.mul_comm k N, ← two_mul, Nat.mul_assoc]
  intro X Y hX hY
  have hXmem : X ∈ closedBall (0 : Matrix (Fin N) (Fin k) ℝ) 1 := by
    simpa [Metric.mem_closedBall] using hX
  have hYmem : Y ∈ closedBall (0 : Matrix (Fin k) (Fin N) ℝ) 1 := by
    simpa [Metric.mem_closedBall] using hY
  obtain ⟨X', hX', hXX'⟩ := hAcov hXmem
  obtain ⟨Y', hY', hYY'⟩ := hBcov hYmem
  have hX'int : ‖X'‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hAint hX'
  have hXd : ‖X - X'‖ ≤ (ε : ℝ) := by
    simpa [dist_eq_norm] using NNReal.coe_le_coe.mpr (edist_le_coe.mp hXX')
  have hYd : ‖Y - Y'‖ ≤ (ε : ℝ) := by
    simpa [dist_eq_norm] using NNReal.coe_le_coe.mpr (edist_le_coe.mp hYY')
  refine ⟨X' * Y', ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(X', Y'), Finset.mem_product.mpr ⟨hX', hY'⟩, rfl⟩
  · simpa using op_mul_sub_mul_le X X' Y Y' hX'int hY (by simpa using hXd) hYd

/-- The singular-value list satisfies the prefix estimate in the unnormalized unit ball.
Lean indexes the list from zero. -/
private theorem singularValue_rpow_le_inv_index
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) {q : ℝ} (hq : 0 < q)
    {i N : ℕ} (hi : i < N)
    (hUnit : ∑ j ∈ Finset.range N, T.singularValues j ^ q ≤ 1) :
    T.singularValues i ^ q ≤ 1 / ((i : ℝ) + 1) := by
  have hSum : ((i : ℝ) + 1) * T.singularValues i ^ q ≤ 1 := calc
    _ = ∑ _j ∈ Finset.range (i + 1), T.singularValues i ^ q := by
      simp [add_mul]
    _ ≤ ∑ j ∈ Finset.range (i + 1), T.singularValues j ^ q := by
      refine Finset.sum_le_sum fun j hj => Real.rpow_le_rpow (T.singularValues_nonneg i) ?_ hq.le
      exact T.singularValues_antitone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ ≤ ∑ j ∈ Finset.range N, T.singularValues j ^ q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi)
        (fun j _ _ => Real.rpow_nonneg (T.singularValues_nonneg j) q)
    _ ≤ 1 := hUnit
  exact (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hSum)

/-- Interpolation for an unnormalized finite singular-value list. -/
private theorem sum_rpow_le_mul_sum_rpow {ι : Type*} [Fintype ι] (s : ι → ℝ)
    {q p M : ℝ} (hq : 0 < q) (hqp : q < p) (hs : ∀ i, 0 ≤ s i)
    (hM : ∀ i, s i ≤ M) :
    (∑ i, s i ^ p) ≤ M ^ (p - q) * ∑ i, s i ^ q := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have heq : s i ^ p = s i ^ (p - q) * s i ^ q := by
    rw [← Real.rpow_add_of_nonneg (hs i) (sub_nonneg.mpr hqp.le) hq.le]
    congr 1
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (hs i) (hM i) (sub_nonneg.mpr hqp.le))
    (Real.rpow_nonneg (hs i) q)

abbrev Square (N : ℕ) := Matrix (Fin N) (Fin N) ℝ

/-- The indexed, zero-extended singular values for the real Euclidean matrix map. -/
def singularValue {N : ℕ} (A : Square N) : ℕ → ℝ := A.toEuclideanLin.singularValues

/-- The unnormalized `q`-power sum of the singular values. -/
def powerSum {N : ℕ} (q : ℝ) (A : Square N) : ℝ :=
  ∑ j ∈ Finset.range N, singularValue A j ^ q

/-- The dyadic operator-norm radius `(2^ℓ)^(-1/q)`. -/
def blockRadius (q : ℝ) (ℓ : ℕ) : ℝ := (2 : ℝ) ^ (-(ℓ : ℝ) / q)

/-- The unit power-sum bounds the first singular value in each dyadic block.
Indices at and beyond the dimension use the zero extension. -/
private theorem singularValue_blockStart_le {N : ℕ} (A : Square N) {q : ℝ}
    (hq : 0 < q) (hA : powerSum q A ≤ 1) (ℓ : ℕ) :
    singularValue A (blockStart ℓ) ≤ blockRadius q ℓ := by
  by_cases h : blockStart ℓ < N
  · have hpow := singularValue_rpow_le_inv_index A.toEuclideanLin hq h hA
    have hIndex : ((blockStart ℓ : ℕ) : ℝ) + 1 = (2 : ℝ) ^ ℓ := by
      have heq : blockStart ℓ + 1 = 2 ^ ℓ := by
        unfold blockStart
        have hp : 0 < (2 : ℕ) ^ ℓ := by positivity
        omega
      exact_mod_cast heq
    rw [hIndex] at hpow
    calc
      singularValue A (blockStart ℓ) ≤ (1 / (2 : ℝ) ^ ℓ) ^ q⁻¹ :=
        (Real.le_rpow_inv_iff_of_pos (A.toEuclideanLin.singularValues_nonneg _) (by positivity)
          hq).2 hpow
      _ = blockRadius q ℓ := by
        rw [blockRadius, one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  · rw [singularValue, A.toEuclideanLin.singularValues_of_finrank_le
      (by simpa only [finrank_euclideanSpace_fin] using (Nat.le_of_not_gt h))]
    exact Real.rpow_nonneg (by norm_num) _

/-- The Euclidean matrix representation for rectangular real operators. -/
abbrev matrixToCLM (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

/-- The real dyadic matrix blocks are taken using the Euclidean operator norm. -/
def matrixBlock {N : ℕ} (A : Square N) (ℓ : ℕ) : Square N :=
  (matrixToCLM N N).symm (dyadicBlock (matrixToCLM N N A) ℓ)

/-- Each dyadic block of a real Schatten unit ball has rank at most its nominal length
and fits the exact dyadic operator-norm radius. -/
private theorem matrixBlock_rank_norm {N : ℕ} (A : Square N) {q : ℝ}
    (hq : 0 < q) (hA : powerSum q A ≤ 1) (ℓ : ℕ) :
    finrank ℝ (matrixBlock A ℓ).toEuclideanLin.range ≤ 2 ^ ℓ ∧
      ‖matrixBlock A ℓ‖ ≤ blockRadius q ℓ := by
  have h := dyadicBlock_rank_norm (matrixToCLM N N A) ℓ
  change finrank ℝ (matrixToCLM N N (matrixBlock A ℓ)).range ≤ 2 ^ ℓ ∧
    ‖matrixToCLM N N (matrixBlock A ℓ)‖ ≤ blockRadius q ℓ
  have hBlock : matrixToCLM N N (matrixBlock A ℓ) = dyadicBlock (matrixToCLM N N A) ℓ :=
    (matrixToCLM N N).apply_symm_apply _
  rw [hBlock]
  exact ⟨h.1, h.2.trans (singularValue_blockStart_le A hq hA ℓ)⟩

private theorem norm_sub_sum_matrixBlock {N : ℕ} (A : Square N) (L : ℕ) :
    ‖A - ∑ ℓ ∈ Finset.range L, matrixBlock A ℓ‖ = singularValue A (blockStart L) := by
  change ‖matrixToCLM N N (A - ∑ ℓ ∈ Finset.range L, matrixBlock A ℓ)‖ =
    (matrixToCLM N N A).toLinearMap.singularValues (blockStart L)
  rw [map_sub, map_sum]
  simpa only [matrixBlock, LinearEquiv.apply_symm_apply] using
    norm_sub_sum_dyadicBlock (matrixToCLM N N A) L

/-- Keeping blocks `0` through `L` in the unit ball leaves a tail at most `(2^L)^(-1/q)`. -/
private theorem matrixBlock_tail {N : ℕ} (A : Square N) {q : ℝ} (hq : 0 < q)
    (hA : powerSum q A ≤ 1) (L : ℕ) :
    ‖A - ∑ ℓ ∈ Finset.range (L + 1), matrixBlock A ℓ‖ ≤ blockRadius q L := by
  rw [norm_sub_sum_matrixBlock]
  have hIndex : blockStart L ≤ blockStart (L + 1) :=
    (Nat.le_add_right _ _).trans_eq (blockStart_succ L).symm
  exact (A.toEuclideanLin.singularValues_antitone hIndex).trans
    (singularValue_blockStart_le A hq hA L)

private theorem matrixToCLM_mul {m n k : ℕ}
    (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin n) ℝ) :
    matrixToCLM m n (X * Y) = matrixToCLM m k X ∘L matrixToCLM k n Y := by
  have h : (X * Y).toEuclideanLin = X.toEuclideanLin.comp Y.toEuclideanLin := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_mul _ _ _ X Y
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h x

/-- Every real rank-`≤ k` matrix factors through `ℝ^k` with one factor bounded
by the original operator norm and the other by one. -/
private theorem exists_factor_of_rank_le {m n k : ℕ} (Z : Matrix (Fin m) (Fin n) ℝ)
    (hZ : finrank ℝ Z.toEuclideanLin.range ≤ k) :
    ∃ (X : Matrix (Fin m) (Fin k) ℝ) (Y : Matrix (Fin k) (Fin n) ℝ),
      Z = X * Y ∧ ‖X‖ ≤ ‖Z‖ ∧ ‖Y‖ ≤ 1 := by
  let T := matrixToCLM m n Z
  let W := T.kerᗮ
  have hDim : finrank ℝ W ≤ k := by
    have hp := T.ker.finrank_add_finrank_orthogonal
    have hr := T.toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ T.range ≤ k at hZ
    change finrank ℝ T.ker + finrank ℝ W = _ at hp
    omega
  let e : W →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hDim)).comp
      (stdOrthonormalBasis ℝ W).repr.toLinearIsometry
  let J := e.toContinuousLinearMap
  let S := T ∘L W.subtypeₗᵢ.toContinuousLinearMap
  let X := (matrixToCLM m k).symm (S ∘L J.adjoint)
  let Y := (matrixToCLM k n).symm (J ∘L W.orthogonalProjectionOnto)
  have hX : matrixToCLM m k X = S ∘L J.adjoint := (matrixToCLM m k).apply_symm_apply _
  have hY : matrixToCLM k n Y = J ∘L W.orthogonalProjectionOnto :=
    (matrixToCLM k n).apply_symm_apply _
  have hJ : ‖J‖ ≤ 1 := e.norm_toContinuousLinearMap_le
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · apply (matrixToCLM m n).injective
    change T = _
    rw [matrixToCLM_mul, hX, hY, comp_assoc, ← comp_assoc J.adjoint, e.adjoint_comp_self,
      one_def, id_comp]
    apply ContinuousLinearMap.ext
    intro x
    change T x = T (T.kerᗮ.starProjection x)
    rw [Submodule.starProjection_orthogonal_val, map_sub]
    have hz : T (T.ker.starProjection x) = 0 := T.ker.starProjection_apply_mem x
    rw [hz, sub_zero]
  · change ‖matrixToCLM m k X‖ ≤ ‖T‖
    rw [hX]
    calc
      _ ≤ ‖S‖ * ‖J.adjoint‖ := opNorm_comp_le _ _
      _ ≤ (‖T‖ * 1) * 1 := by
        rw [LinearIsometryEquiv.norm_map]
        exact mul_le_mul
          ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
            W.subtypeₗᵢ.norm_toContinuousLinearMap_le (norm_nonneg _)))
          hJ (norm_nonneg _) (by positivity)
      _ = ‖T‖ := by simp
  · change ‖matrixToCLM k n Y‖ ≤ 1
    rw [hY]
    calc
      _ ≤ ‖J‖ * ‖W.orthogonalProjectionOnto‖ := opNorm_comp_le _ _
      _ ≤ 1 * 1 :=
        mul_le_mul hJ W.orthogonalProjectionOnto_norm_le
          (norm_nonneg W.orthogonalProjectionOnto) zero_le_one
      _ = 1 := one_mul _

/-- Rescaling the finite product net covers the entire real rank-`≤ k` operator ball.
At factor radius `ε`, the block error is `2 R ε`. -/
private theorem exists_lowRank_op_net (N k : ℕ) {R : ℝ} (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ C : Finset (Square N),
      (C.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ (2 * N * k) ∧
      ∀ Z : Square N, finrank ℝ Z.toEuclideanLin.range ≤ k → ‖Z‖ ≤ R →
        ∃ c ∈ C, ‖Z - c‖ ≤ R * (2 * (ε : ℝ)) := by
  classical
  obtain ⟨P, hP, hCover⟩ := exists_factorProduct_op_net N k hε
  let C := P.image (R • ·)
  have hCard : (C.card : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast (show C.card ≤ P.card from Finset.card_image_le)
  refine ⟨C, hCard.trans hP, ?_⟩
  intro Z hRank hNorm
  obtain ⟨X, Y, hXY, hX, hY⟩ := exists_factor_of_rank_le Z hRank
  have hXN : ‖R⁻¹ • X‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left (hX.trans hNorm) (inv_nonneg.mpr hR.le)).trans_eq
      (inv_mul_cancel₀ hR.ne')
  obtain ⟨c, hc, hError⟩ := hCover (R⁻¹ • X) Y hXN hY
  refine ⟨R • c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
  calc
    ‖Z - R • c‖ = ‖R • ((R⁻¹ • X) * Y - c)‖ := by
      rw [smul_sub, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, hXY]
    _ = R * ‖(R⁻¹ • X) * Y - c‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    _ ≤ _ := mul_le_mul_of_nonneg_left hError hR.le

/-- The integer controlling how rapidly the factor-net radii shrink. -/
noncomputable def decay (q : ℝ) : ℕ := ⌈1 + 1 / q⌉₊

/-- The uniform constant in the base-two exponent for the number of centers. -/
noncomputable def countConstant (q : ℝ) : ℕ := 4 * (3 + decay q)

/-- Half the relative block accuracy `2^(-bt)`. -/
noncomputable def factorRadius (b t : ℕ) : ℝ≥0 := ((2 : ℝ≥0) ^ (b * t + 1))⁻¹

private theorem factorRadius_pos (b t : ℕ) : 0 < factorRadius b t := by
  unfold factorRadius
  positivity

private theorem factor_base_le (b t : ℕ) :
    1 + 2 / (factorRadius b t : ℝ) ≤ (2 : ℝ) ^ (3 + b * t) := by
  have h : 1 ≤ (2 : ℝ) ^ (b * t) := one_le_pow₀ (by norm_num)
  simp only [factorRadius, NNReal.coe_inv, div_inv_eq_mul, pow_succ, pow_add]
  norm_num
  linarith

private theorem block_error_le {q : ℝ} {b L ℓ : ℕ}
    (hb : 1 + 1 / q ≤ (b : ℝ)) (hℓ : ℓ ≤ L) :
    blockRadius q ℓ * (2 * (factorRadius b (L - ℓ) : ℝ)) ≤
      blockRadius q L * (1 / 2 : ℝ) ^ (L - ℓ) := by
  let t := L - ℓ
  have ht : (t : ℝ) = (L : ℝ) - (ℓ : ℝ) := Nat.cast_sub hℓ
  have hFactor : 2 * (factorRadius b t : ℝ) = (2 : ℝ) ^ (-(b : ℝ) * (t : ℝ)) := by
    have hp : (2 : ℝ) ^ (b * t) ≠ 0 := by positivity
    rw [show -(b : ℝ) * (t : ℝ) = -((b * t : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    simp only [factorRadius, NNReal.coe_inv]
    change 2 * ((2 : ℝ) ^ (b * t + 1))⁻¹ = _
    rw [pow_succ]
    field_simp
  have hGeom : (1 / 2 : ℝ) ^ t = (2 : ℝ) ^ (-(t : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  change blockRadius q ℓ * (2 * (factorRadius b t : ℝ)) ≤
    blockRadius q L * (1 / 2 : ℝ) ^ t
  rw [blockRadius, blockRadius, hFactor, hGeom, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hb' : 1 ≤ (b : ℝ) - 1 / q := by linarith
  have hmul := mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  have heq : -(L : ℝ) / q = -(ℓ : ℝ) / q - (t : ℝ) / q := by
    rw [ht, sub_div]
    ring
  rw [heq]
  rw [sub_mul, one_mul, one_div, inv_mul_eq_div] at hmul
  linarith

private theorem block_error_sum_le (q : ℝ) (L : ℕ) :
    (∑ ℓ ∈ Finset.range (L + 1),
      blockRadius q ℓ * (2 * (factorRadius (decay q) (L - ℓ) : ℝ))) ≤
      2 * blockRadius q L := by
  have hGeom : (∑ ℓ ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ (L - ℓ)) ≤ 2 := by
    have hRev := Finset.sum_range_reflect (fun t => (1 / 2 : ℝ) ^ t) (L + 1)
    simp only [Nat.add_sub_cancel] at hRev
    rw [hRev]
    have h := geom_sum_mul_of_le_one (show (1 / 2 : ℝ) ≤ 1 by norm_num) (L + 1)
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (L + 1)]
  calc
    _ ≤ ∑ ℓ ∈ Finset.range (L + 1), blockRadius q L * (1 / 2 : ℝ) ^ (L - ℓ) :=
      Finset.sum_le_sum fun _ hℓ =>
        block_error_le (Nat.le_ceil _) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ))
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hGeom (by unfold blockRadius; positivity)

private theorem sum_pow_two_le (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℕ) ^ i) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

private theorem weighted_count_le (b L : ℕ) :
    (∑ ℓ ∈ Finset.range (L + 1), 2 ^ ℓ * (3 + b * (L - ℓ))) ≤
      (3 + b) * 2 ^ (L + 1) := by
  induction L with
  | zero => simp; omega
  | succ L ih =>
    have hStep :
        (∑ ℓ ∈ Finset.range (L + 1), 2 ^ ℓ * (3 + b * (L + 1 - ℓ))) =
          (∑ ℓ ∈ Finset.range (L + 1), 2 ^ ℓ * (3 + b * (L - ℓ))) +
            b * ∑ ℓ ∈ Finset.range (L + 1), 2 ^ ℓ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      have heq : L + 1 - ℓ = (L - ℓ) + 1 := by have := Finset.mem_range.mp hℓ; omega
      rw [heq]
      ring
    rw [Finset.sum_range_succ, hStep, Nat.sub_self, mul_zero, add_zero]
    calc
      _ ≤ (3 + b) * 2 ^ (L + 1) + b * 2 ^ (L + 1) + 2 ^ (L + 1) * 3 :=
        Nat.add_le_add_right (add_le_add ih (Nat.mul_le_mul_left _ (sum_pow_two_le _))) _
      _ = _ := by rw [pow_succ (2 : ℕ) (L + 1)]; ring

/-- Selecting a center for each summand and taking the sum multiplies the counts
and adds the errors. The same family of centers works for all inputs. -/
private theorem exists_sum_net {E : Type*} [SeminormedAddCommGroup E] {L : ℕ}
    (C : ℕ → Finset E) :
    ∃ D : Finset E, D.card ≤ ∏ ℓ ∈ Finset.range L, (C ℓ).card ∧
      ∀ (A : E) (B : ℕ → E) (R : ℝ) (ε : ℕ → ℝ),
        ‖A - ∑ ℓ ∈ Finset.range L, B ℓ‖ ≤ R →
        (∀ ℓ < L, ∃ c ∈ C ℓ, ‖B ℓ - c‖ ≤ ε ℓ) →
        ∃ d ∈ D, ‖A - d‖ ≤ R + ∑ ℓ ∈ Finset.range L, ε ℓ := by
  classical
  let D := (Fintype.piFinset fun i : Fin L => C i).image (fun f => ∑ i, f i)
  refine ⟨D, Finset.card_image_le.trans_eq ?_, ?_⟩
  · rw [Fintype.card_piFinset]
    exact Fin.prod_univ_eq_prod_range (fun ℓ => (C ℓ).card) L
  intro A B R ε hTail hBlock
  choose c hc he using fun i : Fin L => hBlock i i.isLt
  refine ⟨∑ i, c i, Finset.mem_image.mpr ⟨c, Fintype.mem_piFinset.mpr hc, rfl⟩, ?_⟩
  have hTail' : ‖A - ∑ i : Fin L, B i‖ ≤ R := by
    rwa [Fin.sum_univ_eq_sum_range]
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ‖(A - ∑ i : Fin L, B i) + ∑ i : Fin L, (B i - c i)‖ := by
      rw [Finset.sum_sub_distrib, sub_add_sub_cancel]
    _ ≤ ‖A - ∑ i : Fin L, B i‖ + ‖∑ i : Fin L, (B i - c i)‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hTail' ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => he i))

/-- Operator-norm cover of the unnormalized real Schatten unit ball at dyadic scale
`K = 2^L`. All centers are square real matrices. -/
private theorem exists_dyadic_op_cover (N : ℕ) {q : ℝ} (hq : 0 < q) (L : ℕ) :
    ∃ C : Finset (Square N),
      C.card ≤ 2 ^ (countConstant q * N * 2 ^ L) ∧
      ∀ A : Square N, powerSum q A ≤ 1 →
        ∃ c ∈ C, ‖A - c‖ ≤ 3 * blockRadius q L := by
  classical
  let b := decay q
  let e := fun ℓ : ℕ => factorRadius b (L - ℓ)
  let R := blockRadius q
  have hNet := fun ℓ : ℕ =>
    exists_lowRank_op_net N (2 ^ ℓ) (show 0 < R ℓ by unfold R blockRadius; positivity)
      (factorRadius_pos b (L - ℓ))
  choose D hDcard hDcover using hNet
  obtain ⟨C, hCcard, hCcover⟩ := exists_sum_net (L := L + 1) D
  refine ⟨C, hCcard.trans ?_, ?_⟩
  · let w := fun ℓ : ℕ => (2 * N * 2 ^ ℓ) * (3 + b * (L - ℓ))
    have hW : (∑ ℓ ∈ Finset.range (L + 1), w ℓ) ≤ countConstant q * N * 2 ^ L := by
      simp only [w, mul_assoc (2 * N), ← Finset.mul_sum]
      calc
        _ ≤ (2 * N) * ((3 + b) * 2 ^ (L + 1)) :=
          Nat.mul_le_mul_left _ (weighted_count_le b L)
        _ = _ := by unfold countConstant b; rw [pow_succ]; ring
    calc
      _ ≤ ∏ ℓ ∈ Finset.range (L + 1), (2 : ℕ) ^ (w ℓ) := by
        apply Finset.prod_le_prod
        intro ℓ _
        have h : ((D ℓ).card : ℝ) ≤ (2 : ℝ) ^ (w ℓ) := calc
          _ ≤ (1 + 2 / (e ℓ : ℝ)) ^ (2 * N * 2 ^ ℓ) := hDcard ℓ
          _ ≤ ((2 : ℝ) ^ (3 + b * (L - ℓ))) ^ (2 * N * 2 ^ ℓ) :=
            pow_le_pow_left₀ (by positivity) (factor_base_le _ _) _
          _ = _ := by rw [← pow_mul, Nat.mul_comm]
        exact_mod_cast h
      _ = (2 : ℕ) ^ (∑ ℓ ∈ Finset.range (L + 1), w ℓ) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ (by decide) hW
  · intro A hA
    obtain ⟨c, hc, he⟩ := hCcover A (matrixBlock A) (R L) (fun ℓ => R ℓ * (2 * (e ℓ : ℝ)))
      (matrixBlock_tail A hq hA L)
      (fun ℓ _ =>
        hDcover ℓ (matrixBlock A ℓ) (matrixBlock_rank_norm A hq hA ℓ).1
          (matrixBlock_rank_norm A hq hA ℓ).2)
    exact ⟨c, hc, he.trans (by linarith [block_error_sum_le q L])⟩

/-- The unnormalized Schatten gauge with finite positive exponent. -/
def finiteGauge {N : ℕ} (p : ℝ) (A : Square N) : ℝ := powerSum p A ^ (1 / p)

theorem singularValue_nonneg {N : ℕ} (A : Square N) (j : ℕ) :
    0 ≤ singularValue A j :=
  A.toEuclideanLin.singularValues_nonneg j

theorem powerSum_nonneg {N : ℕ} (p : ℝ) (A : Square N) : 0 ≤ powerSum p A :=
  Finset.sum_nonneg fun j _ => Real.rpow_nonneg (singularValue_nonneg A j) _

theorem singularValue_zero_index {N : ℕ} (A : Square N) :
    singularValue A 0 = ‖A‖ := by
  change A.toEuclideanLin.singularValues 0 = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖
  simpa only [LinearMap.coe_toContinuousLinearMap, truncate_zero, sub_zero] using
    (norm_sub_truncate (LinearMap.toContinuousLinearMap A.toEuclideanLin) 0).symm

private theorem singularValue_le_op {N : ℕ} (A : Square N) (j : ℕ) :
    singularValue A j ≤ ‖A‖ := by
  rw [← singularValue_zero_index]
  exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le j)

theorem finiteGauge_le_one_iff {N : ℕ} {p : ℝ} (hp : 0 < p) (A : Square N) :
    finiteGauge p A ≤ 1 ↔ powerSum p A ≤ 1 := by
  have h := Real.rpow_le_rpow_iff (powerSum_nonneg p A) zero_le_one
    (one_div_pos.mpr hp)
  simpa only [finiteGauge, Real.one_rpow] using h

private theorem sum_range_pairs (f : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range (2 * N), f j) =
      ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring

/-- The paired singular-value bound controls the full source power sum of a difference. -/
private theorem powerSum_sub_le {N : ℕ} {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (A B : Square N) :
    powerSum q (A - B) ≤ 2 * (powerSum q A + powerSum q B) := by
  calc
    powerSum q (A - B) ≤ ∑ j ∈ Finset.range (2 * N), singularValue (A - B) j ^ q := by
      unfold powerSum
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun j _ _ =>
          Real.rpow_nonneg (singularValue_nonneg (A - B) j) _)
    _ = ∑ j ∈ Finset.range N,
          (singularValue (A - B) (2 * j) ^ q + singularValue (A - B) (2 * j + 1) ^ q) :=
      sum_range_pairs _ _
    _ ≤ ∑ j ∈ Finset.range N, 2 * (singularValue A j ^ q + singularValue B j ^ q) := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨hodd, heven⟩ := matrix_singularValue_pair_sub_le A B j
      have he := Real.rpow_le_rpow (singularValue_nonneg (A - B) (2 * j)) heven hq.le
      have ho := Real.rpow_le_rpow (singularValue_nonneg (A - B) (2 * j + 1))
        (hodd.trans heven) hq.le
      have hadd := Real.rpow_add_le_add_rpow (singularValue_nonneg A j) (singularValue_nonneg B j) hq.le hq₁
      change _ ≤ (singularValue A j + singularValue B j) ^ q at he ho
      linarith
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, powerSum, powerSum]

/-- Any two source points at operator distance at most `M` satisfy the full finite
target-gauge estimate, without a rank restriction on their difference. -/
private theorem finiteGauge_sub_le_of_op {N : ℕ} {q p M : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (hqp : q < p) (A B : Square N)
    (hA : powerSum q A ≤ 1) (hB : powerSum q B ≤ 1) (hOp : ‖A - B‖ ≤ M) :
    finiteGauge p (A - B) ≤ (4 : ℝ) ^ (1 / p) * M ^ (1 - q / p) := by
  have hp : 0 < p := hq.trans hqp
  have hM : 0 ≤ M := (norm_nonneg _).trans hOp
  have hsum : powerSum p (A - B) ≤ M ^ (p - q) * powerSum q (A - B) := by
    have h := sum_rpow_le_mul_sum_rpow (fun j : Fin N => singularValue (A - B) j)
      hq hqp (fun j => singularValue_nonneg _ j) (fun j => (singularValue_le_op _ j).trans hOp)
    rw [Fin.sum_univ_eq_sum_range (fun j => singularValue (A - B) j ^ p),
      Fin.sum_univ_eq_sum_range (fun j => singularValue (A - B) j ^ q)] at h
    exact h
  have hqsum : powerSum q (A - B) ≤ 4 := by
    linarith [powerSum_sub_le hq hq₁ A B]
  have hpow : (p - q) * (1 / p) = 1 - q / p := by field_simp
  calc
    finiteGauge p (A - B) ≤ (M ^ (p - q) * 4) ^ (1 / p) := by
      exact Real.rpow_le_rpow (powerSum_nonneg _ _)
        (hsum.trans (mul_le_mul_of_nonneg_left hqsum (Real.rpow_nonneg hM _)))
        (one_div_pos.mpr hp).le
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hM _) (by norm_num), ← Real.rpow_mul hM, hpow, mul_comm]

private theorem op_sub_le_of_common_center {N : ℕ} {r : ℝ} (A B c : Square N)
    (ha : ‖A - c‖ ≤ r) (hb : ‖B - c‖ ≤ r) : ‖A - B‖ ≤ 2 * r :=
  (norm_sub_le_norm_sub_add_norm_sub A c B).trans (by
    rw [norm_sub_rev c B]
    linarith)

/-- The intersection of a closed operator ball with the source ball has this
diameter in the full target gauge. The operator estimate also gives the infinity endpoint. -/
private theorem source_intersection_diameter {N : ℕ} {q p r : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (hqp : q < p) (A B c : Square N)
    (hA : powerSum q A ≤ 1) (hB : powerSum q B ≤ 1)
    (ha : ‖A - c‖ ≤ r) (hb : ‖B - c‖ ≤ r) :
    ‖A - B‖ ≤ 2 * r ∧
      finiteGauge p (A - B) ≤ (4 : ℝ) ^ (1 / p) * (2 * r) ^ (1 - q / p) := by
  have hOp := op_sub_le_of_common_center A B c ha hb
  exact ⟨hOp, finiteGauge_sub_le_of_op hq hq₁ hqp A B hA hB hOp⟩

/-- Choose one source point in each nonempty intersection with a closed operator
ball. Each source point and its new center belong to a common original ball. -/
private theorem exists_recentered_cover {N : ℕ} {q r : ℝ} (C : Finset (Square N))
    (hCover : ∀ A : Square N, powerSum q A ≤ 1 → ∃ c ∈ C, ‖A - c‖ ≤ r) :
    ∃ D : Finset (Square N), D.card ≤ C.card ∧ (∀ B ∈ D, powerSum q B ≤ 1) ∧
      ∀ A : Square N, powerSum q A ≤ 1 →
        ∃ B ∈ D, ∃ c ∈ C, ‖A - c‖ ≤ r ∧ ‖B - c‖ ≤ r := by
  classical
  let E := C.filter fun c => ∃ B : Square N, powerSum q B ≤ 1 ∧ ‖B - c‖ ≤ r
  have hRep (c : {c // c ∈ E}) : ∃ B : Square N, powerSum q B ≤ 1 ∧ ‖B - c.1‖ ≤ r :=
    (Finset.mem_filter.mp c.2).2
  choose rep hSource hDist using hRep
  refine ⟨E.attach.image rep, Finset.card_image_le.trans ?_, ?_, ?_⟩
  · rw [Finset.card_attach]
    exact Finset.card_filter_le _ _
  · intro B hB
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hB
    exact hSource c
  · intro A hA
    obtain ⟨c, hc, ha⟩ := hCover A hA
    let i : {c // c ∈ E} := ⟨c, Finset.mem_filter.mpr ⟨hc, A, hA, ha⟩⟩
    exact ⟨rep i, Finset.mem_image_of_mem rep (Finset.mem_attach _ i), c, hc, ha, hDist i⟩

/-- A cover of the source unit ball by at most `count` closed target balls.
All centers are in the source ball. -/
def HasCover {N : ℕ} (q : ℝ) (gauge : Square N → ℝ) (count : ℕ) (radius : ℝ) : Prop :=
  ∃ C : Finset (Square N), C.card ≤ count ∧ (∀ B ∈ C, powerSum q B ≤ 1) ∧
    ∀ A : Square N, powerSum q A ≤ 1 → ∃ B ∈ C, gauge (A - B) ≤ radius

private theorem HasCover.mono {N k k' : ℕ} {q r r' : ℝ} {gauge : Square N → ℝ}
    (h : HasCover q gauge k r) (hk : k ≤ k') (hr : r ≤ r') : HasCover q gauge k' r' := by
  obtain ⟨C, hCard, hSource, hCover⟩ := h
  refine ⟨C, hCard.trans hk, hSource, fun A hA => ?_⟩
  obtain ⟨B, hB, hDist⟩ := hCover A hA
  exact ⟨B, hB, hDist.trans hr⟩

private theorem single_center {N : ℕ} {q : ℝ} {gauge : Square N → ℝ}
    (hq : 0 < q) (hUnit : ∀ A, powerSum q A ≤ 1 → gauge A ≤ 1) :
    HasCover q gauge 1 1 := by
  classical
  have hZero : powerSum q (0 : Square N) ≤ 1 := by
    simp [powerSum, singularValue, LinearMap.singularValues_zero, Real.zero_rpow hq.ne']
  refine ⟨{0}, by simp, ?_, ?_⟩
  · intro B hB
    rw [Finset.mem_singleton.mp hB]
    exact hZero
  · intro A hA
    exact ⟨0, Finset.mem_singleton_self _, by simpa only [sub_zero] using hUnit A hA⟩

private theorem op_le_one_of_powerSum_le_one {N : ℕ} {q : ℝ}
    (hq : 0 < q) (A : Square N) (hA : powerSum q A ≤ 1) : ‖A‖ ≤ 1 := by
  rw [← singularValue_zero_index]
  simpa [blockStart, blockRadius] using singularValue_blockStart_le A hq hA 0

private theorem finiteGauge_le_one_of_powerSum_le_one {N : ℕ} {q p : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) (A : Square N) (hA : powerSum q A ≤ 1) :
    finiteGauge p A ≤ 1 := by
  apply (finiteGauge_le_one_iff (hq.trans_le hqp) A).2
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hA
  exact Real.rpow_le_rpow_of_exponent_ge' (singularValue_nonneg A j)
    ((singularValue_le_op A j).trans (op_le_one_of_powerSum_le_one hq A hA)) hq.le hqp

/-- The scale factor before the reciprocal-exponent difference is applied. -/
def entropyScale (N m : ℕ) : ℝ := min 1 ((N : ℝ) / m)

private theorem one_le_countConstant (q : ℝ) : 1 ≤ countConstant q := by
  unfold countConstant
  omega

/-- Choose the largest power of two within the count budget, by taking the
integer base-two logarithm of the integer quotient. -/
private theorem exists_dyadic_scale {H N m : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N)
    (hLarge : H * N < m) (hmN : m ≤ N ^ 2) :
    ∃ L : ℕ, H * N * 2 ^ L ≤ m - 1 ∧ 2 ^ L ≤ N ∧ m ≤ 2 * (H * N * 2 ^ L) := by
  let budget := (m - 1) / (H * N)
  let L := Nat.log 2 budget
  have hHN : 0 < H * N := Nat.mul_pos hH hN
  have hBudget : 1 ≤ budget :=
    (Nat.le_div_iff_mul_le hHN).2 (by rw [one_mul]; omega)
  have hCount : H * N * 2 ^ L ≤ m - 1 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hHN).1 (Nat.pow_log_le_self 2 (by omega : budget ≠ 0))
  have hNext : m - 1 < 2 * (H * N * 2 ^ L) := by
    have h := (Nat.div_lt_iff_lt_mul hHN).1 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) budget)
    convert h using 1
    simp only [L, pow_succ]
    ring
  have hle : N * 2 ^ L ≤ N * N := calc
    N * 2 ^ L = 1 * N * 2 ^ L := by rw [one_mul]
    _ ≤ H * N * 2 ^ L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hH)
    _ ≤ m - 1 := hCount
    _ ≤ N * N := (Nat.sub_le _ _).trans (by simpa only [pow_two] using hmN)
  exact ⟨L, hCount, Nat.le_of_mul_le_mul_left hle hN, by omega⟩

private theorem select_cover {N m H : ℕ} {q α prefactor : ℝ} {gauge : Square N → ℝ}
    (hH : 1 ≤ H) (hN : 1 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N ^ 2)
    (hα : 0 ≤ α) (hPrefactor : 1 ≤ prefactor)
    (hUnit : HasCover q gauge 1 1)
    (hDyadic : ∀ L : ℕ, HasCover q gauge (2 ^ (H * N * 2 ^ L))
      (prefactor * (1 / ((2 ^ L : ℕ) : ℝ)) ^ α)) :
    HasCover q gauge (2 ^ (m - 1)) (prefactor * ((4 : ℝ) * H) ^ α * entropyScale N m ^ α) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hHR : 1 ≤ (H : ℝ) := by exact_mod_cast hH
  have hScale : 0 ≤ entropyScale N m := le_min zero_le_one (by positivity)
  rw [mul_assoc, ← Real.mul_rpow (by positivity) hScale]
  by_cases hSmall : m ≤ H * N
  · have hBase : 1 ≤ (4 : ℝ) * H * entropyScale N m := by
      unfold entropyScale
      by_cases hRatio : (N : ℝ) / m ≤ 1
      · rw [min_eq_right hRatio, ← mul_div_assoc]
        apply (le_div_iff₀ hmR).2
        have hSmallR : (m : ℝ) ≤ (H : ℝ) * N := by exact_mod_cast hSmall
        nlinarith [mul_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H) (Nat.cast_nonneg N)]
      · rw [min_eq_left (le_of_not_ge hRatio), mul_one]
        linarith
    refine hUnit.mono (one_le_pow₀ (by decide)) (one_le_mul_of_one_le_of_one_le hPrefactor ?_)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hBase hα
  · have hLarge : H * N < m := Nat.lt_of_not_ge hSmall
    obtain ⟨L, hCount, _, hScaleCount⟩ := exists_dyadic_scale hH hN hLarge hmN
    have hK : 0 < ((2 ^ L : ℕ) : ℝ) := by positivity
    have hNm : N ≤ m := by
      exact (show N ≤ H * N by simpa using Nat.mul_le_mul_right N hH).trans hLarge.le
    have hRatio : (N : ℝ) / m ≤ 1 := (div_le_one hmR).2 (by exact_mod_cast hNm)
    have hBase : 1 / ((2 ^ L : ℕ) : ℝ) ≤ (4 : ℝ) * H * entropyScale N m := by
      rw [entropyScale, min_eq_right hRatio, ← mul_div_assoc]
      apply (div_le_div_iff₀ hK hmR).2
      have hScaleR : (m : ℝ) ≤ 2 * ((H : ℝ) * N * ((2 ^ L : ℕ) : ℝ)) := by
        exact_mod_cast hScaleCount
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
        (Nat.cast_nonneg N)) hK.le]
    exact (hDyadic L).mono (pow_le_pow_right₀ (by decide) hCount)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hBase hα)
        (zero_le_one.trans hPrefactor))

private theorem blockRadius_eq_inverse_power (q : ℝ) (L : ℕ) :
    blockRadius q L = (1 / ((2 ^ L : ℕ) : ℝ)) ^ (1 / q) := by
  rw [blockRadius, Nat.cast_pow, Nat.cast_ofNat, one_div, ← Real.rpow_natCast,
    ← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private theorem dyadic_recentered_op_cover (N : ℕ) {q : ℝ} (hq : 0 < q) (L : ℕ) :
    HasCover q (fun A : Square N => ‖A‖) (2 ^ (countConstant q * N * 2 ^ L))
      (6 * blockRadius q L) := by
  obtain ⟨C, hCard, hCover⟩ := exists_dyadic_op_cover N hq L
  obtain ⟨D, hDCard, hSource, hRecenter⟩ := exists_recentered_cover C hCover
  refine ⟨D, hDCard.trans hCard, hSource, fun A hA => ?_⟩
  obtain ⟨B, hB, c, _, ha, hb⟩ := hRecenter A hA
  exact ⟨B, hB, (op_sub_le_of_common_center A B c ha hb).trans_eq (by ring)⟩

private theorem dyadic_finite_cover (N : ℕ) {q p : ℝ}
    (hq : 0 < q) (hq₁ : q ≤ 1) (hqp : q < p) (L : ℕ) :
    HasCover q (finiteGauge p : Square N → ℝ) (2 ^ (countConstant q * N * 2 ^ L))
      ((4 : ℝ) ^ (1 / p) * (6 : ℝ) ^ (1 - q / p) *
        (1 / ((2 ^ L : ℕ) : ℝ)) ^ (1 / q - 1 / p)) := by
  obtain ⟨C, hCard, hSource, hCover⟩ := dyadic_recentered_op_cover N hq L
  refine ⟨C, hCard, hSource, fun A hA => ?_⟩
  obtain ⟨B, hB, hOp⟩ := hCover A hA
  have hp : 0 < p := hq.trans hqp
  have hExp : (1 / q) * (1 - q / p) = 1 / q - 1 / p := by
    field_simp
  refine ⟨B, hB, (finiteGauge_sub_le_of_op hq hq₁ hqp A B hA (hSource B hB) hOp).trans_eq ?_⟩
  rw [Real.mul_rpow (by norm_num) (by unfold blockRadius; positivity),
    blockRadius_eq_inverse_power, ← Real.rpow_mul (by positivity), hExp, mul_assoc]

/-- Real reverse Schatten cover for every entropy index through the square dimension,
with the explicit constant for a strictly larger finite target exponent. -/
theorem exists_reverse_entropy_cover_finite {N m : ℕ} {q p : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N ^ 2) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hqp : q < p) :
    HasCover q (finiteGauge p : Square N → ℝ) (2 ^ (m - 1))
      ((4 : ℝ) ^ (1 / p) * (6 : ℝ) ^ (1 - q / p) *
        ((4 : ℝ) * countConstant q) ^ (1 / q - 1 / p) *
        entropyScale N m ^ (1 / q - 1 / p)) := by
  have hp : 0 < p := hq.trans hqp
  have hα : 0 ≤ 1 / q - 1 / p := sub_nonneg.mpr (one_div_le_one_div_of_le hq hqp.le)
  have hExp : 0 ≤ 1 - q / p := sub_nonneg.mpr ((div_le_one hp).2 hqp.le)
  have hPrefactor : 1 ≤ (4 : ℝ) ^ (1 / p) * (6 : ℝ) ^ (1 - q / p) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by norm_num) (one_div_pos.mpr hp).le)
      (Real.one_le_rpow (by norm_num) hExp)
  exact select_cover (one_le_countConstant q) hN hm hmN hα hPrefactor
    (single_center hq (finiteGauge_le_one_of_powerSum_le_one hq hqp.le))
    (dyadic_finite_cover N hq hq₁ hqp)

/-- Equal exponents give the radius-one cover with constant one. -/
theorem exists_reverse_entropy_cover_equal {N : ℕ} (m : ℕ) {q : ℝ} (hq : 0 < q) :
    HasCover q (finiteGauge q : Square N → ℝ) (2 ^ (m - 1)) 1 :=
  (single_center hq (fun A hA => (finiteGauge_le_one_iff hq A).2 hA)).mono
    (one_le_pow₀ (by decide)) le_rfl

/-- The infinite target exponent is the Euclidean operator norm. -/
theorem exists_reverse_entropy_cover_infty {N m : ℕ} {q : ℝ}
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hmN : m ≤ N ^ 2) (hq : 0 < q) :
    HasCover q (fun A : Square N => ‖A‖) (2 ^ (m - 1))
      (6 * ((4 : ℝ) * countConstant q) ^ (1 / q) * entropyScale N m ^ (1 / q)) := by
  apply select_cover (one_le_countConstant q) hN hm hmN (one_div_pos.mpr hq).le (by norm_num)
    (single_center hq (op_le_one_of_powerSum_le_one hq))
  intro L
  rw [← blockRadius_eq_inverse_power]
  exact dyadic_recentered_op_cover N hq L

end
end D5.S3.Quantum.Schatten.ReverseEntropy
