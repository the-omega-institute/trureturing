/- GID: D5/S3/Geometry/Lorentz/BivectorBoost
   generality: G
   mirror-B: none(waiver:no-external-blueprint-binding)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The axial Lorentz boost on the oriented bivector space. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Lorentz.SL2CLorentzCover4D
import D5.S3.Geometry.Lorentz.Urbantke
import D5.S3.Geometry.Lorentz.WeylNullScreen
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
Omega original.

The exterior square of the axial Lorentz boost has an explicit Euclidean
orthonormal eigenbasis in the oriented curvature coordinates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Geometry.Lorentz.BivectorBoost

open Matrix SL2CLorentzCover4D
open OmegaMath.SU2EulerCover (boostZ)
open scoped Matrix

/-- The ordered pair coordinates are 01, 02, 03, 23, 31, 12. -/
abbrev pairOrder : Fin 6 ≃ WeylNullScreen.PairIndex :=
  (finSumFinEquiv (m := 3) (n := 3)).symm

open private pairLeft pairRight from D5.S3.Geometry.Lorentz.Urbantke

private theorem wedge_apply {K : Type*} [CommRing K] (u v : Fin 4 → K)
    (i : WeylNullScreen.PairIndex) :
    WeylNullScreen.wedge u v i =
      u (pairLeft i) * v (pairRight i) - u (pairRight i) * v (pairLeft i) := rfl

set_option maxHeartbeats 1000000 in
/-- The exterior-square matrix acts on the same wedges as the Weyl curvature coordinates. -/
private theorem exteriorSquare_mulVec_wedge {K : Type*} [CommRing K]
    (A : Matrix (Fin 4) (Fin 4) K) (u v : Fin 4 → K) :
    Urbantke.exteriorSquare A *ᵥ WeylNullScreen.wedge u v =
      WeylNullScreen.wedge (A *ᵥ u) (A *ᵥ v) := by
  funext i
  rcases i with i | i <;>
    fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Urbantke.exteriorSquare, wedge_apply, pairLeft, pairRight,
      Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_four] <;>
    ring

/-- The oriented bivector matrix of the axial boost along the third spatial axis. -/
def axialBivectorMatrix (r : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (Urbantke.exteriorSquare (lorentzOfSL2C (boostZ r))).submatrix pairOrder pairOrder

/-- The axial boost mixes the pairs (01, 31) and (02, 23) and fixes 03 and 12. -/
private theorem axialBivectorMatrix_eq (r : ℝ) :
    let c := Real.cosh r
    let s := Real.sinh r
    axialBivectorMatrix r =
      !![c, 0, 0, 0, s, 0;
         0, c, 0, -s, 0, 0;
         0, 0, 1, 0, 0, 0;
         0, -s, 0, c, 0, 0;
         s, 0, 0, 0, c, 0;
         0, 0, 0, 0, 0, 1] := by
  dsimp only
  rw [axialBivectorMatrix, lorentzOfSL2C_boostZ]
  have hp : ∀ i : Fin 3,
      pairOrder.symm (.inl i) = (⟨i.val, by omega⟩ : Fin 6) := by
    intro i
    rfl
  have hq : ∀ i : Fin 3,
      pairOrder.symm (.inr i) = (⟨3 + i.val, by omega⟩ : Fin 6) := by
    intro i
    rfl
  have hpl : ∀ i : Fin 3, pairOrder (⟨i.val, by omega⟩ : Fin 6) = .inl i := by
    intro i
    rw [← hp i, Equiv.apply_symm_apply]
  have hqr : ∀ i : Fin 3, pairOrder (⟨3 + i.val, by omega⟩ : Fin 6) = .inr i := by
    intro i
    rw [← hq i, Equiv.apply_symm_apply]
  ext i j
  obtain ⟨i, rfl⟩ := pairOrder.symm.surjective i
  obtain ⟨j, rfl⟩ := pairOrder.symm.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.submatrix_apply, hp, hq, hpl, hqr] <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [Urbantke.exteriorSquare, pairLeft, pairRight]
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

/-- The orthonormal eigenvectors, as columns in the oriented pair coordinates. -/
def axialBivectorEigenbasis : Matrix (Fin 6) (Fin 6) ℝ :=
  let a := Real.sqrt 2 / 2
  !![a, 0, 0, a, 0, 0;
     0, a, 0, 0, a, 0;
     0, 0, 1, 0, 0, 0;
     0, -a, 0, 0, a, 0;
     a, 0, 0, -a, 0, 0;
     0, 0, 0, 0, 0, 1]

set_option maxHeartbeats 1000000 in
/-- An orthogonal diagonalization of the induced boost for every real rapidity. -/
private theorem axialBivector_orthogonal_diagonalization (r : ℝ) :
    let Q := axialBivectorEigenbasis
    Qᵀ * Q = 1 ∧
      axialBivectorMatrix r * Q =
        Q * diagonal ![Real.exp r, Real.exp r, 1, Real.exp (-r), Real.exp (-r), 1] := by
  dsimp only
  have ha : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = (1 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axialBivectorEigenbasis, Matrix.mul_apply,
        Fin.sum_univ_succ, ha] <;> nlinarith
  · rw [axialBivectorMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [axialBivectorEigenbasis, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      first | (rw [← Real.cosh_add_sinh r]; ring)
            | (rw [← Real.cosh_sub_sinh r]; ring)

private def axialDiagonal (r : ℝ) : Fin 6 → ℝ :=
  ![Real.exp r, Real.exp r, 1, Real.exp (-r), Real.exp (-r), 1]

private lemma axialDiagonal_norm (r : ℝ) :
    ‖fun i => (axialDiagonal r i : ℂ)‖ = Real.exp |r| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
    intro i
    have hp : Real.exp r ≤ Real.exp |r| := Real.exp_le_exp.mpr (le_abs_self _)
    have hn : Real.exp (-r) ≤ Real.exp |r| := Real.exp_le_exp.mpr (neg_le_abs _)
    have h1 : 1 ≤ Real.exp |r| := Real.one_le_exp (abs_nonneg _)
    fin_cases i <;>
      simp [axialDiagonal, hp, hn, h1, -Complex.ofReal_exp, -Complex.ofReal_neg]
  · obtain hr | hr := le_total 0 r
    · simpa [axialDiagonal, abs_of_nonneg hr, -Complex.ofReal_exp, -Complex.ofReal_neg] using
        (norm_le_pi_norm (fun i => (axialDiagonal r i : ℂ)) (0 : Fin 6))
    · simpa [axialDiagonal, abs_of_nonpos hr, -Complex.ofReal_exp, -Complex.ofReal_neg] using
        (norm_le_pi_norm (fun i => (axialDiagonal r i : ℂ)) (3 : Fin 6))

open scoped Matrix.Norms.L2Operator in
/-- The sharp Euclidean operator norm of the complexified bivector boost. -/
private theorem axialBivector_opNorm (r : ℝ) :
    ‖(axialBivectorMatrix r).map Complex.ofRealHom‖ = Real.exp |r| := by
  let Q := axialBivectorEigenbasis
  let U := Q.map Complex.ofRealHom
  let D := diagonal (fun i => (axialDiagonal r i : ℂ))
  let L := (axialBivectorMatrix r).map Complex.ofRealHom
  obtain ⟨hQ, hD⟩ := axialBivector_orthogonal_diagonalization r
  change Qᵀ * Q = 1 at hQ
  change axialBivectorMatrix r * Q = Q * diagonal (axialDiagonal r) at hD
  have hu : U ∈ Matrix.unitaryGroup (Fin 6) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have ht : star U = Qᵀ.map Complex.ofRealHom := by
      ext i j
      simp [U]
    rw [ht]
    change Qᵀ.map Complex.ofRealHom * Q.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, hQ]
    simp
  have hd : L * U = U * D := by
    simpa [L, U, D, Matrix.map_mul] using
      congrArg (fun A : Matrix (Fin 6) (Fin 6) ℝ => A.map Complex.ofRealHom) hD
  have he : ‖L‖ = ‖D‖ := calc
    _ = ‖L * U‖ := (CStarRing.norm_mul_coe_unitary L ⟨U, hu⟩).symm
    _ = ‖U * D‖ := congrArg norm hd
    _ = _ := CStarRing.norm_coe_unitary_mul ⟨U, hu⟩ D
  rw [he, Matrix.l2_opNorm_diagonal]
  exact axialDiagonal_norm r

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_sq {n : Type*} [Fintype n] (C : Matrix n n ℂ) :
    ‖C‖ ^ 2 = ∑ j, ∑ i, ‖C i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simpa only [Real.rpow_two] using (Finset.sum_comm (f := fun i j => ‖C i j‖ ^ (2 : ℝ)))
  · positivity

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_mul_le_l2 {n : Type*} [Fintype n] [DecidableEq n]
    (A C : Matrix n n ℂ) :
    ‖A * C‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n) A‖ * ‖C‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, frobenius_sq, frobenius_sq C, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hc := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := n) A).le_opNorm
    (WithLp.toLp 2 fun i => C i j)
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hc
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Matrix.ofLp_toEuclideanCLM] at hs
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hs

open scoped Matrix.Norms.Frobenius in
/-- Pullback by the bivector boost amplifies Euclidean curvature norm by at most e^{2|r|}. -/
private theorem axialBivector_frobenius_pullback (r : ℝ) (C : Matrix (Fin 6) (Fin 6) ℂ) :
    let L := (axialBivectorMatrix r).map Complex.ofRealHom
    ‖Lᵀ * C * L‖ ≤ Real.exp (2 * |r|) * ‖C‖ := by
  let L := (axialBivectorMatrix r).map Complex.ofRealHom
  change ‖Lᵀ * C * L‖ ≤ _
  have hL : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 6) L‖ = Real.exp |r| :=
    axialBivector_opNorm r
  have hLt : Lᵀ = L := by
    ext i j
    simp [L, axialBivectorMatrix_eq]
    fin_cases i <;> fin_cases j <;> rfl
  have hright : ‖C * L‖ ≤ Real.exp |r| * ‖C‖ := calc
    _ = ‖Lᵀ * Cᵀ‖ := by rw [← Matrix.transpose_mul, Matrix.frobenius_norm_transpose]
    _ ≤ _ := by
      rw [hLt, ← Matrix.frobenius_norm_transpose C, ← hL]
      exact frobenius_mul_le_l2 L Cᵀ
  calc
    _ = ‖L * (C * L)‖ := by rw [hLt, Matrix.mul_assoc]
    _ ≤ Real.exp |r| * ‖C * L‖ := by rw [← hL]; exact frobenius_mul_le_l2 L _
    _ ≤ Real.exp |r| * (Real.exp |r| * ‖C‖) :=
      mul_le_mul_of_nonneg_left hright (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, two_mul]

open scoped Matrix.Norms.Frobenius in
/-- In the oriented Weyl coordinates, the induced axial boost acts on wedges and
has an orthonormal eigenbasis with rates `e^r, e^r, 1, e^{-r}, e^{-r}, 1`.
Its operator norm is `e^|r|` and its complex curvature pullback has the corresponding
two-sided action bound. -/
theorem axialBivector_geometry (r : ℝ) :
    let L := axialBivectorMatrix r
    let c := Real.cosh r
    let s := Real.sinh r
    let Q := axialBivectorEigenbasis
    let B := lorentzOfSL2C (boostZ r)
    let Lc := L.map Complex.ofRealHom
    L = !![c, 0, 0, 0, s, 0;
           0, c, 0, -s, 0, 0;
           0, 0, 1, 0, 0, 0;
           0, -s, 0, c, 0, 0;
           s, 0, 0, 0, c, 0;
           0, 0, 0, 0, 0, 1] ∧
    Qᵀ * Q = 1 ∧
    L * Q = Q * diagonal ![Real.exp r, Real.exp r, 1, Real.exp (-r), Real.exp (-r), 1] ∧
    (∀ u v : Fin 4 → ℝ,
      L *ᵥ (WeylNullScreen.wedge u v ∘ pairOrder) =
        WeylNullScreen.wedge (B *ᵥ u) (B *ᵥ v) ∘ pairOrder) ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 6) Lc‖ = Real.exp |r| ∧
    ∀ C : Matrix (Fin 6) (Fin 6) ℂ, ‖Lcᵀ * C * Lc‖ ≤ Real.exp (2 * |r|) * ‖C‖ := by
  obtain ⟨horth, hdiag⟩ := axialBivector_orthogonal_diagonalization r
  refine ⟨axialBivectorMatrix_eq r, horth, hdiag, ?_, axialBivector_opNorm r,
    axialBivector_frobenius_pullback r⟩
  intro u v
  rw [axialBivectorMatrix, Matrix.submatrix_mulVec_equiv _ _ _ pairOrder]
  have h : (WeylNullScreen.wedge u v ∘ pairOrder) ∘ pairOrder.symm =
      WeylNullScreen.wedge u v := by
    funext i
    simp [Function.comp_def]
  rw [h, exteriorSquare_mulVec_wedge]

end D5.S3.Geometry.Lorentz.BivectorBoost
