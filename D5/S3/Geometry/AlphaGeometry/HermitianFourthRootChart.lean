/- GID: D5/S3/Geometry/AlphaGeometry/HermitianFourthRootChart
   generality: G
   mirror-B: D5/B/S3/Geometry/AlphaGeometry/HermitianFourthRootChart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Smooth positive Hermitian fourth roots and the regular trace-one quartic immersion. -/

import D5.S3.Geometry.AlphaGeometry.HermitianCubeDerivative

/-! The positive Hermitian fourth root and its scaled trace-one coordinate immersion. -/

set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators MatrixOrder ComplexOrder Matrix Topology Matrix.Norms.Elementwise
open Filter

namespace D5.S3.Geometry.AlphaGeometry.HermitianFourthRootChart

open HermitianCubeDerivative HermitianCubeDerivative.Traces HermitianDensityCoordinates

abbrev Herm (n : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℂ)
abbrev Coordinates (n : ℕ) := Fin (n ^ 2 - 1) → ℝ

private def pow4 {n : ℕ} (Y : Herm n) : Herm n := square (square Y)

private lemma pow4_val {n : ℕ} (Y : Herm n) : (pow4 Y).val = Y.val ^ 4 := by
  change (Y.val ^ 2) ^ 2 = Y.val ^ 4
  rw [← pow_mul]

private def pow4Deriv {n : ℕ} (Y : Herm n) : Herm n →L[ℝ] Herm n :=
  (jordan (square Y)).comp (jordan Y)

private lemma pow4_hasFDerivAt {n : ℕ} (Y : Herm n) :
    HasFDerivAt pow4 (pow4Deriv Y) Y :=
  (square_hasFDerivAt (square Y)).comp Y (square_hasFDerivAt Y)

private lemma jordan_diagonal_injective {n : ℕ} (y : Fin n → ℝ)
    (hy : ∀ i, 0 < y i) : Function.Injective (jordan (diagonalH y)) := by
  intro V W hVW
  apply (readoutEquiv n).injective
  funext p
  have hcoord (H : Herm n) :
      readoutEquiv n (jordan (diagonalH y) H) p =
        (y p.1 + y p.2) * readoutEquiv n H p := by
    have h := congrArg
      (fun L : Module.End ℝ (Fin n × Fin n → ℝ) => L (readoutEquiv n H) p)
      (diagonal_conjugated_jordan y)
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_coe,
      Matrix.toLin'_apply, Matrix.mulVec_diagonal] using h
  have h := congrArg (fun H : Herm n => readoutEquiv n H p) hVW
  rw [hcoord V, hcoord W] at h
  exact mul_left_cancel₀ (ne_of_gt (add_pos (hy p.1) (hy p.2))) h

private lemma jordan_injective {n : ℕ} (Y : Herm n) (hY : Y.val.PosDef) :
    Function.Injective (jordan Y) := by
  let hH : Y.val.IsHermitian := Y.property.isHermitian
  let e := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) hH.eigenvectorUnitary
  let E := hermitianConj e
  have hYeq : E (diagonalH hH.eigenvalues) = Y :=
    Subtype.ext hH.spectral_theorem.symm
  have hconj := jordan_conjugation e (diagonalH hH.eigenvalues)
  change E.conj (jordan (diagonalH hH.eigenvalues)).toLinearMap =
    (jordan (E (diagonalH hH.eigenvalues))).toLinearMap at hconj
  rw [hYeq] at hconj
  intro V W hVW
  have h : E (jordan (diagonalH hH.eigenvalues) (E.symm V)) =
      E (jordan (diagonalH hH.eigenvalues) (E.symm W)) := by
    change (E.conj (jordan (diagonalH hH.eigenvalues)).toLinearMap) V =
      (E.conj (jordan (diagonalH hH.eigenvalues)).toLinearMap) W
    rw [hconj]
    exact hVW
  exact E.symm.injective
    (jordan_diagonal_injective _ hY.eigenvalues_pos (E.injective h))

private lemma square_posdef {n : ℕ} (Y : Herm n) (hY : Y.val.PosDef) :
    (square Y).val.PosDef := by
  change (Y.val ^ 2).PosDef
  simpa only [hY.isHermitian.eq, ← pow_two] using
    (Matrix.PosDef.conjTranspose_mul_self Y.val hY.mulVec_injective)

private def pow4Equiv {n : ℕ} (Y : Herm n) (hY : Y.val.PosDef) :
    Herm n ≃L[ℝ] Herm n :=
  (LinearEquiv.ofInjectiveEndo (pow4Deriv Y).toLinearMap
    ((jordan_injective (square Y) (square_posdef Y hY)).comp
      (jordan_injective Y hY))).toContinuousLinearEquiv

private lemma pow4_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (@pow4 n) :=
  (square_contDiff n).comp (square_contDiff n)

def root4 {n : ℕ} (A : Herm n) : Herm n :=
  ⟨CFC.rpow A.val (1 / 4 : ℝ),
    (Matrix.LE.le.posSemidef (CFC.rpow_nonneg (a := A.val) (y := (1 / 4 : ℝ)))).isHermitian⟩

lemma root4_posdef {n : ℕ} (A : Herm n) (hA : A.val.PosDef) :
    (root4 A).val.PosDef :=
  Matrix.IsStrictlyPositive.posDef (IsStrictlyPositive.rpow A.val (1 / 4 : ℝ) hA.isStrictlyPositive)

private lemma root4_pow4 {n : ℕ} (Y : Herm n) (hY : Y.val.PosDef) :
    root4 (pow4 Y) = Y := by
  apply Subtype.ext
  change CFC.rpow (pow4 Y).val (1 / 4 : ℝ) = Y.val
  rw [pow4_val, ← CFC.rpow_natCast Y.val 4 hY.posSemidef.nonneg]
  change CFC.rpow (CFC.rpow Y.val (4 : ℝ)) (1 / 4 : ℝ) = Y.val
  calc
    _ = CFC.rpow Y.val ((4 : ℝ) * (1 / 4 : ℝ)) :=
      CFC.rpow_rpow Y.val 4 (1 / 4) (by norm_num) hY.isStrictlyPositive
    _ = Y.val := by norm_num; exact CFC.rpow_one Y.val hY.posSemidef.nonneg

private lemma pow4_root4 {n : ℕ} (A : Herm n) (hA : A.val.PosDef) :
    pow4 (root4 A) = A := by
  apply Subtype.ext
  rw [pow4_val]
  change (CFC.rpow A.val (1 / 4 : ℝ)) ^ 4 = A.val
  rw [← CFC.rpow_natCast (CFC.rpow A.val (1 / 4 : ℝ)) 4 CFC.rpow_nonneg]
  change CFC.rpow (CFC.rpow A.val (1 / 4 : ℝ)) (4 : ℝ) = A.val
  calc
    _ = CFC.rpow A.val ((1 / 4 : ℝ) * (4 : ℝ)) :=
      CFC.rpow_rpow A.val (1 / 4) 4 (by norm_num) hA.isStrictlyPositive
    _ = A.val := by norm_num; exact CFC.rpow_one A.val hA.posSemidef.nonneg

private lemma pow4_hasFDerivAt_equiv {n : ℕ} (Y : Herm n) (hY : Y.val.PosDef) :
    HasFDerivAt pow4 (pow4Equiv Y hY : Herm n →L[ℝ] Herm n) Y := by
  change HasFDerivAt pow4 (pow4Deriv Y) Y
  exact pow4_hasFDerivAt Y

private lemma root4_left_inverse_nhds {n : ℕ} (Y : Herm n) (hY : Y.val.PosDef) :
    ∀ᶠ Z in 𝓝 Y, root4 (pow4 Z) = Z := by
  filter_upwards [(positive_open n).mem_nhds hY] with Z hZ
  exact root4_pow4 Z hZ

private lemma root4_hasFDerivAt_image {n : ℕ} (Y : Herm n) (hY : Y.val.PosDef) :
    HasFDerivAt root4 ((pow4Equiv Y hY).symm : Herm n →L[ℝ] Herm n) (pow4 Y) := by
  have hs := (pow4_contDiff n).contDiffAt.hasStrictFDerivAt'
    (pow4_hasFDerivAt_equiv Y hY) (by simp)
  exact (hs.to_local_left_inverse (root4_left_inverse_nhds Y hY)).hasFDerivAt

lemma root4_contDiffAt {n : ℕ} (A : Herm n) (hA : A.val.PosDef) :
    ContDiffAt ℝ (⊤ : ℕ∞) root4 A := by
  let Y := root4 A
  have hY : Y.val.PosDef := root4_posdef A hA
  have hf := pow4_hasFDerivAt_equiv Y hY
  have hc := (pow4_contDiff n).contDiffAt (x := Y)
  have htop : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have he := (hc.hasStrictFDerivAt' hf htop).localInverse_unique
    (root4_left_inverse_nhds Y hY)
  have hroot : ContDiffAt ℝ (⊤ : ℕ∞) root4 (pow4 Y) :=
    (hc.to_localInverse hf htop).congr_of_eventuallyEq he
  simpa only [Y, pow4_root4 A hA] using hroot

lemma root4_derivative_injective {n : ℕ} (A : Herm n) (hA : A.val.PosDef) :
    Function.Injective (fderiv ℝ root4 A) := by
  let Y := root4 A
  have hp : pow4 Y = A := pow4_root4 A hA
  rw [← hp, (root4_hasFDerivAt_image Y (root4_posdef A hA)).fderiv]
  exact (pow4Equiv Y (root4_posdef A hA)).symm.injective

def alphaEmbed4 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (4 : ℝ) • CFC.rpow A (1 / 4 : ℝ)

def immersion4 {n : ℕ} (x : Coordinates n) : Herm n := (4 : ℝ) • root4 (rhoH x)

lemma immersion4_val {n : ℕ} (x : Coordinates n) :
    (immersion4 x).val = alphaEmbed4 (rho x) := by
  change (4 : ℝ) • CFC.rpow (rhoH x).val (1 / 4 : ℝ) = alphaEmbed4 (rho x)
  rw [rhoH_val]
  rfl

lemma chart_level_one {n : ℕ} (hn : 0 < n) (x : Coordinates n)
    (hx : (rho x).PosDef) : S4 (root4 (rhoH x)) = 1 := by
  have hρ : (rhoH x).val.PosDef := by rwa [rhoH_val]
  have he := congrArg (fun A : Herm n => A.val.trace.re) (pow4_root4 (rhoH x) hρ)
  change (pow4 (root4 (rhoH x))).val.trace.re = (rhoH x).val.trace.re at he
  rw [pow4_val, rhoH_val, rho_trace hn] at he
  simpa only [S4, Complex.one_re] using he

lemma immersion4_contDiffAt {n : ℕ} (x : Coordinates n) (hx : (rho x).PosDef) :
    ContDiffAt ℝ (⊤ : ℕ∞) immersion4 x := by
  have hp : (rhoH x).val.PosDef := by rwa [rhoH_val]
  change ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Coordinates n => (4 : ℝ) • root4 (rhoH y)) x
  exact ((root4_contDiffAt (rhoH x) hp).comp x (rhoH_contDiff n).contDiffAt).const_smul (4 : ℝ)

lemma immersion4_derivative_injective {n : ℕ} (hn : 0 < n) (x : Coordinates n)
    (hx : (rho x).PosDef) : Function.Injective (fderiv ℝ immersion4 x) := by
  have hp : (rhoH x).val.PosDef := by rwa [rhoH_val]
  have hroot := (root4_contDiffAt (rhoH x) hp).differentiableAt (by simp)
  have h := hroot.hasFDerivAt.comp x (rhoH_hasFDerivAt x)
  have hi : HasFDerivAt immersion4
      ((4 : ℝ) • (fderiv ℝ root4 (rhoH x)).comp (rhoLinear n)) x := by
    change HasFDerivAt (fun y : Coordinates n => (4 : ℝ) • root4 (rhoH y)) _ x
    exact h.const_smul (4 : ℝ)
  rw [hi.fderiv]
  intro v w hvw
  apply rhoLinear_injective hn
  apply root4_derivative_injective (rhoH x) hp
  exact smul_right_injective (Herm n) (by norm_num : (4 : ℝ) ≠ 0) hvw

end D5.S3.Geometry.AlphaGeometry.HermitianFourthRootChart
