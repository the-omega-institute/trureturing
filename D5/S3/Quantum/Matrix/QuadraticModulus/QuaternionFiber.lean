/- GID: D5/S3/Quantum/Matrix/QuadraticModulus/QuaternionFiber
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/QuadraticModulus/QuaternionFiber
   mirror-E: none(waiver:no-numerical-evidence)
   anchors: []
   utility: none
   digest: Complex covariance fibers retain their phase and quaternion cancellation. -/

import D5.S3.Quantum.Matrix.QuadraticModulus.CompatibleFiber
import D5.S3.Quantum.Algebra.GramUnitaryExtension
import D5.S3.Geometry.Orthogonality.SpinCovers.SU2xSU2SO4Cover
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Complex phase and quaternion coordinates of the compatible fiber

Equal covariance uses the equal-Gram unitary extension on adjoints. The
public spin-cover action supplies quaternion coordinates for the resulting
determinant-one unitary. The global complex phase is retained separately.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace D5.S3.Quantum.Matrix.QuadraticModulus

local notation "QMat" => OmegaMath.SU2xSU2SO4Cover.quaternionMatrix

/-- Quaternion coordinates in the order used by the two-column fiber. -/
def fiberSpinor (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QMat ![q 0, q 3, q 2, q 1]

private theorem swapped_spinor_norm (p : Fin 4 → ℝ) (hp : ∑ i, p i ^ 2 = 1) :
    ∑ i : Fin 4, (![p 0, p 3, p 2, p 1] i) ^ 2 = 1 := by
  simp [Fin.sum_univ_succ] at hp ⊢
  linarith

private theorem swapped_spinor_matrix (p : Fin 4 → ℝ) :
    fiberSpinor ![p 0, p 3, p 2, p 1] = QMat p := by
  unfold fiberSpinor
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem fiberSpinor_unitary (q : Fin 4 → ℝ) (hq : ∑ i, q i ^ 2 = 1) :
    fiberSpinor q ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.2
  have hq' : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 = 1 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hq
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [fiberSpinor, OmegaMath.SU2xSU2SO4Cover.quaternionMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [hq']

private theorem phase_star_mul {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  simpa [hz] using RCLike.conj_mul z

private theorem phase_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm]
  exact phase_star_mul hz

private theorem unitary_phase_spinor (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ z : ℂ, ∃ q : Fin 4 → ℝ, ‖z‖ = 1 ∧ (∑ i, q i ^ 2) = 1 ∧
      (U : Matrix (Fin 2) (Fin 2) ℂ) = z • fiberSpinor q := by
  let d := (U : Matrix (Fin 2) (Fin 2) ℂ).det
  have hdu : d ∈ unitary ℂ := Matrix.det_of_mem_unitary U.property
  have hd2 : ‖d‖ ^ 2 = 1 := by
    have h : (‖d‖ : ℂ) ^ 2 = 1 := (RCLike.conj_mul d).symm.trans hdu.1
    exact_mod_cast h
  have hdn : ‖d‖ = 1 := by nlinarith [norm_nonneg d]
  obtain ⟨z, hz2⟩ := IsAlgClosed.exists_pow_nat_eq d (by decide : 0 < 2)
  have hzn : ‖z‖ = 1 := by
    have h : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz2, hdn]
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := by intro h; simpa [h] using hzn
  let S : Matrix (Fin 2) (Fin 2) ℂ := z⁻¹ • (U : Matrix (Fin 2) (Fin 2) ℂ)
  have hSn : S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.2
    simp only [Matrix.star_eq_conjTranspose]
    dsimp [S]
    have hUU : (U : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hUU]
    have hzi : ‖z⁻¹‖ = 1 := by simp [hzn]
    rw [phase_star_mul hzi, one_smul]
  have hSd : S.det = 1 := by
    dsimp [S]
    rw [Matrix.det_smul]
    simp only [Fintype.card_fin]
    change z⁻¹ ^ 2 * d = 1
    rw [← hz2]
    field_simp
  let S' : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨S, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hSn, hSd⟩⟩
  let e : Fin 4 → ℝ := ![1, 0, 0, 0]
  let p := OmegaMath.SU2xSU2SO4Cover.so4OfSU2xSU2 S' 1 *ᵥ e
  have hp : QMat p = S := by
    have he : QMat e = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [e, OmegaMath.SU2xSU2SO4Cover.quaternionMatrix, Matrix.one_apply]
    have heq := OmegaMath.SU2xSU2SO4Cover.so4OfSU2xSU2_action S' 1 e
    change QMat p = S * QMat e * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ at heq
    simpa only [he, Matrix.conjTranspose_one, Matrix.mul_one] using heq
  have hpn : ∑ i : Fin 4, p i ^ 2 = 1 := by
    have hdet := OmegaMath.SU2xSU2SO4Cover.quaternionMatrix_det p
    rw [hp, hSd] at hdet
    exact_mod_cast hdet.symm
  let q : Fin 4 → ℝ := ![p 0, p 3, p 2, p 1]
  have hq : ∑ i : Fin 4, q i ^ 2 = 1 := by
    exact swapped_spinor_norm p hpn
  have hqmat : fiberSpinor q = S := by
    exact (swapped_spinor_matrix p).trans hp
  refine ⟨z, q, hzn, hq, ?_⟩
  rw [hqmat]
  dsimp [S]
  rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem right_unitary_factor (W F : Matrix ι (Fin 2) ℂ)
    (h : columnCovariance W = columnCovariance F) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, W = F * (U : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨U, hU⟩ :=
    D5.S3.Quantum.Algebra.GramUnitaryExtension.exists_unitary_mul_eq_of_conjTranspose_mul_eq
      Wᴴ Fᴴ (by simpa [columnCovariance] using h)
  refine ⟨U⁻¹, ?_⟩
  have hadj := congrArg Matrix.conjTranspose hU
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose] using hadj

private theorem blockCancellation_smul (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (W : Matrix ι (Fin 2) ℂ) (z : ℂ) :
    blockCancellation h B (z • W) = z • blockCancellation h B W := by
  unfold blockCancellation
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (B a) *ᵥ (z • fun i => W i a) + (h a : ℂ) • (z • fun i => W i a) =
    z • ((B a) *ᵥ (fun i => W i a) + (h a : ℂ) • (fun i => W i a))
  rw [Matrix.mulVec_smul, smul_add, smul_comm (h a : ℂ) z]

private theorem covariance_phase_unitary (F : Matrix ι (Fin 2) ℂ)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    columnCovariance (z • (F * U)) = columnCovariance F := by
  unfold columnCovariance
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, phase_mul_star hz, one_smul]
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [Matrix.mul_assoc F U (Uᴴ * Fᴴ), ← Matrix.mul_assoc U Uᴴ Fᴴ, hUU,
    Matrix.one_mul]

/-- Full covariance and full complex cancellation are equivalent to the
phase-quaternion kernel parametrization, at every covariance rank. -/
theorem compatibleFiber_iff_phase_quaternion (h : Fin 2 → ℝ)
    (B : Fin 2 → Matrix ι ι ℂ) (F W : Matrix ι (Fin 2) ℂ) :
    W ∈ compatibleFiber h B (columnCovariance F) ↔
      ∃ z : ℂ, ∃ q : Fin 4 → ℝ, ‖z‖ = 1 ∧ (∑ i, q i ^ 2) = 1 ∧
        blockCancellation h B (F * fiberSpinor q) = 0 ∧
        W = z • (F * fiberSpinor q) := by
  constructor
  · intro hW
    obtain ⟨U, hU⟩ := right_unitary_factor W F hW.1
    obtain ⟨z, q, hz, hq, hUq⟩ := unitary_phase_spinor U
    have hWq : W = z • (F * fiberSpinor q) := by
      rw [hU, hUq, Matrix.mul_smul]
    have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
    have hc := hW.2
    rw [hWq, blockCancellation_smul] at hc
    exact ⟨z, q, hz, hq, (smul_eq_zero.mp hc).resolve_left hz0, hWq⟩
  · rintro ⟨z, q, hz, hq, hc, rfl⟩
    exact ⟨covariance_phase_unitary F (fiberSpinor_unitary q hq) hz,
      by rw [blockCancellation_smul, hc, smul_zero]⟩

end D5.S3.Quantum.Matrix.QuadraticModulus
