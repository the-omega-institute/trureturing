/- GID: D5/S3/Quantum/Matrix/Schur/PortSpanRankObstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Schur/PortSpanRankObstruction
   mirror-E: none(waiver:algebraically-proved)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.PosDef]
   utility: none
   digest: A Hermitian kernel direction yields a singular positive semidefinite residue with the observations of the identity. -/

import OmegaBuild.Commands
import Mathlib.Analysis.Matrix.PosDef

compile_only_with_mathlib


/-!
# A Hermitian kernel direction hides residue rank

A scalar linear observation with a nonzero Hermitian kernel direction identifies
the identity and a singular positive semidefinite residue.
-/
open Matrix
open scoped ComplexOrder

namespace D5.S3.Quantum.Matrix.Schur.PortSpanRankObstruction

/-- Moving from the identity along an invisible Hermitian direction reaches a
singular positive semidefinite matrix with the same observations. -/
theorem exists_singular_residue_of_hermitian_kernel {n W : Type*}
    [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℝ W]
    (observe : Matrix n n ℂ →ₗ[ℝ] W) {D : Matrix n n ℂ}
    (hD : D.IsHermitian) (hD₀ : D ≠ 0) (hobs : observe D = 0) :
    ∃ R : Matrix n n ℂ, R.PosSemidef ∧ R.det = 0 ∧ observe R = observe 1 := by
  have hλ : ∃ i, hD.eigenvalues i ≠ 0 := by
    by_contra h
    apply hD₀
    apply hD.eigenvalues_eq_zero_iff.mp
    funext i
    exact not_ne_iff.mp (fun hi => h ⟨i, hi⟩)
  obtain ⟨i, hi⟩ := hλ
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image Finset.univ (fun j => |hD.eigenvalues j|)
      ⟨i, Finset.mem_univ i⟩
  have hmax (j : n) : |hD.eigenvalues j| ≤ |hD.eigenvalues k| :=
    hk j (Finset.mem_univ j)
  have hkpos : 0 < |hD.eigenvalues k| := (abs_pos.mpr hi).trans_le (hmax i)
  have hk₀ : hD.eigenvalues k ≠ 0 := abs_pos.mp hkpos
  let q : n → ℝ := fun j => 1 - hD.eigenvalues j / hD.eigenvalues k
  have hq (j : n) : 0 ≤ q j := by
    have habs : |hD.eigenvalues j / hD.eigenvalues k| ≤ 1 := by
      rw [abs_div]
      exact (div_le_one₀ hkpos).mpr (hmax j)
    exact sub_nonneg.mpr ((le_abs_self _).trans habs)
  have hqk : q k = 0 := by
    simp [q, hk₀]
  let U := hD.eigenvectorUnitary
  let conjugate := Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
  let Q : Matrix n n ℂ := diagonal (fun j => (q j : ℂ))
  have hQ : Q.PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun j => Complex.ofReal_nonneg (hq j))
  have hdet : Q.det = 0 := by
    rw [show Q = diagonal (fun j => (q j : ℂ)) from rfl, det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hqk])
  have hshift : conjugate Q = 1 - (hD.eigenvalues k)⁻¹ • D := by
    have hdiag : Q = 1 - (hD.eigenvalues k)⁻¹ •
        diagonal (RCLike.ofReal ∘ hD.eigenvalues) := by
      rw [← diagonal_smul, ← diagonal_one, ← diagonal_sub]
      congr 1
      funext j
      simp [q, div_eq_mul_inv, RCLike.real_smul_eq_coe_smul (K := ℂ), mul_comm]
    have hs (M : Matrix n n ℂ) :
        conjugate ((hD.eigenvalues k)⁻¹ • M) =
          (hD.eigenvalues k)⁻¹ • conjugate M :=
      conjugate.toAlgEquiv.toLinearMap.map_smul_of_tower _ _
    rw [hdiag, map_sub, map_one, hs, ← hD.spectral_theorem]
  refine ⟨conjugate Q, ?_, ?_, ?_⟩
  · simpa only [conjugate, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, mul_assoc]
      using hQ.mul_mul_conjTranspose_same (U : Matrix n n ℂ)
  · simp [conjugate, Unitary.conjStarAlgAut_apply, det_mul, hdet]
  · simp [hshift, map_sub, map_smul, hobs]

end D5.S3.Quantum.Matrix.Schur.PortSpanRankObstruction
