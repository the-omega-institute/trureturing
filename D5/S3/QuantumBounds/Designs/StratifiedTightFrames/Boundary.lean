/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Boundary
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/Boundary
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive layer counts for orthonormal bases and regular simplices. -/

import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames

variable {𝕜 : Type*} [RCLike 𝕜]
variable {D N : ℕ}

private theorem repeat_frame (A : Frames 𝕜 D N) (hA : IsUNTF A)
    (hgram : ∀ i j, i ≠ j → sqGram A i j = target D N) {R : ℕ} (hR : 0 < R) :
    IsSUNTF (fun _ : Fin R => A) := by
  refine ⟨hR, fun _ => hA, fun i j hij => ?_⟩
  simp only [hgram i j hij, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast hR.ne')

theorem exists_suntf_square {R : ℕ} (hD : 0 < D) (hR : 0 < R) :
    ∃ A : Fin R → Frames 𝕜 D D, IsSUNTF A := by
  refine ⟨fun _ => 1, repeat_frame 1 ⟨?_, ?_⟩ ?_ hR⟩
  · simp
  · simp [show (D : 𝕜) ≠ 0 by exact_mod_cast hD.ne']
  · intro i j hij
    simp [sqGram, target, hij]

/-- Remove the constant unit direction from an orthogonal matrix and normalize the columns. -/
theorem exists_suntf_real_simplex {R : ℕ} (hD : 0 < D) (hR : 0 < R) :
    ∃ A : Fin R → Frames ℝ D (D + 1), IsSUNTF A := by
  let b := EuclideanSpace.basisFun (Fin (D + 1)) ℝ
  let a : ℝ := (Real.sqrt (D + 1 : ℝ))⁻¹
  let v : EuclideanSpace ℝ (Fin (D + 1)) := WithLp.toLp 2 (fun _ => a)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have ha : a ^ 2 = (D + 1 : ℝ)⁻¹ := by
    rw [show a = (Real.sqrt (D + 1 : ℝ))⁻¹ from rfl, inv_pow, Real.sq_sqrt (by positivity)]
  have hv : ‖v‖ = ‖b (Fin.last D)‖ := by
    rw [b.orthonormal.norm_eq_one]
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ _ : Fin (D + 1), a ^ 2) = 1 ^ 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
      Nat.cast_one, nsmul_eq_mul, ha, one_pow]
    exact mul_inv_cancel₀ (by positivity)
  let ρ := (ℝ ∙ (b (Fin.last D) - v))ᗮ.reflection
  let U : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ := b.toBasis.toMatrix (b.map ρ)
  have hU : U ∈ Matrix.unitaryGroup (Fin (D + 1)) ℝ :=
    b.toMatrix_orthonormalBasis_mem_unitary (b.map ρ)
  have hU₁ : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU₂ : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hlast (i : Fin (D + 1)) : U i (Fin.last D) = a := by
    change b.toBasis.toMatrix (b.map ρ) i (Fin.last D) = a
    rw [Module.Basis.toMatrix_apply, OrthonormalBasis.map_apply, show ρ (b (Fin.last D)) = v from Submodule.reflection_sub hv.symm]
    rfl
  let Q : Frames ℝ D (D + 1) := Uᴴ.submatrix Fin.castSucc id
  have hQQ : Q * Qᴴ = 1 := by
    change Uᴴ.submatrix Fin.castSucc id * (Uᴴ.submatrix Fin.castSucc id)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hU₁]
    ext i j
    simp [Matrix.submatrix_apply, Matrix.one_apply, Fin.castSucc_inj]
  have hGram (i j : Fin (D + 1)) : (Qᴴ * Q) i j =
      (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) i j - a ^ 2 := by
    have h := congrFun (congrFun hU₂ i) j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h
    simp only [Matrix.conjTranspose_apply, star_trivial, hlast] at h
    change ((Uᴴ.submatrix Fin.castSucc id)ᴴ * Uᴴ.submatrix Fin.castSucc id) i j = _
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose, Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply, star_trivial]
    linarith
  let s : ℝ := Real.sqrt ((D + 1 : ℝ) / D)
  let A : Frames ℝ D (D + 1) := s • Q
  have hs : s * s = (D + 1 : ℝ) / D := Real.mul_self_sqrt (by positivity)
  have hAgram (i j : Fin (D + 1)) : (Aᴴ * A) i j = ((D + 1 : ℝ) / D) *
      ((1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ) i j - a ^ 2) := by
    change ((s • Q)ᴴ * (s • Q)) i j = _
    rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hs, Matrix.smul_apply, smul_eq_mul, hGram]
  have hA : IsUNTF A := by
    constructor
    · intro i
      rw [hAgram, Matrix.one_apply_eq, ha]
      field_simp
      ring
    · change (s • Q) * (s • Q)ᴴ = _
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hs, hQQ, Nat.cast_add, Nat.cast_one]
  refine ⟨fun _ => A, repeat_frame A hA ?_ hR⟩
  intro i j hij
  have hentry : (Aᴴ * A) i j = -(D : ℝ)⁻¹ := by
    rw [hAgram, Matrix.one_apply_ne hij, ha]
    field_simp
    ring
  rw [sqGram, hentry, norm_neg, Real.norm_eq_abs, sq_abs, target, Nat.cast_add, Nat.cast_one]
  rw [show (D : ℝ) + 1 - D = 1 by ring, show (D : ℝ) + 1 - 1 = D by ring]
  field_simp

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames
