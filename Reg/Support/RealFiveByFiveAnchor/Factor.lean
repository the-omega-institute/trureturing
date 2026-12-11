import D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace Reg.Support.RealFiveByFiveAnchor

open _root_.D5.S3.Quantum.Foundation.FlatRealCompositionGram
  (productVector exists_rank_gram_of_flat)
open _root_.D5.S3.Quantum.Information.GramGeometry.FiveByFiveFlatProductPurity
  (sharp_normalized_flat_five_by_five_purity raw_spectrum_of_maximal_flat_purity)

universe u

abbrev Input := Fin 5
abbrev Joint := Input × Input
abbrev Gram := Matrix Joint Joint ℝ
abbrev Factor (ρ : Type u) := Matrix ρ Joint ℝ

/-- A sharp normalized maximizer gives an admissible raw Gram at every row universe. -/
theorem exists_maximal_factor :
    ∃ (B : Gram) (ρ : Type u) (ft : Fintype ρ) (G : Factor ρ) (v : Joint → ℝ),
      letI := ft
      B.PosSemidef ∧ B.trace = 1 ∧
      (∀ x y : Input → ℝ, productVector x y ⬝ᵥ (B *ᵥ productVector x y) =
        (25 : ℝ)⁻¹ * ((x ⬝ᵥ x) * (y ⬝ᵥ y))) ∧
      (B ^ 2).trace = (89 : ℝ) / 625 ∧ Gᵀ * G = (25 : ℝ) • B ∧
      v ⬝ᵥ v = 1 ∧ (Gᵀ * G) *ᵥ v = (5 : ℝ) • v ∧
      (∀ x y : Input → ℝ, let z := G *ᵥ productVector x y
        z ⬝ᵥ z = (x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  obtain ⟨B, hB, htrace, hflat, hp⟩ := sharp_normalized_flat_five_by_five_purity.1
  obtain ⟨H, hH, _, hn⟩ := exists_rank_gram_of_flat B hB (by simpa using hflat)
  let e : ULift.{u} (Fin B.rank) ≃ Fin B.rank := Equiv.ulift
  let G := H.submatrix e id
  have hG : Gᵀ * G = (25 : ℝ) • B := by
    change Hᵀ.submatrix id e * H.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    simpa using hH.symm
  let hR : ((25 : ℝ) • B).IsHermitian := (hB.smul (by norm_num)).isHermitian
  let k : Fin (Fintype.card Joint) := Fin.cast (by decide : 25 = Fintype.card Joint) 0
  let i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Joint)) k
  have hi : hR.eigenvalues i = 5 := by
    rw [show hR.eigenvalues i = hR.eigenvalues₀ k by
      simp only [i, Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]]
    exact raw_spectrum_of_maximal_flat_purity B hB hflat hp 0
  let v := hR.eigenvectorBasis i
  have hv : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (hR.eigenvectorBasis.orthonormal.1 i)
    rw [EuclideanSpace.real_norm_sq_eq, one_pow] at h
    simpa only [v, dotProduct, pow_two] using h
  refine ⟨B, ULift.{u} (Fin B.rank), inferInstance, G, v.ofLp, hB, htrace, hflat, hp, hG,
    hv, ?_, ?_⟩
  · simpa only [hG, ← hi] using hR.mulVec_eigenvectorBasis i
  · intro x y
    dsimp only
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hG,
      (show (25 : ℝ) • B = Hᵀ * H by simpa using hH),
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
    exact hn x y

end Reg.Support.RealFiveByFiveAnchor
