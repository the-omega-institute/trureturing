/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteSections/FourierCoordinates
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unitary finite Fourier coordinates diagonalize translated operator families. -/

import D5.S3.Fourier.FullBispectrumStability
import D5.S3.Quantum.Analysis.TraceClass.FiniteBlocks

/-! Unitary finite Fourier coordinates diagonalize translated operator families. -/

section

open Real TraceClassFiniteBlocks
open scoped BigOperators

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (N : ℕ) [NeZero N]

private def fourierNormalization : ℂ := ((√(N : ℝ))⁻¹ : ℝ)

private theorem fourierNormalization_ne_zero : fourierNormalization N ≠ 0 := by
  have h : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold fourierNormalization
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (sqrt_pos.mpr h).ne')

private def scaledDFTLinear : EuclideanSpace ℂ (ZMod N) ≃ₗ[ℂ]
    EuclideanSpace ℂ (ZMod N) :=
  (WithLp.linearEquiv 2 ℂ (ZMod N → ℂ)).trans
    (ZMod.dft.trans
      ((LinearEquiv.smulOfUnit (Units.mk0 _ (fourierNormalization_ne_zero N))).trans
        (WithLp.linearEquiv 2 ℂ (ZMod N → ℂ)).symm))

private theorem scaledDFTLinear_apply (x : EuclideanSpace ℂ (ZMod N)) (k : ZMod N) :
    scaledDFTLinear N x k = fourierNormalization N * ZMod.dft (fun j => x j) k := rfl

/-- The usual unitary discrete Fourier transform with counting-measure Hilbert norm. -/
def finiteFourierScalar : EuclideanSpace ℂ (ZMod N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod N) where
  toLinearEquiv := scaledDFTLinear N
  norm_map' x := by
    have h : ‖scaledDFTLinear N x‖^2 = ‖x‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [scaledDFTLinear_apply, norm_mul, mul_pow, ← Finset.mul_sum]
      have hp := D5.S3.Fourier.FullBispectrumStability.cyclic_parseval (fun j => x j)
      rw [Fintype.expect_eq_sum_div_card, ZMod.card] at hp
      rw [hp]
      have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
      have hscale : ‖fourierNormalization N‖^2 = (N : ℝ)⁻¹ := by
        rw [fourierNormalization, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          inv_pow, sq_sqrt hN.le]
      rw [hscale, div_eq_mul_inv, mul_comm]
    nlinarith [norm_nonneg (scaledDFTLinear N x), norm_nonneg x]

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The cell-index Fourier transform acts on every vector of the full Hilbert fiber. -/
def finiteFourier : Blocks (ZMod N) E ≃ₗᵢ[ℂ] Blocks (ZMod N) E :=
  (tensorCoordinates (H := E) (ι := ZMod N)).symm.trans
    (((finiteFourierScalar N).rTensor E).trans (tensorCoordinates (H := E) (ι := ZMod N)))

theorem finiteFourier_apply (x : Blocks (ZMod N) E) (k : ZMod N) :
    finiteFourier N E x k =
      fourierNormalization N • ZMod.dft (fun j => x j) k := by
  let T := tensorCoordinates (H := E) (ι := ZMod N)
  obtain ⟨u, rfl⟩ := T.surjective x
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
      have hleft : finiteFourier N E (T (a ⊗ₜ[ℂ] b)) k =
          (finiteFourierScalar N a k) • b := by
        simp [finiteFourier, T, LinearIsometryEquiv.rTensor_def]
      rw [hleft]
      simp only [T, tensorCoordinates_tmul, ZMod.dft_smul_const, ← mul_smul]
      congr 1
  | add u v hu hv =>
      simp only [map_add, PiLp.add_apply] at hu hv ⊢
      rw [hu, hv]
      change fourierNormalization N • ZMod.dft (fun j => T u j) k +
        fourierNormalization N • ZMod.dft (fun j => T v j) k =
        fourierNormalization N • (ZMod.dft (fun j => T u j + T v j) k)
      rw [show (fun j => T u j + T v j) = (fun j => T u j) + (fun j => T v j) by rfl,
        map_add, Pi.add_apply, smul_add]


private theorem vectorDFT_translation (f : ZMod N → E) (t k : ZMod N) :
    ZMod.dft (fun j => f (j+t)) k =
      ZMod.stdAddChar (k*t) • ZMod.dft f k := by
  classical
  rw [ZMod.dft_apply, ZMod.dft_apply, Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro x
  simp only [smul_smul]
  rw [← AddChar.map_add_eq_mul]
  congr 2
  change -(x*k) = k*t + -((x+t)*k)
  ring

omit [CompleteSpace E] in
private theorem vectorDFT_apply_operator (A : E →L[ℂ] E) (f : ZMod N → E) (k : ZMod N) :
    ZMod.dft (fun j => A (f j)) k = A (ZMod.dft f k) := by
  rw [ZMod.dft_apply, ZMod.dft_apply, map_sum]
  simp only [map_smul]

theorem finiteFourier_shifted_operator (A : E →L[ℂ] E) (x : Blocks (ZMod N) E)
    (t k : ZMod N) :
    finiteFourier N E (WithLp.toLp 2 (fun j => A (x (j+t)))) k =
      ZMod.stdAddChar (k*t) • A (finiteFourier N E x k) := by
  rw [finiteFourier_apply, finiteFourier_apply]
  change fourierNormalization N • ZMod.dft (fun j => A (x (j+t))) k =
    ZMod.stdAddChar (k*t) • A (fourierNormalization N • ZMod.dft (fun j => x j) k)
  have hshift := vectorDFT_translation N E (fun j => A (x j)) t k
  have hop := vectorDFT_apply_operator N E A (fun j => x j) k
  rw [hshift, hop, map_smul, smul_comm]


end
end D5.S3.Quantum.Analysis.Hankel

end
