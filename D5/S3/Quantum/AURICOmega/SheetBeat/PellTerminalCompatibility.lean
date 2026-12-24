/- GID: D5/S3/Quantum/AURICOmega/SheetBeat/PellTerminalCompatibility
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/SheetBeat/PellTerminalCompatibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A native gate word preserving the signed center axis restricts the final comoving pinch to two rows. -/

import D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare

namespace D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility

open Klein64TwoSheetPurity
open D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open scoped Matrix

/-- A native word preserving the center axis up to sign transports the final
laboratory pinch to Book row 1 or 2. The Lean row indices start at zero. -/
theorem pellTerminalCompatibleRow_of_centerAxis (gs : List (Fin 64)) :
    let Q := square 2 2
    let Γ := gateProduct gs
    (Γᵀ * Q * Γ = Q ∨ Γᵀ * Q * Γ = -Q) →
      ∃ r : Fin 3, (r = 0 ∨ r = 1) ∧ ∀ (c : ℚ) (Y : Mat),
        Γᵀ * frameDephase c 0 (Γ * Y * Γᵀ) * Γ = frameDephase c r Y := by
  intro Q Γ hQ
  obtain ⟨r, htransport, _⟩ := gateProduct_conj_frameDephase gs 0
  let push : Mat →ₗ[ℚ] Mat :=
    (LinearMap.mulRight ℚ Γᵀ).comp (LinearMap.mulLeft ℚ Γ)
  let pull : Mat →ₗ[ℚ] Mat :=
    (LinearMap.mulRight ℚ Γ).comp (LinearMap.mulLeft ℚ Γᵀ)
  have hleft : Function.LeftInverse pull push := by
    intro Y
    simpa [push, pull, frameDephase_eq] using htransport 1 Y
  have hright : Function.RightInverse pull push :=
    hleft.rightInverse_of_surjective (LinearMap.injective_iff_surjective.mp hleft.injective)
  have labPos : frameDephase 0 0 Q = 0 := by decide +kernel
  have labNeg : frameDephase 0 0 (-Q) = 0 := by decide +kernel
  have rowThree : frameDephase 0 2 Q ≠ 0 := by decide +kernel
  have reconjugate : Γ * (Γᵀ * Q * Γ) * Γᵀ = Q := hright Q
  have labZero : frameDephase 0 0 (Γ * Q * Γᵀ) = 0 := by
    rcases hQ with hp | hn
    · rw [hp] at reconjugate
      rw [reconjugate, labPos]
    · rw [hn, Matrix.mul_neg, Matrix.neg_mul] at reconjugate
      have hf : Γ * Q * Γᵀ = -Q := neg_eq_iff_eq_neg.mp reconjugate
      rw [hf, labNeg]
  refine ⟨r, ?_, htransport⟩
  have hne : r ≠ 2 := by
    intro hr
    have h := (show Γᵀ * frameDephase 0 0 (Γ * Q * Γᵀ) * Γ =
      frameDephase 0 r Q from htransport 0 Q)
    rw [labZero, Matrix.mul_zero, Matrix.zero_mul, hr] at h
    exact rowThree h.symm
  have hrows : ∀ a : Fin 3, a ≠ 2 → a = 0 ∨ a = 1 := by decide +kernel
  exact hrows r hne

end D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility
