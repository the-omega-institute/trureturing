/- GID: D5/S3/Quantum/Analysis/Hankel/FiniteSections/CyclicDiagonalization
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The finite Fourier transform diagonalizes cyclic crossings by the regularly sampled phases. -/

import D5.S3.Quantum.Analysis.Hankel.FiniteSections.FourierCoordinates
import D5.S3.Quantum.Analysis.Hankel.FiniteSections.WrappedCrossings
import D5.S3.Quantum.Analysis.Hankel.FiniteSections.BlockDiagonal
import D5.S3.Quantum.Analysis.Hankel.CellSymbol

/-! The finite Fourier transform diagonalizes cyclic crossings by the regularly sampled phases. -/

section

open TraceClassFiniteBlocks

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (N : ℕ) [NeZero N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def cycleIndex : Blocks (Fin N) E ≃ₗᵢ[ℂ] Blocks (ZMod N) E :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ E (ZMod.finEquiv N).toEquiv

theorem cycleIndex_apply (x : Blocks (Fin N) E) (k : ZMod N) :
    cycleIndex N x k = x ((ZMod.finEquiv N).symm k) := rfl

private theorem cycleIndex_naturalShift (i : Fin N) (m : ℕ) :
    ZMod.finEquiv N ⟨(i.val+m)%N, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ =
      ZMod.finEquiv N i + (m : ZMod N) := by
  have hv (i : Fin N) : (ZMod.finEquiv N i).val = i.val := by
    cases N with
    | zero => exact i.elim0
    | succ n => rfl
  apply ZMod.val_injective N
  rw [hv, ZMod.val_add, hv, ZMod.val_natCast, Nat.add_mod_mod]

theorem cycleIndex_cyclicCellCrossing (T : TraceClass E) (m : ℕ)
    (x : Blocks (Fin N) E) (j : ZMod N) :
    cycleIndex N ((cyclicCellCrossing T N m).val x) j =
      T.val (cycleIndex N x (j + (m : ZMod N))) := by
  simp only [cycleIndex_apply, cyclicCellCrossing_apply]
  let i := (ZMod.finEquiv N).symm j
  have hj : ZMod.finEquiv N i = j := (ZMod.finEquiv N).apply_symm_apply j
  have he := (cycleIndex_naturalShift N i m).trans (congrArg (· + (m : ZMod N)) hj)
  have he' := congrArg (ZMod.finEquiv N).symm he
  rw [RingEquiv.symm_apply_apply] at he'
  exact congrArg (fun y => T.val (x y)) he'

def cyclicCellFourier : Blocks (Fin N) E ≃ₗᵢ[ℂ] Blocks (ZMod N) E :=
  (cycleIndex N).trans (finiteFourier N E)

theorem cyclicCellFourier_action (T : TraceClass E) (m : ℕ)
    (x : Blocks (Fin N) E) (j : ZMod N) :
    cyclicCellFourier N ((cyclicCellCrossing T N m).val x) j =
      ZMod.stdAddChar (j*(m : ZMod N)) • T.val (cyclicCellFourier N x j) := by
  have he : cycleIndex N ((cyclicCellCrossing T N m).val x) =
      WithLp.toLp 2 (fun k => T.val (cycleIndex N x (k+(m : ZMod N)))) := by
    ext k
    exact cycleIndex_cyclicCellCrossing N T m x k
  change finiteFourier N E (cycleIndex N ((cyclicCellCrossing T N m).val x)) j =
    ZMod.stdAddChar (j*(m : ZMod N)) • T.val (finiteFourier N E (cycleIndex N x) j)
  rw [he]
  exact finiteFourier_shifted_operator N E T.val (cycleIndex N x) _ j

end
end D5.S3.Quantum.Analysis.Hankel

end

section

open TraceClassFiniteBlocks D5.S3.Quantum.Analysis.TraceClass
open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (N : ℕ) [NeZero N]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem fourier_transport_apply (T : TraceClass (Blocks (Fin N) E))
    (x : Blocks (ZMod N) E) :
    isometricSandwich (cyclicCellFourier N).toLinearIsometry T.val x =
      cyclicCellFourier N (T.val ((cyclicCellFourier N).symm x)) := by
  let U := (cyclicCellFourier N :
    Blocks (Fin N) E ≃ₗᵢ[ℂ] Blocks (ZMod N) E)
  have ha :
      U.toLinearIsometry.toContinuousLinearMap.adjoint = U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext1 y
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪y, U z⟫_ℂ = ⟪U.symm y, z⟫_ℂ
    rw [← U.inner_map_map (U.symm y) z, U.apply_symm_apply]
  change U (T.val (U.toLinearIsometry.toContinuousLinearMap.adjoint x)) = _
  rw [ha]
  rfl

/-- The cyclic crossing itself splits into the correct phase-scaled fiber operators. -/
theorem cyclicCellCrossing_fourier_diagonal (T : TraceClass E) (m : ℕ) :
    isometricSandwich (cyclicCellFourier N).toLinearIsometry (cyclicCellCrossing T N m).val =
      (cellDiagonal (fun j : ZMod N => ZMod.stdAddChar (j*(m : ZMod N)) • T)).val := by
  ext1 x
  ext j
  rw [fourier_transport_apply, cyclicCellFourier_action, LinearIsometryEquiv.apply_symm_apply,
    cellDiagonal_apply]
  rfl

theorem cyclicCellCrossing_norm (T : TraceClass E) (m : ℕ) :
    ‖cyclicCellCrossing T N m‖ =
      ∑ j : ZMod N, ‖ZMod.stdAddChar (j*(m : ZMod N)) • T‖ := by
  let A := cyclicCellCrossing T N m
  obtain ⟨hU, hnorm⟩ := isometricSandwich_traceNorm (cyclicCellFourier N).toLinearIsometry
    A.val (TraceClass.isTraceClass_coe A)
  let B := cellDiagonal (fun j : ZMod N => ZMod.stdAddChar (j*(m : ZMod N)) • T)
  have heq : isometricSandwich (cyclicCellFourier N).toLinearIsometry A.val = B.val :=
    cyclicCellCrossing_fourier_diagonal N T m
  have h : ‖B‖ = ‖A‖ :=
    (traceNorm_transport heq hU).symm.trans hnorm
  exact h.symm.trans (cellDiagonal_norm _)


private def adjointCellTrace {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (T : TraceClass F) : TraceClass F :=
  TraceClass.ofOperator (star T.val) (isTraceClass_star (TraceClass.isTraceClass_coe T))

private theorem cellDiagonal_adjoint_zmod (T : ZMod N → TraceClass E) :
    (cellDiagonal T).val.adjoint = (cellDiagonal (fun i => adjointCellTrace (T i))).val := by
  ext1 x
  apply ext_inner_right ℂ
  intro y
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  congr 1
  ext i
  rw [cellDiagonal_apply, cellDiagonal_apply]
  exact (adjoint_inner_left (T i).val (y i) (x i)).symm

private theorem sandwich_adjoint
    {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (U : F →ₗᵢ[ℂ] G) (T : F →L[ℂ] F) :
    (isometricSandwich U T).adjoint = isometricSandwich U T.adjoint := by
  simp only [isometricSandwich, adjoint_comp, adjoint_adjoint, comp_assoc]

private theorem sandwich_add
    {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (U : F →ₗᵢ[ℂ] G) (T S : F →L[ℂ] F) :
    isometricSandwich U (T+S) = isometricSandwich U T + isometricSandwich U S := by
  ext1 x
  simp [isometricSandwich, map_add]

theorem cyclicPhasePair_fourier_diagonal (T : TraceClass E) (m : ℕ) :
    isometricSandwich (cyclicCellFourier N).toLinearIsometry
      (phasePair 1 (cyclicCellCrossing T N m)).val =
      (cellDiagonal (fun j : ZMod N => phasePair (ZMod.stdAddChar (j*(m : ZMod N))) T)).val := by
  let U := (cyclicCellFourier N :
    Blocks (Fin N) E ≃ₗᵢ[ℂ] Blocks (ZMod N) E).toLinearIsometry
  let C := cyclicCellCrossing T N m
  let φ (j : ZMod N) := ZMod.stdAddChar (j*(m : ZMod N))
  let D := cellDiagonal (fun j => φ j • T)
  have h := cyclicCellCrossing_fourier_diagonal N T m
  change isometricSandwich U C.val = D.val at h
  change isometricSandwich U (phasePair 1 C).val = (cellDiagonal (fun j => phasePair (φ j) T)).val
  have hstar : isometricSandwich U (star C.val) =
      (cellDiagonal (fun j => adjointCellTrace (φ j • T))).val := by
    change isometricSandwich U C.val.adjoint = _
    rw [← sandwich_adjoint, h]
    exact cellDiagonal_adjoint_zmod N (fun j => φ j • T)
  rw [phasePair_value, star_one, one_smul, one_smul, sandwich_add, h, hstar]
  ext1 x
  ext i
  have hD : D.val x i = φ i • T.val (x i) :=
    cellDiagonal_apply (fun j => φ j • T) x i
  simp only [add_apply, PiLp.add_apply, cellDiagonal_apply, phasePair_value, smul_apply,
    TraceClass.ofOperator_coe, adjointCellTrace, hD]
  change φ i • T.val (x i) + (star (φ i • T.val)) (x i) = _
  rw [star_smul]
  rfl


end
end D5.S3.Quantum.Analysis.Hankel

end

section

open Real
open scoped ComplexOrder

namespace D5.S3.Quantum.Analysis.Hankel
noncomputable section

variable (N : ℕ) [NeZero N]

theorem sample_phase_char (j : ZMod N) (m : ℕ) :
    ZMod.stdAddChar (j * (m : ZMod N)) =
      Complex.exp ((((m : ℝ) * (j.val * ((2*π)/N)) : ℝ) : ℂ) * Complex.I) := by
  have hj : ((j.val : ℕ) : ZMod N) = j := ZMod.natCast_zmod_val j
  have hz : j * (m : ZMod N) = (((j.val*m : ℕ) : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, Nat.cast_mul, hj]
  rw [hz, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

end
end D5.S3.Quantum.Analysis.Hankel

end
