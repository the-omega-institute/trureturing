/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns/ReturnInertia
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Quadratic return identities and rational inertia under invertible Hermitian congruence. -/

import D5.S3.Quantum.AURICOmega.NativeClock.ReflectionMemoryReturns
import D5.S3.Weil.Pick.DiagonalSignNegativeIndex
import D5.S3.Weil.Pick.InvertibleHermitianInertiaPullback
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Quadratic return identities and rational inertia under invertible Hermitian congruence. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.InertiaCore

open Matrix RHLinalg
open D5.S3.Weil.Pick.InvertibleHermitianInertiaPullback
open D5.S3.Weil.Pick.DiagonalSignNegativeIndex

noncomputable def complexify {n : Type} (A : Matrix n n ℚ) : Matrix n n ℂ :=
  A.map (Rat.castHom ℂ)

private theorem complexify_mul {n : Type} [Fintype n] (A B : Matrix n n ℚ) :
    complexify (A * B) = complexify A * complexify B := Matrix.map_mul

private theorem complexify_transpose {n : Type} (A : Matrix n n ℚ) :
    complexify Aᵀ = (complexify A)ᴴ := by
  ext i j
  change ((A j i : ℚ) : ℂ) = star ((A j i : ℚ) : ℂ)
  simp

private theorem complexify_diag {n : Type} [DecidableEq n] (w : n → ℚ) :
    complexify (diagonal w) = realDiagonal (fun i => (w i : ℝ)) := by
  ext i j
  by_cases same : i = j
  · subst j
    simp [complexify, realDiagonal]
  · simp [complexify, realDiagonal, diagonal_apply_ne _ same]

theorem complexify_hermitian {n : Type} {A : Matrix n n ℚ} (symm : Aᵀ = A) :
    (complexify A).IsHermitian := by
  change (complexify A)ᴴ = complexify A
  rw [← complexify_transpose, symm]

/-- A rational invertible congruence provides a kernel-checkable negative-index certificate. -/
theorem negative_index_of_congruence {n : Type} [Fintype n] [DecidableEq n]
    (A B C : Matrix n n ℚ) (w : n → ℚ) (symm : Aᵀ = A) (unit : B * C = 1)
    (congruence : Bᵀ * A * B = diagonal w) :
    negIndex (complexify_hermitian symm) =
      negativeWeightCount (fun i => (w i : ℝ)) := by
  have unitC : complexify B * complexify C = 1 := by
    rw [← complexify_mul, unit]
    exact Matrix.map_one (n := n) (Rat.castHom ℂ) (map_zero _) (map_one _)
  have detEq : (complexify B).det * (complexify C).det = 1 := by
    rw [← Matrix.det_mul, unitC, Matrix.det_one]
  have detUnit : IsUnit (complexify B).det :=
    isUnit_iff_ne_zero.mpr (fun h => by simp [h] at detEq)
  have eq : (complexify B)ᴴ * complexify A * complexify B =
      realDiagonal (fun i => (w i : ℝ)) := by
    rw [← complexify_transpose, ← complexify_mul, ← complexify_mul, congruence, complexify_diag]
  have h := (inertia_invariant_of_isUnit_det (complexify_hermitian symm)
    (complexify B) detUnit).2
  rw [← h]
  have target : ∀ (M : Matrix n n ℂ) (hermitian : M.IsHermitian),
      M = realDiagonal (fun i => (w i : ℝ)) →
      negIndex hermitian = negativeWeightCount (fun i => (w i : ℝ)) := by
    intro M hermitian e
    subst M
    exact real_diagonal_negIndex_eq_negative_count _
  exact target _ _ eq

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateFiniteReturns.InertiaCore
