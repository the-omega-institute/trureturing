/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitPairTomography
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitPairTomography
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The square of the retained two-rebit frame distinguishes equal real product statistics. -/

import D5.S3.Quantum.Foundation.ComplexLocalTomography
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
Omega original.

Two real rational density frames with equal product statistics.
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker Matrix
open D5.S3.Quantum.Foundation.ComplexLocalTomography
  (real_skew_kron_orthogonal_to_symmetric_products)

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography

private abbrev Local (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev Joint (R : Type*) := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R

private def x {R : Type*} [Zero R] [One R] : Local R := !![0, 1; 1, 0]
private def j {R : Type*} [Zero R] [One R] [Neg R] : Local R := !![0, -1; 1, 0]
private def z {R : Type*} [Zero R] [One R] [Neg R] : Local R := !![1, 0; 0, -1]

/-- The two real rational density matrices. Here the complex Pauli Y is iJ,
so its tensor square is the real matrix -J ⊗ J. -/
private def rho {R : Type*} [Field R] (plusY : Bool) : Joint R :=
  (1 / 4 : R) •
    (1 + (1 / 2 : R) • (x ⊗ₖ x + (if plusY then -1 else 1 : R) • (j ⊗ₖ j)))

private def retain (c : ℝ) (ρ : Joint ℝ) : Joint ℝ :=
  c • ρ + (1 - c) • diagonal ρ.diag

private def nextFrame (c : ℝ) (ρ : Joint ℝ) : Joint ℝ :=
  let retained := retain c ρ
  let squared := retained * retained
  squared.trace⁻¹ • squared

private def duplicateRow (plusY : Bool) : Fin 2 × Fin 2 :=
  if plusY then (1, 0) else (1, 1)

private def gramFactor (plusY : Bool) : Joint ℝ :=
  fun i k => if i = duplicateRow plusY then 0 else 4 * rho plusY i k

private theorem rho_gram (plusY : Bool) :
    rho plusY = (1 / 4 : ℝ) • ((gramFactor plusY)ᴴ * gramFactor plusY) := by
  ext ⟨i, k⟩ ⟨p, q⟩
  cases plusY <;> fin_cases i <;> fin_cases k <;> fin_cases p <;> fin_cases q <;>
    norm_num [gramFactor, duplicateRow, rho, x, j, Matrix.mul_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private theorem rho_pos (plusY : Bool) : (rho (R := ℝ) plusY).PosSemidef := by
  rw [rho_gram]
  exact (posSemidef_conjTranspose_mul_self (gramFactor plusY)).smul (by norm_num)

private theorem rho_trace (plusY : Bool) : (rho (R := ℝ) plusY).trace = 1 := by
  cases plusY <;>
    norm_num [rho, x, j, Matrix.trace, Matrix.diag, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

private theorem rho_rational (plusY : Bool) :
    (rho (R := ℚ) plusY).map (fun a => (a : ℝ)) = rho plusY := by
  ext ⟨i, k⟩ ⟨p, q⟩
  cases plusY <;> fin_cases i <;> fin_cases k <;> fin_cases p <;> fin_cases q <;>
    norm_num [rho, x, j, Matrix.kronecker_apply, Matrix.one_apply]

private theorem rho_same_product (A B : Local ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    (rho false * (A ⊗ₖ B)).trace = (rho true * (A ⊗ₖ B)).trace := by
  have hj : (j : Local ℝ)ᵀ = -j := by
    ext r s
    fin_cases r <;> fin_cases s <;> norm_num [j]
  have h := (real_skew_kron_orthogonal_to_symmetric_products j A j B hj hj hA hB).2
  simp [rho, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h]

private theorem tr_square (c : ℝ) (plusY : Bool) :
    (retain c (rho plusY) * retain c (rho plusY)).trace = (2 + c ^ 2) / 8 := by
  cases plusY <;>
    norm_num [retain, rho, x, j, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.diagonal_apply] <;> ring

private theorem tr_weighted_square (c : ℝ) (plusY : Bool) :
    ((retain c (rho plusY) * retain c (rho plusY)) * (z ⊗ₖ z)).trace =
      (if plusY then -1 else 1 : ℝ) * c ^ 2 / 8 := by
  cases plusY <;>
    norm_num [retain, rho, x, j, z, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kronecker_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.diagonal_apply] <;> ring

private theorem throat_readout (c : ℝ) (plusY : Bool) :
    (nextFrame c (rho plusY) * (z ⊗ₖ z)).trace =
      (if plusY then -1 else 1 : ℝ) * c ^ 2 / (2 + c ^ 2) := by
  rw [nextFrame, Matrix.smul_mul, Matrix.trace_smul, tr_square, tr_weighted_square]
  simp only [smul_eq_mul]
  have h : 2 + c ^ 2 ≠ 0 := by positivity
  field_simp

/-- Input product observations agree for all real symmetric one-site tests.
The normalized square sends the two states to distinct Z ⊗ Z readouts whenever c ≠ 0. -/
theorem two_rebit_exact_separation (c : ℝ) :
    let ρplus := rho (R := ℝ) true
    let ρminus := rho (R := ℝ) false
    ρplus.PosSemidef ∧ ρminus.PosSemidef ∧ ρplus.trace = 1 ∧ ρminus.trace = 1 ∧
    (∃ ρ₁ ρ₂ : Joint ℚ,
      ρ₁.map (fun a => (a : ℝ)) = ρplus ∧ ρ₂.map (fun a => (a : ℝ)) = ρminus) ∧
    (∀ A B : Local ℝ, Aᵀ = A → Bᵀ = B →
      (ρplus * (A ⊗ₖ B)).trace = (ρminus * (A ⊗ₖ B)).trace) ∧
    (nextFrame c ρminus * (z ⊗ₖ z)).trace - (nextFrame c ρplus * (z ⊗ₖ z)).trace =
      2 * c ^ 2 / (2 + c ^ 2) := by
  dsimp only
  refine ⟨rho_pos true, rho_pos false, rho_trace true, rho_trace false,
    ⟨rho true, rho false, rho_rational true, rho_rational false⟩,
    fun A B hA hB => (rho_same_product A B hA hB).symm, ?_⟩
  rw [throat_readout, throat_readout]
  simp
  ring

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography
