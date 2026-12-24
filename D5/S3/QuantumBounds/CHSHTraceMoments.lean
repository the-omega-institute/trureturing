/- GID: D5/S3/QuantumBounds/CHSHTraceMoments
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/CHSHTraceMoments
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cancel the mixed CHSH trace moments and determine all odd CHSH traces. -/

import D5.S3.QuantumBounds.CHSHSectorMultiplicity
import D5.S3.QuantumBounds.LandauIdentity.Involutions

/-! Ordinary matrix traces of odd powers of the finite CHSH operator. -/

namespace D5.S3.QuantumBounds.CHSHTraceMoments

open Matrix CHSHSectorMultiplicity
open scoped Kronecker

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ)
  (hA₀ : A₀ ^ 2 = 1) (hA₁ : A₁ ^ 2 = 1)

local notation "S" => chsh A₀ A₁ B₀ B₁
local notation "C" => area A₀ A₁ B₀ B₁
local notation "K" => commutator A₀ A₁
local notation "P" => K ⊗ₖ (1 : Matrix n n ℂ)
local notation "Q" => (1 : Matrix m m ℂ) ⊗ₖ commutator B₀ B₁

include hA₀ hA₁ in
/-- Every mixed trace of an odd CHSH power and a positive power of the commutator area
vanishes for Alice's involutions and arbitrary Bob matrices. -/
theorem trace_odd_pow_mul_area_pow (r k : ℕ) :
    (S ^ (2 * r + 1) * C ^ (k + 1)).trace = 0 := by
  obtain ⟨hPQ, hQP⟩ := lifted_products A₀ A₁ B₀ B₁
  have hComm : Commute P Q := hPQ.trans hQP.symm
  have hPC : Commute P C := by
    have h := (Commute.refl P).mul_right hComm
    rw [hPQ, Commute.neg_right_iff] at h
    exact h
  have hPS : SemiconjBy P S (-S) := by
    have tensor {A : Matrix m m ℂ} (B : Matrix n n ℂ) (h : A * K = -(K * A)) :
        SemiconjBy P (A ⊗ₖ B) (-(A ⊗ₖ B)) := by
      change P * (A ⊗ₖ B) = -(A ⊗ₖ B) * P
      rw [neg_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        one_mul, mul_one, h]
      change (K * A) ⊗ₖ B = -((kroneckerBilinear (R := ℂ)).flip B (-(K * A)))
      rw [map_neg, neg_neg]
      rfl
    have h₀ := (local_anticommute A₀ A₁ hA₀).1
    have h₁ := (local_anticommute A₁ A₀ hA₁).2
    simpa only [chsh, sub_eq_add_neg, neg_add, neg_neg] using
      (((tensor B₀ h₀).add_right (tensor B₁ h₀)).add_right
        (tensor B₀ h₁)).sub_right (tensor B₁ h₁)
  let R := S ^ (2 * r + 1)
  have hPR : P * R = -(R * P) := by
    simpa only [(odd_two_mul_add_one r).neg_pow, neg_mul] using
      (hPS.pow_right (2 * r + 1)).eq
  let T := R * (Q * C ^ k)
  have hPT : P * T = R * C ^ (k + 1) := by
    dsimp only [T]
    rw [← mul_assoc P, hPR, neg_mul, mul_assoc R P, ← mul_assoc P Q, hPQ,
      neg_mul, mul_neg, neg_neg, ← pow_succ']
  have hTP : T * P = -(R * C ^ (k + 1)) := by
    dsimp only [T]
    rw [mul_assoc R, mul_assoc Q, (hPC.pow_right k).symm.eq, ← mul_assoc Q P,
      hQP, neg_mul, ← pow_succ', mul_neg]
  have hTrace := Matrix.trace_mul_comm P T
  rw [hPT, hTP, Matrix.trace_neg] at hTrace
  exact CharZero.eq_neg_self_iff.mp hTrace

include hA₀ hA₁ in
/-- For four involutions, the ordinary trace of each odd CHSH power is
the trace of the first power multiplied by the corresponding power of four. -/
theorem trace_odd_pow (hB₀ : B₀ ^ 2 = 1) (hB₁ : B₁ ^ 2 = 1) (r : ℕ) :
    (S ^ (2 * r + 1)).trace = (4 : ℂ) ^ r * (S).trace := by
  have hSquare : S ^ 2 = (4 : ℂ) • (1 : Matrix (m × n) (m × n) ℂ) + C := by
    have h := LandauIdentity.landau_identity_of_sq_eq_one A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁
    change S ^ 2 = 4 • (1 : Matrix (m × n) (m × n) ℂ) + C at h
    rw [← Nat.cast_smul_eq_nsmul ℂ] at h
    exact h
  induction r with
  | zero => simp
  | succ r ih =>
    have hCancel : (S ^ (2 * r + 1) * C).trace = 0 := by
      simpa only [Nat.zero_add, pow_one] using
        trace_odd_pow_mul_area_pow A₀ A₁ B₀ B₁ hA₀ hA₁ r 0
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, hSquare,
      mul_add, mul_smul_comm, mul_one, Matrix.trace_add, Matrix.trace_smul,
      hCancel, add_zero, ih, smul_eq_mul, pow_succ', mul_assoc]

/-- A square-one matrix excluded by the Hermitian observable hypothesis. -/
example :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, -1]
    X ^ 2 = 1 ∧ ¬ X.IsHermitian := by
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · intro h
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h.eq
    norm_num [Matrix.conjTranspose_apply] at hEntry

end D5.S3.QuantumBounds.CHSHTraceMoments
