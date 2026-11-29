/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/Tensor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate the four-factor symmetric qubit projector and its trace contraction. -/

import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Scalar
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

abbrev FourWord := Fin 2 × Fin 2 × Fin 2 × Fin 2

def wordFn (u : FourWord) : Fin 4 → Fin 2 := ![u.1, u.2.1, u.2.2.1, u.2.2.2]

def weight (u : FourWord) : ℕ := u.1.val + u.2.1.val + u.2.2.1.val + u.2.2.2.val

def permCount (u v : FourWord) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
    ∀ k : Fin 4, wordFn u k = wordFn v (σ k)).card

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem permCount_eq : ∀ u v : FourWord,
    permCount u v = if weight u = weight v then
      (weight u).factorial * (4 - weight u).factorial else 0 := by
  decide +kernel


noncomputable def fourTensor {α : Type*} [Mul α]
    (A B C D : Matrix (Fin 2) (Fin 2) α) : Matrix FourWord FourWord α :=
  A ⊗ₖ (B ⊗ₖ (C ⊗ₖ D))

def wordTuple (f : Fin 4 → Fin 2) : FourWord := (f 0, f 1, f 2, f 3)

theorem wordTuple_wordFn (u : FourWord) : wordTuple (wordFn u) = u := rfl

theorem wordFn_wordTuple (f : Fin 4 → Fin 2) : wordFn (wordTuple f) = f := by
  funext k
  fin_cases k <;> rfl

def reorder (σ : Equiv.Perm (Fin 4)) (u : FourWord) : FourWord :=
  wordTuple (wordFn u ∘ σ)

noncomputable def swapMatrix (σ : Equiv.Perm (Fin 4)) : Matrix FourWord FourWord ℂ :=
  Matrix.of fun u v => if v = reorder σ u then 1 else 0

noncomputable def symmetricProjector4 : Matrix FourWord FourWord ℂ :=
  (24 : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin 4), swapMatrix σ

theorem projector_entry (u v : FourWord) :
    symmetricProjector4 u v = (permCount v u : ℂ) / 24 := by
  have heq (σ : Equiv.Perm (Fin 4)) :
      (v = reorder σ u) ↔ ∀ k : Fin 4, wordFn v k = wordFn u (σ k) := by
    rw [← Function.Injective.eq_iff (Function.LeftInverse.injective wordTuple_wordFn),
      reorder, wordFn_wordTuple, funext_iff]
    rfl
  rw [symmetricProjector4, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  simp only [swapMatrix, Matrix.of_apply, heq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, permCount, div_eq_mul_inv,
    mul_comm]

theorem contraction4 {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (P : ι → Matrix (Fin 2) (Fin 2) ℂ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ)
    (hm : ∑ i, (w i : ℂ) • fourTensor (P i) (P i) (P i) (P i) =
      (5 : ℂ)⁻¹ • symmetricProjector4) :
    (∑ i, (w i : ℂ) * (trace (A * P i) * (trace (B * P i) *
      (trace (C * P i) * trace (D * P i))))) =
      trace (fourTensor A B C D * ((5 : ℂ)⁻¹ • symmetricProjector4)) := by
  rw [← hm, Finset.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, fourTensor, ← mul_kronecker_mul,
    trace_kronecker]

noncomputable def normalizedEntry (k : ℕ) : ℂ :=
  match k with
  | 0 | 4 => 1 / 5
  | 1 | 3 => 1 / 20
  | 2 => 1 / 30
  | _ + 5 => 0

theorem projection_coeff (u v : FourWord) :
    ((5 : ℂ)⁻¹ • symmetricProjector4) u v =
      if weight v = weight u then normalizedEntry (weight v) else 0 := by
  rw [Matrix.smul_apply, smul_eq_mul, projector_entry, permCount_eq]
  have hbound : weight v ≤ 4 := by
    have h₀ := v.1.isLt
    have h₁ := v.2.1.isLt
    have h₂ := v.2.2.1.isLt
    have h₃ := v.2.2.2.isLt
    unfold weight
    omega
  split
  · interval_cases h : weight v <;> norm_num [normalizedEntry, Nat.factorial]
  · simp

theorem trace_four_entries (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (fourTensor A B C D * ((5 : ℂ)⁻¹ • symmetricProjector4)) =
      ∑ u : FourWord, ∑ v : FourWord,
        (A u.1 v.1 * (B u.2.1 v.2.1 * (C u.2.2.1 v.2.2.1 * D u.2.2.2 v.2.2.2))) *
        (if weight u = weight v then normalizedEntry (weight u) else 0) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, fourTensor, Matrix.kroneckerMap_apply,
    projection_coeff]

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
