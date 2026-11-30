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
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! Binary-word transport counts and the four-factor trace contraction. -/

open Matrix
open scoped BigOperators Kronecker

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

abbrev Word (n : ℕ) := Fin n → Fin 2
abbrev TensorMatrix (n : ℕ) := Matrix (Word n) (Word n) ℂ

def wordWeight {n : ℕ} (u : Word n) : ℕ := ∑ k, (u k).val

def wordPermCount {n : ℕ} (u v : Word n) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ k, u k = v (σ k)).card

private theorem wordWeight_eq_card {n : ℕ} (u : Word n) :
    wordWeight u = Fintype.card {k // u k = 1} := by
  rw [wordWeight, Fintype.card_subtype]
  calc
    (∑ k, (u k).val) = ∑ k : Fin n, if u k = 1 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      generalize u k = a
      fin_cases a <;> decide
    _ = _ := Finset.sum_boole (R := ℕ) (fun k => u k = 1) Finset.univ

/-- Restriction to the two colour classes gives a product of permutation fibres. -/
theorem wordPermCount_eq {n : ℕ} (u v : Word n) :
    wordPermCount u v = if wordWeight u = wordWeight v then
      (wordWeight u).factorial * (n - wordWeight u).factorial else 0 := by
  let p := fun k => u k = 1
  let q := fun k => v k = 1
  let Transport := {σ : Equiv.Perm (Fin n) // ∀ k, u k = v (σ k)}
  have hweight (σ : Transport) : wordWeight u = wordWeight v := by
    rw [wordWeight_eq_card, wordWeight_eq_card]
    exact Fintype.card_congr (σ.1.subtypeEquiv fun k => by rw [σ.2 k])
  rw [wordPermCount, ← Fintype.card_subtype]
  change Fintype.card Transport = _
  by_cases h : wordWeight u = wordWeight v
  · have hp : Fintype.card (Subtype p) = Fintype.card (Subtype q) := by
      simpa only [wordWeight_eq_card] using h
    have hn : Fintype.card {k // ¬ p k} = Fintype.card {k // ¬ q k} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hp]
    have hcolour (a b : Fin 2) (e : a = 1 ↔ b = 1) : a = b := by
      fin_cases a <;> fin_cases b <;> simp_all
    have glue_pos (e : Subtype p ≃ Subtype q) (f : {k // ¬p k} ≃ {k // ¬q k})
        (k : Fin n) (hk : p k) : Equiv.subtypeCongr e f k = e ⟨k, hk⟩ := by
      change (Equiv.sumCompl q) (Equiv.sumCongr e f ((Equiv.sumCompl p).symm k)) = _
      rw [Equiv.sumCompl_symm_apply_of_pos (p := p) hk]
      rfl
    have glue_neg (e : Subtype p ≃ Subtype q) (f : {k // ¬p k} ≃ {k // ¬q k})
        (k : Fin n) (hk : ¬p k) : Equiv.subtypeCongr e f k = f ⟨k, hk⟩ := by
      change (Equiv.sumCompl q) (Equiv.sumCongr e f ((Equiv.sumCompl p).symm k)) = _
      rw [Equiv.sumCompl_symm_apply_of_neg (p := p) hk]
      rfl
    let split : Transport ≃ ((Subtype p ≃ Subtype q) × ({k // ¬ p k} ≃ {k // ¬ q k})) :=
      { toFun := fun σ =>
          (σ.1.subtypeEquiv (fun k => by change u k = 1 ↔ v (σ.1 k) = 1; rw [σ.2 k]),
           σ.1.subtypeEquiv (fun k => by change u k ≠ 1 ↔ v (σ.1 k) ≠ 1; rw [σ.2 k]))
        invFun := fun e => ⟨Equiv.subtypeCongr e.1 e.2, fun k => by
          apply hcolour
          change p k ↔ q (Equiv.subtypeCongr e.1 e.2 k)
          by_cases hk : p k
          · rw [glue_pos _ _ _ hk]
            exact iff_of_true hk (e.1 ⟨k, hk⟩).2
          · rw [glue_neg _ _ _ hk]
            exact iff_of_false hk (e.2 ⟨k, hk⟩).2⟩
        left_inv := by
          intro σ
          apply Subtype.ext
          apply Equiv.ext
          intro k
          by_cases hk : p k
          · exact glue_pos _ _ _ hk
          · exact glue_neg _ _ _ hk
        right_inv := by
          intro e
          apply Prod.ext
          · ext k
            simp [Equiv.subtypeCongr]
          · ext k
            simp [Equiv.subtypeCongr] }
    rw [ite_eq_left h, Fintype.card_congr split, Fintype.card_prod,
      Fintype.card_equiv (Fintype.equivOfCardEq hp),
      Fintype.card_equiv (Fintype.equivOfCardEq hn), Fintype.card_subtype_compl,
      Fintype.card_fin, wordWeight_eq_card]
  · let : IsEmpty Transport := ⟨fun σ => h (hweight σ)⟩
    rw [ite_eq_right h, Fintype.card_eq_zero]

/-- The symmetric projector, given by the average of the tensor-factor permutations. -/
noncomputable def symmetricProjector (n : ℕ) : TensorMatrix n :=
  Matrix.of fun u v => (n.factorial : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), if v = u ∘ σ then 1 else 0

theorem symmetricProjector_entry {n : ℕ} (u v : Word n) :
    symmetricProjector n u v = (wordPermCount v u : ℂ) / n.factorial := by
  simp only [symmetricProjector, Matrix.of_apply, funext_iff, Function.comp_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, wordPermCount,
    div_eq_mul_inv, mul_comm]

abbrev FourWord := Fin 2 × Fin 2 × Fin 2 × Fin 2

def wordFn (u : FourWord) : Word 4 := ![u.1, u.2.1, u.2.2.1, u.2.2.2]

def weight (u : FourWord) : ℕ := u.1.val + u.2.1.val + u.2.2.1.val + u.2.2.2.val

noncomputable def fourTensor {α : Type*} [Mul α]
    (A B C D : Matrix (Fin 2) (Fin 2) α) : Matrix FourWord FourWord α :=
  A ⊗ₖ (B ⊗ₖ (C ⊗ₖ D))

noncomputable def symmetricProjector4 : Matrix FourWord FourWord ℂ :=
  Matrix.of fun u v => symmetricProjector 4 (wordFn u) (wordFn v)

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
  have hw (a : FourWord) : wordWeight (wordFn a) = weight a := by
    simp only [wordWeight, wordFn, Fin.sum_univ_succ, Fin.sum_univ_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, weight]
    omega
  rw [Matrix.smul_apply, smul_eq_mul, symmetricProjector4, Matrix.of_apply,
    symmetricProjector_entry, wordPermCount_eq, hw, hw]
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
