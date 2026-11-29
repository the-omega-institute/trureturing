/- GID: D5/S3/QuantumBounds/Designs/YangQubitHellinger/Design
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/YangQubitHellinger/Design
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extract the fourth tensor equation and the single-copy POVM from exact qubit designs. -/

import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Projector
import D5.S3.QuantumBounds.Designs.YangQubitHellinger.Pure

open Matrix
open scoped BigOperators

namespace D5.S3.QuantumBounds.Designs.YangQubitHellinger

abbrev Word (n : ℕ) := Fin n → Fin 2
abbrev TensorMatrix (n : ℕ) := Matrix (Word n) (Word n) ℂ

/-- Matrix of the tensor power in the basis of qubit words. -/
noncomputable def tensorPower (n : ℕ) (P : QubitMatrix) : TensorMatrix n :=
  Matrix.of fun u v => ∏ j : Fin n, P (u j) (v j)

/-- The symmetric projector, given by the average of the tensor-factor permutations. -/
noncomputable def symmetricProjector (n : ℕ) : TensorMatrix n :=
  Matrix.of fun u v => (n.factorial : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin n), if v = u ∘ σ then 1 else 0

/-- Eq. (2) in dimension two, with symmetric-subspace dimension n + 1. -/
structure ExactQubitDesign {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ)
    (ψ : ι → QubitVector) : Prop where
  positive : ∀ i, 0 < w i
  sum_one : ∑ i, w i = 1
  unit : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1
  moment : ∀ n, 1 ≤ n → n ≤ t →
    (∑ i, (w i : ℂ) • tensorPower n (density (ψ i))) =
      ((n + 1 : ℕ) : ℂ)⁻¹ • symmetricProjector n

theorem tensorPower_four (P : QubitMatrix) (u v : FourWord) :
    tensorPower 4 P (wordFn u) (wordFn v) = fourTensor P P P P u v := by
  simp only [tensorPower, Matrix.of_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
    mul_one, wordFn, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rfl

theorem symmetricProjector_four (u v : FourWord) :
    symmetricProjector 4 (wordFn u) (wordFn v) = symmetricProjector4 u v := by
  have heq (σ : Equiv.Perm (Fin 4)) :
      wordFn v = wordFn u ∘ σ ↔ v = reorder σ u := by
    rw [← Function.Injective.eq_iff (Function.LeftInverse.injective wordTuple_wordFn),
      reorder, wordFn_wordTuple]
  simp only [symmetricProjector, Matrix.of_apply, symmetricProjector4, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, swapMatrix, heq]
  norm_num [Nat.factorial]

theorem design_four {ι : Type*} [Fintype ι] {t : ℕ} (ht : 4 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (h : ExactQubitDesign t w ψ) :
    (∑ i, (w i : ℂ) • fourTensor (density (ψ i)) (density (ψ i))
      (density (ψ i)) (density (ψ i))) = (5 : ℂ)⁻¹ • symmetricProjector4 := by
  ext u v
  have fourthMoment := h.moment 4 (by decide : 1 ≤ 4) ht
  have hentry := congrArg (fun M : TensorMatrix 4 => M (wordFn u) (wordFn v)) fourthMoment
  simpa only [Matrix.sum_apply, Matrix.smul_apply, tensorPower_four, symmetricProjector_four,
    Nat.reduceAdd, Nat.cast_ofNat] using hentry

/-- The single-copy effect d w_i φ_i for d = 2. -/
noncomputable def effect (w : ℝ) (ψ : QubitVector) : QubitMatrix :=
  ((2 * w : ℝ) : ℂ) • density ψ

theorem design_effects_sum {ι : Type*} [Fintype ι] {t : ℕ} (ht : 1 ≤ t)
    {w : ι → ℝ} {ψ : ι → QubitVector} (h : ExactQubitDesign t w ψ) :
    ∑ i, effect (w i) (ψ i) = 1 := by
  have hentry (a b : Fin 2) := congrArg (fun M : TensorMatrix 1 =>
    M (fun _ => a) (fun _ => b)) (h.moment 1 le_rfl ht)
  have hone (a b : Fin 2) :
      symmetricProjector 1 (fun _ => a) (fun _ => b) = (1 : QubitMatrix) a b := by
    have heq : ((fun _ : Fin 1 => b) : Word 1) = (fun _ => a) ↔ a = b := by
      constructor
      · intro e
        exact (congrFun e 0).symm
      · intro e
        rw [e]
    by_cases hab : a = b <;> simp [symmetricProjector, Function.comp_def, heq, Matrix.one_apply, hab]
  ext a b
  have hsum : (∑ i, (w i : ℂ) * density (ψ i) a b) = 2⁻¹ * (1 : QubitMatrix) a b := by
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPower, Fin.prod_univ_one, hone]
      using hentry a b
  simp only [effect, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_assoc, ← Finset.mul_sum, hsum]
  norm_num [← mul_assoc]

end D5.S3.QuantumBounds.Designs.YangQubitHellinger
