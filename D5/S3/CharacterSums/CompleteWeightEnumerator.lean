/- GID: D5/S3/CharacterSums/CompleteWeightEnumerator
   generality: G
   mirror-B: D5/B/S3/CharacterSums/CompleteWeightEnumerator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete MacWilliams transform and composition coefficients. -/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The complete weight enumerator of a linear code over a finite field is recovered
from its dot-product dual by additive-character orthogonality. -/

open scoped BigOperators Matrix

namespace D5.S3.CharacterSums.CompleteWeightEnumerator

section
variable {ι A K : Type*} [Fintype ι]

/-- The multiplicity of each alphabet symbol in a word, as a monomial exponent. -/
noncomputable def wordComposition (w : ι → A) : A →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

open scoped Classical in
theorem wordComposition_apply (w : ι → A) (a : A) :
    wordComposition w a = (Finset.univ.filter fun i => w i = a).card := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [wordComposition, Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [Field A]

/-- The usual dot-product dual of a linear code. -/
noncomputable def dotProductDual (C : Submodule A (ι → A)) : Submodule A (ι → A) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin A A) C

theorem mem_dotProductDual (C : Submodule A (ι → A)) (w : ι → A) :
    w ∈ dotProductDual C ↔ ∀ u ∈ C, u ⬝ᵥ w = 0 :=
  Iff.rfl

private theorem dotProductDual_dual (C : Submodule A (ι → A)) :
    dotProductDual (dotProductDual C) = C := by
  let B : LinearMap.BilinForm A (ι → A) := dotProductBilin A A
  have hsymm (u v : ι → A) : B u v = B v u := dotProduct_comm u v
  have hnd : B.Nondegenerate :=
    ⟨fun u h => dotProduct_eq_zero u h,
      fun v h => dotProduct_eq_zero v (fun u => (hsymm v u).trans (h u))⟩
  exact B.orthogonal_orthogonal hnd (fun u v h => (hsymm v u).trans h) C

variable [Fintype A] [Field K]

open scoped Classical in
/-- The sum over the dot-product dual is the code membership indicator times the dual size. -/
private theorem sum_dotProductDual_char (C : Submodule A (ι → A))
    (ψ : AddChar A K) (hψ : ψ ≠ 1) (w : ι → A) :
    (∑ u : dotProductDual C, ψ ((u : ι → A) ⬝ᵥ w)) =
      if w ∈ C then (Fintype.card (dotProductDual C) : K) else 0 := by
  classical
  let χ := ψ.compAddMonoidHom
    ((((dotProductBilin A A : LinearMap.BilinForm A (ι → A)).flip w).comp
      (dotProductDual C).subtype).toAddMonoidHom)
  have happly (u : dotProductDual C) : χ u = ψ ((u : ι → A) ⬝ᵥ w) := rfl
  have hmem := mem_dotProductDual (dotProductDual C) w
  rw [dotProductDual_dual C] at hmem
  have htrivial : χ = 0 ↔ w ∈ C := by
    rw [hmem]
    constructor
    · intro h u hu
      by_contra hne
      obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp hψ
      let c := a / (u ⬝ᵥ w)
      let v : dotProductDual C := ⟨c • u, (dotProductDual C).smul_mem c hu⟩
      have hv : (v : ι → A) ⬝ᵥ w = a := by
        change (c • u) ⬝ᵥ w = a
        rw [smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hne]
      apply ha
      rw [← hv, ← happly, h, AddChar.zero_apply]
    · intro h
      ext u
      rw [happly, h _ u.property, AddChar.map_zero_eq_one, AddChar.zero_apply]
  simp only [← happly, AddChar.sum_eq_ite, htrivial]

open scoped Classical in
/-- The complete weight enumerator has one monomial for every word of the code. -/
noncomputable def completeWeightEnumerator (C : Submodule A (ι → A)) : MvPolynomial A K :=
  ∑ w : C, MvPolynomial.monomial (wordComposition (w : ι → A)) 1

open scoped Classical in
/-- The product of the single-coordinate Fourier transforms, summed over the dual code. -/
noncomputable def dualWeightEnumeratorTransform (C : Submodule A (ι → A))
    (ψ : AddChar A K) : MvPolynomial A K :=
  ∑ u : dotProductDual C, ∏ i, ∑ a : A,
    MvPolynomial.C (ψ ((u : ι → A) i * a)) * MvPolynomial.X a

open scoped Classical in
/-- Complete MacWilliams identity in the direction from the dual code to the code. -/
theorem dualWeightEnumeratorTransform_eq (C : Submodule A (ι → A))
    (ψ : AddChar A K) (hψ : ψ ≠ 1) :
    dualWeightEnumeratorTransform C ψ =
      MvPolynomial.C (Fintype.card (dotProductDual C) : K) * completeWeightEnumerator C := by
  classical
  have hprod (u w : ι → A) :
      (∏ i, ψ (u i * w i)) = ψ (u ⬝ᵥ w) := by
    unfold dotProduct
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, AddChar.map_add_eq_mul]
  unfold dualWeightEnumeratorTransform completeWeightEnumerator
  simp only [Fintype.prod_sum, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
    ← MvPolynomial.monomial_sum_prod, hprod]
  rw [Finset.sum_comm]
  simp only [← map_sum, sum_dotProductDual_char C ψ hψ, Finset.mul_sum,
    MvPolynomial.C_mul_monomial, mul_one]
  rw [← Finset.sum_subtype (p := fun w : ι → A => w ∈ C)
    (s := Finset.univ.filter fun w : ι → A => w ∈ C) (by simp)
    (fun w => MvPolynomial.monomial (wordComposition w)
      (Fintype.card (dotProductDual C) : K))]
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp_all [wordComposition]

variable [CharZero K]

open scoped Classical in
/-- A prescribed coefficient counts words of the given composition via dual-code Fourier sums. -/
theorem coeff_dualWeightEnumeratorTransform_div_card (C : Submodule A (ι → A))
    (ψ : AddChar A K) (hψ : ψ ≠ 1) (d : A →₀ ℕ) :
    (dualWeightEnumeratorTransform C ψ).coeff d / (Fintype.card (dotProductDual C) : K) =
      ((Finset.univ.filter fun w : C => wordComposition (w : ι → A) = d).card : K) := by
  classical
  rw [dualWeightEnumeratorTransform_eq C ψ hψ, MvPolynomial.coeff_C_mul, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  simp only [completeWeightEnumerator, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end

end D5.S3.CharacterSums.CompleteWeightEnumerator
