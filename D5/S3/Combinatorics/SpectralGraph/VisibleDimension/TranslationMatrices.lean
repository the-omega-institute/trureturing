/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/TranslationMatrices
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Translation-invariant matrices, their characters, and the Walsh transform on F_2^r. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

/-!
# Translation-invariant matrices and the Walsh transform

Let `C` be a finite abelian group and `k : C → ℝ` an even function.  The characters of `C` form a
basis of `ℂ^C` consisting of eigenvectors of the matrix `K(x,y) = k(y - x)`, and the eigenvalue of
`ψ` is the Fourier coefficient `∑ k(z) ψ(z)`, a real number.  So the multiplicity of an eigenvalue
is the number of characters with this Fourier coefficient, and the visible dimension is the number
of different Fourier coefficients.

On a vector space over the field with two elements the characters are `t ↦ (-1)^{ξ(t)}` for linear
forms `ξ`, and the Fourier transform is the Walsh transform.  Every vertex sees all dimensions
exactly when the Walsh transform is injective.  That forces the support of the weight outside `0` to
span the space.  If the support lies in a basis, injectivity is a condition on signed sums of
weights.
-/

set_option autoImplicit false

open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

open SpectralDecomposition

open private mem_eigSpace mem_spectrum_iff_mult from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

section Eigenbasis

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- If `ℂ^X` has a basis of eigenvectors of the real matrix `K` with real eigenvalues `l i`, then
the multiplicity of `μ` is the number of indices with `l i = μ`. -/
private theorem mult_eq_card_of_basis {ι : Type*} [Fintype ι] {K : Matrix X X ℝ}
    (b : Basis ι ℂ (X → ℂ)) (l : ι → ℝ)
    (h : ∀ i x, ∑ y, (K x y : ℂ) * b i y = (l i : ℂ) * b i x) (μ : ℝ) :
    mult K μ = Nat.card {i // l i = μ} := by
  classical
  let E : Submodule ℂ (X → ℂ) :=
    { carrier := {f | ∀ x, ∑ y, (K x y : ℂ) * f y = (μ : ℂ) * f x}
      add_mem' := fun {f g} hf hg x => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hf x, hg x]
      zero_mem' := fun x => by simp
      smul_mem' := fun c f hf x => by
        have := hf x
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [mul_left_comm, ← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring }
  have hE : ∀ f, f ∈ E ↔ ∀ x, ∑ y, (K x y : ℂ) * f y = (μ : ℂ) * f x := fun f => Iff.rfl
  have h1 : E = Submodule.span ℂ (Set.range fun i : {i // l i = μ} => b i) := by
    apply le_antisymm
    · intro f hf
      have hc : ∀ i, l i ≠ μ → b.repr f i = 0 := by
        intro i hi
        have e1 : ∑ i, b.repr f i • ((l i : ℂ) • b i) = ∑ i, b.repr f i • ((μ : ℂ) • b i) := by
          ext x
          have e2 := hf x
          conv_lhs at e2 => rw [← b.sum_repr f]
          conv_rhs at e2 => rw [← b.sum_repr f]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2 ⊢
          have e3 : ∑ y, (K x y : ℂ) * ∑ i, b.repr f i * b i y
              = ∑ i, b.repr f i * ((l i : ℂ) * b i x) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← h, Finset.mul_sum]
            exact Finset.sum_congr rfl fun y _ => by ring
          rw [← e3, e2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
        have e4 : ∑ i, (b.repr f i * ((l i : ℂ) - μ)) • b i = 0 := by
          rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at e1
          rw [← e1]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← smul_sub, ← sub_smul, smul_smul]
        have e5 := Fintype.linearIndependent_iff.1 b.linearIndependent _ e4 i
        rcases mul_eq_zero.1 e5 with e | e
        · exact e
        · exact absurd (by exact_mod_cast sub_eq_zero.1 e) hi
      rw [← b.sum_repr f]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : l i = μ
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [hc i hi, zero_smul]; exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨i, hi⟩, rfl⟩ x
      rw [h i x, hi]
  have h2 : finrank ℂ E = Nat.card {i // l i = μ} := by
    rw [h1, finrank_span_eq_card, Nat.card_eq_fintype_card]
    exact b.linearIndependent.comp _ Subtype.val_injective
  let e : E ≃ₗ[ℝ] eigSpace K μ × eigSpace K μ :=
    { toFun := fun f => (⟨WithLp.toLp 2 fun x => (f.1 x).re, by
          rw [mem_eigSpace]; intro x
          have := congrArg Complex.re ((hE _).1 f.2 x)
          simpa using this⟩, ⟨WithLp.toLp 2 fun x => (f.1 x).im, by
          rw [mem_eigSpace]; intro x
          have := congrArg Complex.im ((hE _).1 f.2 x)
          simpa using this⟩)
      invFun := fun p => ⟨fun x => (p.1.1 x : ℂ) + (p.2.1 x : ℂ) * Complex.I, by
          rw [hE]; intro x
          have e1 := mem_eigSpace.1 p.1.2 x
          have e2 := mem_eigSpace.1 p.2.2 x
          rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← e1, ← e2]
          push_cast
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => by ring⟩
      left_inv := fun f => by ext x; simp
      right_inv := fun p => by ext x <;> simp
      map_add' := fun f g => by ext x <;> simp
      map_smul' := fun c f => by ext x <;> simp }
  have h3 := e.finrank_eq
  rw [finrank_real_of_complex, Module.finrank_prod, h2] at h3
  change 2 * _ = mult K μ + mult K μ at h3
  omega

private theorem spectrum_eq_range_of_basis {ι : Type*} [Fintype ι] {K : Matrix X X ℝ}
    (b : Basis ι ℂ (X → ℂ)) (l : ι → ℝ)
    (h : ∀ i x, ∑ y, (K x y : ℂ) * b i y = (l i : ℂ) * b i x) :
    spectrum ℝ K = Set.range l := by
  ext μ
  rw [mem_spectrum_iff_mult, mult_eq_card_of_basis b l h, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, -⟩; exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩; exact ⟨⟨i, hi⟩, inferInstance⟩

end Eigenbasis

section Cayley

variable {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C]

/-- The translation-invariant matrix `K(x,y) = k (y - x)` on a finite abelian group. -/
def translationMatrix (k : C → ℝ) : Matrix C C ℝ := Matrix.of fun x y => k (y - x)

/-- The (real) Fourier transform `ψ ↦ ∑ k(z) ψ(z)` of an even function `k`. -/
noncomputable def fourierR (k : C → ℝ) (ψ : AddChar C ℂ) : ℝ := (∑ z, (k z : ℂ) * ψ z).re

omit [Fintype C] [DecidableEq C] in
private theorem translationMatrix_isSymm {k : C → ℝ} (hk : ∀ z, k (-z) = k z) :
    (translationMatrix k).IsSymm := by
  ext x y
  simp only [translationMatrix, Matrix.transpose_apply, Matrix.of_apply]
  rw [← hk, neg_sub]

omit [Fintype C] [DecidableEq C] in
private theorem translationMatrix_inv (k : C → ℝ) (g x y : C) :
    translationMatrix k (g +ᵥ x) (g +ᵥ y) = translationMatrix k x y := by
  simp [translationMatrix]

omit [DecidableEq C] in
private theorem coe_fourierR {k : C → ℝ} (hk : ∀ z, k (-z) = k z) (ψ : AddChar C ℂ) :
    (fourierR k ψ : ℂ) = ∑ z, (k z : ℂ) * ψ z := by
  rw [fourierR, ← Complex.conj_eq_iff_re, map_sum, ← Equiv.sum_comp (Equiv.neg C)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_mul, Complex.conj_ofReal, Equiv.neg_apply, hk, ← AddChar.map_neg_eq_conj, neg_neg]

omit [DecidableEq C] in
private theorem translationMatrix_eigen {k : C → ℝ} (hk : ∀ z, k (-z) = k z) (ψ : AddChar C ℂ)
    (x : C) :
    ∑ y, (translationMatrix k x y : ℂ) * AddChar.complexBasis C ψ y
      = (fourierR k ψ : ℂ) * AddChar.complexBasis C ψ x := by
  rw [AddChar.complexBasis_apply, coe_fourierR hk, Finset.sum_mul,
    ← Equiv.sum_comp (Equiv.addRight x)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [translationMatrix, Matrix.of_apply, Equiv.coe_addRight, add_sub_cancel_right]
  rw [AddChar.map_add_eq_mul, mul_assoc]

private theorem mult_translationMatrix {k : C → ℝ} (hk : ∀ z, k (-z) = k z) (μ : ℝ) :
    mult (translationMatrix k) μ = Nat.card {ψ : AddChar C ℂ // fourierR k ψ = μ} :=
  mult_eq_card_of_basis _ _ (translationMatrix_eigen hk) μ

private theorem spectrum_translationMatrix {k : C → ℝ} (hk : ∀ z, k (-z) = k z) :
    spectrum ℝ (translationMatrix k) = Set.range (fourierR k) :=
  spectrum_eq_range_of_basis _ _ (translationMatrix_eigen hk)

private theorem visibleDim_translationMatrix {k : C → ℝ} (hk : ∀ z, k (-z) = k z) (x : C) :
    visibleDim (translationMatrix k) x = (Set.range (fourierR k)).ncard := by
  rw [visibleDim_eq_card_spectrum (G := Multiplicative C) (translationMatrix_isSymm hk)
    (fun g x y => translationMatrix_inv k g.toAdd x y), spectrum_translationMatrix hk]

/-- **Translation-invariant matrices.**  Let `k` be an even real function on a finite abelian group
`C`.  The multiplicity of `μ` as an eigenvalue of `K(x,y) = k(y - x)` is the number of characters
`ψ` of `C` with `∑ k(z) ψ(z) = μ`, and the visible dimension of every vertex is the number of values
of the Fourier transform of `k`. -/
theorem translationMatrix_spectrum {k : C → ℝ} (hk : ∀ z, k (-z) = k z) :
    (∀ μ, mult (translationMatrix k) μ = Nat.card {ψ : AddChar C ℂ // fourierR k ψ = μ}) ∧
      ∀ x, visibleDim (translationMatrix k) x = (Set.range (fourierR k)).ncard :=
  ⟨mult_translationMatrix hk, visibleDim_translationMatrix hk⟩

end Cayley

section Walsh

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-- The Walsh transform `ŵ(ξ) = ∑ₜ w(t) (-1)^{ξ(t)}` on an `F_2`-vector space. -/
noncomputable def walsh (w : V → ℝ) (ξ : Dual (ZMod 2) V) : ℝ :=
  ∑ t, w t * (-1 : ℝ) ^ (ξ t).val

/-- The matrix `K(x,y) = w(x + y)` on an `F_2`-vector space. -/
def xorMatrix (w : V → ℝ) : Matrix V V ℝ := Matrix.of fun x y => w (x + y)

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem val_one2 : (1 : ZMod 2).val = 1 := rfl

private theorem neg_one_pow_val_add {R : Type*} [Ring R] (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [val_one2, h]

private theorem finite_dual : Finite (Dual (ZMod 2) V) :=
  Finite.of_injective (fun ξ => (ξ : V → ZMod 2)) DFunLike.coe_injective

omit [Fintype V] in
private theorem xorMatrix_eq_translationMatrix (w : V → ℝ) : xorMatrix w = translationMatrix w := by
  ext x y
  simp only [xorMatrix, translationMatrix, Matrix.of_apply, sub_eq_add_neg,
    ZModModule.neg_eq_self]
  rw [add_comm]

private theorem card_eq_two_pow : Fintype.card V = 2 ^ finrank (ZMod 2) V := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]

private theorem card_dual_eq : Nat.card (Dual (ZMod 2) V) = Fintype.card V := by
  classical
  have := finite_dual (V := V)
  have : Fintype (Dual (ZMod 2) V) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, card_eq_two_pow, card_eq_two_pow, Subspace.dual_finrank_eq]

/-- The complex character `t ↦ (-1)^{ξ(t)}`. -/
private noncomputable def signAddChar (ξ : Dual (ZMod 2) V) : AddChar V ℂ where
  toFun t := (-1) ^ (ξ t).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [map_add, neg_one_pow_val_add]

private theorem signAddChar_bijective : Function.Bijective (signAddChar (V := V)) := by
  classical
  have := finite_dual (V := V)
  have : Fintype (Dual (ZMod 2) V) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro ξ η h
    ext t
    have h1 : ((-1 : ℂ)) ^ (ξ t).val = (-1) ^ (η t).val := DFunLike.congr_fun h t
    rcases zmod2_cases (ξ t) with a | a <;> rcases zmod2_cases (η t) with b | b <;>
      rw [a, b] at h1 ⊢ <;> norm_num [val_one2] at h1
  · have := AddChar.card_eq (α := V)
    rw [← Nat.card_eq_fintype_card, card_dual_eq, ← this]

private theorem fourierR_signAddChar (w : V → ℝ) (ξ : Dual (ZMod 2) V) :
    fourierR w (signAddChar ξ) = walsh w ξ := by
  have : ∑ z, (w z : ℂ) * signAddChar ξ z = ((walsh w ξ : ℝ) : ℂ) := by
    rw [walsh]; push_cast; rfl
  rw [fourierR, this, Complex.ofReal_re]

omit [Fintype V] in
private theorem even_of_module (w : V → ℝ) (z : V) : w (-z) = w z := by rw [ZModModule.neg_eq_self]

private theorem range_fourierR (w : V → ℝ) : Set.range (fourierR w) = Set.range (walsh w) := by
  have : walsh w = fourierR w ∘ signAddChar := funext fun ξ => (fourierR_signAddChar w ξ).symm
  rw [this, signAddChar_bijective.surjective.range_comp]

variable [DecidableEq V]

/-- The multiplicity of `μ` for `K(x,y) = w(x+y)` is the number of `ξ` with `ŵ(ξ) = μ`. -/
private theorem mult_xorMatrix (w : V → ℝ) (μ : ℝ) :
    mult (xorMatrix w) μ = Nat.card {ξ // walsh w ξ = μ} := by
  rw [xorMatrix_eq_translationMatrix, mult_translationMatrix (even_of_module w)]
  refine (Nat.card_congr ((Equiv.ofBijective _ signAddChar_bijective).subtypeEquiv fun ξ
      => ?_)).symm
  rw [Equiv.ofBijective_apply, fourierR_signAddChar]

/-- **Matrices `K(x,y) = w(x + y)`** on a finite `F_2`-vector space.  The multiplicity of `μ` is the
number of linear forms `ξ` with `ŵ(ξ) = μ`, the visible dimension of every vertex is the number of
values of the Walsh transform `ŵ`, and a vertex sees all dimensions if and only if `ŵ` is
injective. -/
theorem xorMatrix_spectrum (w : V → ℝ) :
    (∀ μ, mult (xorMatrix w) μ = Nat.card {ξ // walsh w ξ = μ}) ∧
      ∀ x, visibleDim (xorMatrix w) x = (Set.range (walsh w)).ncard ∧
        (visibleDim (xorMatrix w) x = Fintype.card V ↔ Function.Injective (walsh w)) := by
  classical
  have := finite_dual (V := V)
  have h : ∀ x, visibleDim (xorMatrix w) x = (Set.range (walsh w)).ncard := fun x => by
    rw [xorMatrix_eq_translationMatrix, visibleDim_translationMatrix (even_of_module w),
      range_fourierR]
  refine ⟨mult_xorMatrix w, fun x => ⟨h x, ?_⟩⟩
  rw [h x, ← card_dual_eq, ← Set.image_univ, ← Set.ncard_univ, Set.ncard_image_iff Set.finite_univ,
    Set.injOn_univ]

omit [DecidableEq V] in
/-- **The support spans.**  If the Walsh transform of `w` takes the value `ŵ(0)` at no other linear
form, in particular if it is injective, the vectors `t ≠ 0` with `w(t) ≠ 0` span the space. -/
theorem span_support_eq_top {w : V → ℝ} (h : ∀ ξ ≠ 0, walsh w ξ ≠ walsh w 0) :
    Submodule.span (ZMod 2) {t | t ≠ 0 ∧ w t ≠ 0} = ⊤ := by
  by_contra hne
  obtain ⟨ξ, hξ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  apply h ξ hξ
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t = 0
  · simp [ht]
  by_cases hw : w t = 0
  · simp [hw]
  · have : ξ t = 0 := hle (Submodule.subset_span ⟨ht, hw⟩)
    simp [this]

omit [DecidableEq V] in
private theorem walsh_eq_of_support_basis {ι : Type*} [Fintype ι] (b : Basis ι (ZMod 2) V)
    {w : V → ℝ}
    (hw : ∀ t, t ≠ 0 → t ∉ Set.range b → w t = 0) (ξ : Dual (ZMod 2) V) :
    walsh w ξ = w 0 + ∑ i, w (b i) * (-1 : ℝ) ^ (ξ (b i)).val := by
  classical
  have h0 : (0 : V) ∉ Finset.univ.image b := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i => b.ne_zero i
  have h1 : walsh w ξ = ∑ t ∈ insert 0 (Finset.univ.image b), w t * (-1 : ℝ) ^ (ξ t).val := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_).symm
    simp only [Finset.mem_insert, not_or] at ht
    rw [hw t ht.1 (by simpa using ht.2), zero_mul]
  rw [h1, Finset.sum_insert h0, Finset.sum_image b.injective.injOn]
  simp

omit [DecidableEq V] in
/-- **Weights on a basis**: if the off-diagonal support lies in a basis, the transform is injective
iff the weights satisfy no nontrivial relation with coefficients in `{-1,0,1}`. -/
theorem walsh_injective_iff_of_support_basis {ι : Type*} [Fintype ι] (b : Basis ι (ZMod 2) V)
    {w : V → ℝ} (hw : ∀ t, t ≠ 0 → t ∉ Set.range b → w t = 0) :
    Function.Injective (walsh w) ↔
      ∀ e : ι → ℤ, (∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1) → ∑ i, e i * w (b i) = 0 → e = 0 := by
  classical
  constructor
  · intro hinj e he hs
    let ξ : Dual (ZMod 2) V := b.constr (ZMod 2) fun i => if e i = -1 then 1 else 0
    let η : Dual (ZMod 2) V := b.constr (ZMod 2) fun i => if e i = 1 then 1 else 0
    have h1 : walsh w ξ = walsh w η := by
      rw [walsh_eq_of_support_basis b hw, walsh_eq_of_support_basis b hw, add_right_inj,
        ← sub_eq_zero, ← Finset.sum_sub_distrib]
      calc _ = ∑ i, 2 * (e i * w (b i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [ξ, η, Basis.constr_basis]
            rcases he i with h | h | h <;> rw [h] <;> norm_num [val_one2] <;> try ring
        _ = 0 := by rw [← Finset.mul_sum, hs, mul_zero]
    have h2 := hinj h1
    funext i
    have h3 := LinearMap.congr_fun h2 (b i)
    simp only [ξ, η, Basis.constr_basis] at h3
    rcases he i with h | h | h
    · rw [h] at h3; norm_num at h3
    · rw [h]; rfl
    · rw [h] at h3; norm_num at h3
  · intro h ξ η hξη
    rw [walsh_eq_of_support_basis b hw, walsh_eq_of_support_basis b hw, add_right_inj] at hξη
    let z : ZMod 2 → ℤ := fun a => if a = 0 then 0 else 1
    let e : ι → ℤ := fun i => z (ξ (b i)) - z (η (b i))
    have he : ∀ i, (e i = -1 ∨ e i = 0 ∨ e i = 1) := by
      intro i
      rcases zmod2_cases (ξ (b i)) with a | a <;> rcases zmod2_cases (η (b i)) with c | c <;>
        simp [e, z, a, c]
    have hs : ∑ i, (e i : ℝ) * w (b i) = 0 := by
      have : ∑ i, (-2 : ℝ) * (e i * w (b i)) = 0 := by
        rw [← sub_eq_zero.2 hξη, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases zmod2_cases (ξ (b i)) with a | a <;> rcases zmod2_cases (η (b i)) with c | c <;>
          simp [e, z, a, c, val_one2] <;> ring
      rw [← Finset.mul_sum] at this
      simpa using this
    have h0 := h e he hs
    refine b.ext fun i => ?_
    have h1 := congrFun h0 i
    rcases zmod2_cases (ξ (b i)) with a | a <;> rcases zmod2_cases (η (b i)) with c | c <;>
      simp [e, z, a, c] at h1 ⊢

end Walsh

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices
