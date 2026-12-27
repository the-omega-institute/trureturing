/- GID: D5/S3/Algebra/PlaneClosedLie/CompactForm
   generality: G
   mirror-B: D5/B/S3/Algebra/PlaneClosedLie/CompactForm
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Lie.Classical]
   utility: none
   digest: With an invariant inner product, plane-closed Lie algebras are abelian or su(2). -/
import D5.S3.Algebra.PlaneClosedLie.Classification
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Compact plane-closed Lie algebras

* `threeDimensionalSimple_real`: over the reals the three-dimensional algebras of the classification
  are `su(2)` and `sl(2, ℝ)`, and the signs of the two structure constants decide which.
* `strict_planeClosed_iff_su2`: if `dim ≥ 2`, then `X, Y, [X, Y]` are always independent and span a
  subalgebra, for independent `X, Y`, exactly when the algebra is `su(2)`.
* `su2_of_one_direction`: with an invariant inner product, one noncentral `X` with
  `[X, [X, Y]] ∈ span {X, Y, [X, Y]}` for all `Y` forces `su(2)`.
* `planeClosed_iff_of_posDef`: with an invariant inner product, plane-closed means abelian or
  `su(2)`.

No bound on the dimension is assumed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Algebra.PlaneClosedLie.CompactForm

open Module Submodule Matrix
open D5.S3.Algebra.PlaneClosedLie.QuadraticDirection
open D5.S3.Algebra.PlaneClosedLie.Classification

section Decomposition

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

private theorem exists_decomposition {t : L} {V : Submodule K L} (h : IsCompl (K ∙ t) V) (X : L) :
    ∃ (a : K) (u : L), u ∈ V ∧ X = a • t + u := by
  have hX : X ∈ (K ∙ t) ⊔ V := by rw [h.sup_eq_top]; trivial
  obtain ⟨x, hx, u, hu, e⟩ := mem_sup.mp hX
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hx
  exact ⟨a, u, hu, by rw [ha, e]⟩

end Decomposition

section Real

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `su(2)`: the trace-zero skew-Hermitian complex `2 × 2` matrices, a real Lie algebra. -/
def su2 : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {A | Aᴴ = -A ∧ A.trace = 0}
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_add, hA.1, hB.1, neg_add]
    · rw [trace_add, hA.2, hB.2, add_zero]
  zero_mem' := by simp
  smul_mem' c A hA := by
    refine ⟨?_, ?_⟩
    · rw [conjTranspose_smul, hA.1, star_trivial, smul_neg]
    · rw [trace_smul, hA.2, smul_zero]
  lie_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.1, hB.1]
      noncomm_ring
    · exact LieAlgebra.matrix_trace_commutator_zero _ _ _ _

private theorem mem_su2 {A : Matrix (Fin 2) (Fin 2) ℂ} : A ∈ su2 ↔ Aᴴ = -A ∧ A.trace = 0 := Iff.rfl

/-- Two Lie algebras with bases that have the same structure constants are isomorphic. -/
private noncomputable def lieEquivOfBasis {R ι L₁ L₂ : Type*} [Field R] [LieRing L₁]
    [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂] (b₁ : Basis ι R L₁) (b₂ : Basis ι R L₂)
    (h : ∀ i j, b₁.equiv b₂ (Equiv.refl ι) ⁅b₁ i, b₁ j⁆ = ⁅b₂ i, b₂ j⁆) : L₁ ≃ₗ⁅R⁆ L₂ :=
  { b₁.equiv b₂ (Equiv.refl ι) with
    map_lie' := by
      intro x y
      let F : L₁ →ₗ[R] L₂ := (b₁.equiv b₂ (Equiv.refl ι) : L₁ →ₗ[R] L₂)
      have e : ((LieAlgebra.ad R L₁ : L₁ →ₗ[R] Module.End R L₁)).compr₂ F =
          ((LieAlgebra.ad R L₂ : L₂ →ₗ[R] Module.End R L₂)).compl₁₂ F F := by
        refine LinearMap.ext_basis b₁ b₁ fun i j => ?_
        have h1 : F (b₁ i) = b₂ i := by simp [F]
        have h2 : F (b₁ j) = b₂ j := by simp [F]
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, h1, h2]
        exact h i j
      exact congrArg (fun f => f x y) e }

/-- The structure constants of a three-dimensional algebra determine it. -/
private theorem nonempty_lieEquiv_of_structure {L₁ L₂ : Type*} [LieRing L₁]
    [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂] (b : Basis (Fin 3) ℝ L₁)
    (c : Basis (Fin 3) ℝ L₂) {α β : ℝ}
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = α • b 0) (h20 : ⁅b 2, b 0⁆ = β • b 1)
    (k01 : ⁅c 0, c 1⁆ = c 2) (k12 : ⁅c 1, c 2⁆ = α • c 0) (k20 : ⁅c 2, c 0⁆ = β • c 1) :
    Nonempty (L₁ ≃ₗ⁅ℝ⁆ L₂) := by
  refine ⟨lieEquivOfBasis b c ?_⟩
  have h10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew, h01]
  have h21 : ⁅b 2, b 1⁆ = -(α • b 0) := by rw [← lie_skew, h12]
  have h02 : ⁅b 0, b 2⁆ = -(β • b 1) := by rw [← lie_skew, h20]
  have k10 : ⁅c 1, c 0⁆ = -c 2 := by rw [← lie_skew, k01]
  have k21 : ⁅c 2, c 1⁆ = -(α • c 0) := by rw [← lie_skew, k12]
  have k02 : ⁅c 0, c 2⁆ = -(β • c 1) := by rw [← lie_skew, k20]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h12, h20, h10, h21, h02, k01, k12, k20, k10, k21, k02]

/-- Coordinates on `su(2)` with structure constants `t²`, `s²`. -/
private noncomputable def su2Coord (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    su2 ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![2 * (A.1 0 0).im / s, 2 * (A.1 0 1).re / t, 2 * (A.1 0 1).im / (s * t)]
  map_add' A B := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by
    ext i; fin_cases i <;> simp <;> ring
  invFun v := ⟨!![⟨0, s * v 0 / 2⟩, ⟨t * v 1 / 2, s * t * v 2 / 2⟩;
      ⟨-(t * v 1 / 2), s * t * v 2 / 2⟩, ⟨0, -(s * v 0 / 2)⟩], by
    refine mem_su2.mpr ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, Complex.ext_iff]
    · simp [trace_fin_two, Complex.ext_iff]⟩
  left_inv A := by
    obtain ⟨A, hA⟩ := A
    obtain ⟨h1, h2⟩ := mem_su2.mp hA
    have e00 : star (A 0 0) = -A 0 0 := congrFun (congrFun h1 0) 0
    have e01 : star (A 1 0) = -A 0 1 := congrFun (congrFun h1 0) 1
    simp only [Complex.ext_iff, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.neg_re, Complex.neg_im] at e00 e01
    simp only [trace_fin_two, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.zero_re,
      Complex.zero_im] at h2
    ext i j
    fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
      simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val, cons_val_fin_one] <;>
      (try field_simp) <;> linarith [e00.1, e00.2, e01.1, e01.2, h2.1, h2.2]
  right_inv v := by
    ext i; fin_cases i <;> simp <;> field_simp

/-- The basis of `su(2)` with these coordinates. -/
private noncomputable def su2Basis (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    Basis (Fin 3) ℝ su2 := Basis.ofEquivFun (su2Coord s t hs ht)

private theorem su2Basis_structure (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    ⁅su2Basis s t hs ht 0, su2Basis s t hs ht 1⁆ = su2Basis s t hs ht 2 ∧
    ⁅su2Basis s t hs ht 1, su2Basis s t hs ht 2⁆ = t ^ 2 • su2Basis s t hs ht 0 ∧
    ⁅su2Basis s t hs ht 2, su2Basis s t hs ht 0⁆ = s ^ 2 • su2Basis s t hs ht 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [su2Basis, Basis.coe_ofEquivFun, LieSubalgebra.coe_bracket, Ring.lie_def,
      su2Coord, LinearEquiv.coe_symm_mk', SetLike.val_smul]
    fin_cases i <;> fin_cases j <;> refine Complex.ext ?_ ?_ <;>
      simp [pow_two] <;> ring

/-- Coordinates on `sl(2, ℝ)` with structure constants `-4 d²`, `-4 y`. -/
private noncomputable def sl2Coord (d y : ℝ) (hd : d ≠ 0) (hy : y ≠ 0) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun A := ![(A.1 0 1 + A.1 1 0 / y) / 2, A.1 0 0 / d, (A.1 1 0 / y - A.1 0 1) / (4 * d)]
  map_add' A B := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c A := by
    ext i; fin_cases i <;> simp <;> ring
  invFun v := ⟨!![d * v 1, v 0 - 2 * d * v 2; y * (v 0 + 2 * d * v 2), -(d * v 1)], by
    change Matrix.trace (!![d * v 1, v 0 - 2 * d * v 2; y * (v 0 + 2 * d * v 2), -(d * v 1)] :
      Matrix (Fin 2) (Fin 2) ℝ) = 0
    simp [trace_fin_two]⟩
  left_inv A := by
    obtain ⟨A, hA⟩ := A
    have h2 : Matrix.trace A = 0 := hA
    rw [trace_fin_two] at h2
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> linarith
  right_inv v := by
    ext i; fin_cases i <;> simp <;> field_simp <;> ring

/-- The basis of `sl(2, ℝ)` with these coordinates. -/
private noncomputable def sl2Basis (d y : ℝ) (hd : d ≠ 0) (hy : y ≠ 0) :
    Basis (Fin 3) ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  Basis.ofEquivFun (sl2Coord d y hd hy)

private theorem sl2Basis_structure (d y : ℝ) (hd : d ≠ 0) (hy : y ≠ 0) :
    ⁅sl2Basis d y hd hy 0, sl2Basis d y hd hy 1⁆ = sl2Basis d y hd hy 2 ∧
    ⁅sl2Basis d y hd hy 1, sl2Basis d y hd hy 2⁆ = (-4 * d ^ 2) • sl2Basis d y hd hy 0 ∧
    ⁅sl2Basis d y hd hy 2, sl2Basis d y hd hy 0⁆ = (-4 * y) • sl2Basis d y hd hy 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    simp only [sl2Basis, Basis.coe_ofEquivFun, LieSubalgebra.coe_bracket, Ring.lie_def,
      sl2Coord, LinearEquiv.coe_symm_mk', SetLike.val_smul]
    fin_cases i <;> fin_cases j <;>
      simp <;> ring

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

private theorem su2_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (b : Basis (Fin 3) ℝ 𝔤)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = α • b 0) (h20 : ⁅b 2, b 0⁆ = β • b 1) :
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) := by
  have hs := (Real.sqrt_pos.mpr hβ).ne'
  have ht := (Real.sqrt_pos.mpr hα).ne'
  obtain ⟨k01, k12, k20⟩ := su2Basis_structure _ _ hs ht
  rw [Real.sq_sqrt hα.le] at k12
  rw [Real.sq_sqrt hβ.le] at k20
  exact nonempty_lieEquiv_of_structure b _ h01 h12 h20 k01 k12 k20

private theorem sl2_of_neg {α β : ℝ} (hα : α < 0) (hβ : β ≠ 0) (b : Basis (Fin 3) ℝ 𝔤)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = α • b 0) (h20 : ⁅b 2, b 0⁆ = β • b 1) :
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  have h4 : 0 < -α / 4 := by linarith
  have hd := (Real.sqrt_pos.mpr h4).ne'
  have hy : -β / 4 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hβ) (by norm_num)
  obtain ⟨k01, k12, k20⟩ := sl2Basis_structure _ _ hd hy
  rw [Real.sq_sqrt h4.le, show -4 * (-α / 4) = α by ring] at k12
  rw [show -4 * (-β / 4) = β by ring] at k20
  exact nonempty_lieEquiv_of_structure b _ h01 h12 h20 k01 k12 k20

private theorem su2_or_sl2 {α β : ℝ} (h : IsThreeDimensionalSimple ℝ 𝔤 α β) :
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) ∨ Nonempty (𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) := by
  obtain ⟨hα, hβ, b, h01, h12, h20⟩ := h
  rcases lt_or_gt_of_ne hα with hα' | hα'
  · exact Or.inr (sl2_of_neg hα' hβ b h01 h12 h20)
  rcases lt_or_gt_of_ne hβ with hβ' | hβ'
  · right
    -- rotate the basis: `b₁, b₂, α b₀`
    let u : Fin 3 → ℝˣ := ![1, 1, Units.mk0 α hα]
    let c : Basis (Fin 3) ℝ 𝔤 := (b.reindex (Equiv.addRight (2 : Fin 3))).unitsSMul u
    have c0 : c 0 = b 1 := by
      simp [c, u, Basis.unitsSMul_apply]; rfl
    have c1 : c 1 = b 2 := by
      simp [c, u, Basis.unitsSMul_apply]; rfl
    have c2 : c 2 = α • b 0 := by
      simp [c, u, Basis.unitsSMul_apply, Units.smul_def]
    refine sl2_of_neg (α := α * β) (β := α) (mul_neg_of_pos_of_neg hα' hβ') hα c ?_ ?_ ?_
    · rw [c0, c1, c2, h12]
    · rw [c0, c1, c2, lie_smul, h20, smul_smul]
    · rw [c0, c1, c2, smul_lie, h01]
  · exact Or.inl (su2_of_pos hα' hβ' b h01 h12 h20)

private theorem basis_of_lieEquiv {L₂ : Type*} [LieRing L₂] [LieAlgebra ℝ L₂] (e : 𝔤 ≃ₗ⁅ℝ⁆ L₂)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (c : Basis (Fin 3) ℝ L₂)
    (k01 : ⁅c 0, c 1⁆ = c 2) (k12 : ⁅c 1, c 2⁆ = α • c 0) (k20 : ⁅c 2, c 0⁆ = β • c 1) :
    IsThreeDimensionalSimple ℝ 𝔤 α β := by
  have h : ∀ i, (c.map e.symm.toLinearEquiv) i = e.symm (c i) := fun i => rfl
  refine ⟨hα, hβ, c.map e.symm.toLinearEquiv, ?_, ?_, ?_⟩ <;>
    rw [h, h, h, ← LieEquiv.map_lie]
  · rw [k01]
  · rw [k12, map_smul]
  · rw [k20, map_smul]

private theorem isThreeDimensionalSimple_of_su2 (e : 𝔤 ≃ₗ⁅ℝ⁆ su2) :
    IsThreeDimensionalSimple ℝ 𝔤 1 1 := by
  obtain ⟨k01, k12, k20⟩ := su2Basis_structure 1 1 one_ne_zero one_ne_zero
  rw [one_pow] at k12 k20
  exact basis_of_lieEquiv e one_ne_zero one_ne_zero _ k01 k12 k20

private theorem structure_of_sl2 (e : 𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    IsThreeDimensionalSimple ℝ 𝔤 (-1) (-1) := by
  obtain ⟨k01, k12, k20⟩ := sl2Basis_structure (1 / 2) (1 / 4) (by norm_num) (by norm_num)
  rw [show (-4 : ℝ) * (1 / 2) ^ 2 = -1 by norm_num] at k12
  rw [show (-4 : ℝ) * (1 / 4) = -1 by norm_num] at k20
  exact basis_of_lieEquiv e (by norm_num) (by norm_num) _ k01 k12 k20

private theorem basis_pair_independent (b : Basis (Fin 3) ℝ 𝔤) (l : ℝ) :
    LinearIndependent ℝ ![b 1, b 2 + l • b 0] ∧ LinearIndependent ℝ ![b 0, b 2 + l • b 1] := by
  constructor
  · rw [LinearIndependent.pair_iff' (b.ne_zero 1)]
    intro a ha
    have := congrArg (fun U => b.repr U 2) ha
    simp at this
  · rw [LinearIndependent.pair_iff' (b.ne_zero 0)]
    intro a ha
    have := congrArg (fun U => b.repr U 2) ha
    simp at this

/-- Real eigenvectors of `ad X` with eigenvalue `≠ 0` are excluded by the strict closure. -/
private theorem pos_of_no_eigenvector {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (b : Basis (Fin 3) ℝ 𝔤)
    (h01 : ⁅b 0, b 1⁆ = b 2) (h12 : ⁅b 1, b 2⁆ = α • b 0) (h20 : ⁅b 2, b 0⁆ = β • b 1)
    (hne : ∀ {X Y : 𝔤}, LinearIndependent ℝ ![X, Y] → ∀ c : ℝ, ⁅X, Y⁆ ≠ c • Y) :
    0 < α ∧ 0 < β := by
  constructor
  · by_contra hneg
    have hneg' : α < 0 := lt_of_le_of_ne (not_lt.mp hneg) hα
    refine hne (basis_pair_independent b (-√(-α))).1 (√(-α)) ?_
    have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ -α by linarith)
    have h10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew, h01]
    rw [lie_add, lie_smul, h12, h10, smul_add, smul_smul, mul_neg, hsq]
    module
  · by_contra hneg
    have hneg' : β < 0 := lt_of_le_of_ne (not_lt.mp hneg) hβ
    refine hne (basis_pair_independent b √(-β)).2 (√(-β)) ?_
    have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ -β by linarith)
    have h02 : ⁅b 0, b 2⁆ = -(β • b 1) := by rw [← lie_skew, h20]
    rw [lie_add, lie_smul, h01, h02, smul_add, smul_smul, hsq]
    module

private theorem planeClosed_of_strict
    (h : ∀ X Y : 𝔤, LinearIndependent ℝ ![X, Y] →
      ∃ S : LieSubalgebra ℝ 𝔤, S.toSubmodule = span ℝ {X, Y, ⁅X, Y⁆}) : PlaneClosed ℝ 𝔤 := by
  intro X Y
  by_cases hXY : LinearIndependent ℝ ![X, Y]
  · exact h X Y hXY
  by_cases hX : X = 0
  · refine ⟨LieSubalgebra.lieSpan ℝ 𝔤 {Y}, ?_⟩
    have e := LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero (R := ℝ) (s := {Y})
      (by simp)
    rw [e, hX, zero_lie, span_insert_zero, Set.pair_comm, span_insert_zero]
  · rw [LinearIndependent.pair_iff' hX] at hXY
    push Not at hXY
    obtain ⟨a, rfl⟩ := hXY
    refine ⟨LieSubalgebra.lieSpan ℝ 𝔤 {X}, ?_⟩
    have e := LieSubalgebra.coe_lieSpan_eq_span_of_forall_lie_eq_zero (R := ℝ) (s := {X})
      (by simp)
    rw [e, lie_smul, lie_self, smul_zero]
    refine le_antisymm (span_mono (by simp)) (span_le.mpr ?_)
    intro Z hZ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl | rfl
    · exact mem_span_singleton_self _
    · exact smul_mem _ _ (mem_span_singleton_self _)
    · exact zero_mem _

/-- In `su(2)` the bracket of two independent elements is independent of both. -/
private theorem independent_lie_of_su2 (e : 𝔤 ≃ₗ⁅ℝ⁆ su2) {X Y : 𝔤}
    (hXY : LinearIndependent ℝ ![X, Y]) : LinearIndependent ℝ ![X, Y, ⁅X, Y⁆] := by
  obtain ⟨-, -, b, h01, h12, h20⟩ := isThreeDimensionalSimple_of_su2 e
  rw [one_smul] at h12 h20
  have h10 : ⁅b 1, b 0⁆ = -b 2 := by rw [← lie_skew, h01]
  have h21 : ⁅b 2, b 1⁆ = -b 0 := by rw [← lie_skew, h12]
  have h02 : ⁅b 0, b 2⁆ = -b 1 := by rw [← lie_skew, h20]
  have hbr : ∀ X Y : 𝔤, b.equivFun ⁅X, Y⁆ = crossProduct (b.equivFun X) (b.equivFun Y) := by
    intro X Y
    conv_lhs => rw [← b.sum_equivFun X, ← b.sum_equivFun Y]
    simp only [Fin.sum_univ_three, add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h12, h20,
      h10, h21, h02, map_add, map_smul, map_neg, map_zero]
    ext i
    fin_cases i <;> simp [cross_apply] <;> ring
  set x := b.equivFun X
  set y := b.equivFun Y
  have hxy : LinearIndependent ℝ ![x, y] := by
    have := hXY.map' (b.equivFun : 𝔤 →ₗ[ℝ] Fin 3 → ℝ) (LinearEquiv.ker _)
    convert this using 1
    ext i j; fin_cases i <;> rfl
  have hcr := crossProduct_ne_zero_iff_linearIndependent.mpr hxy
  rw [Fintype.linearIndependent_iff] at hXY ⊢
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have h1 := congrArg b.equivFun hg
  rw [map_add, map_add, map_smul, map_smul, map_smul, hbr, map_zero] at h1
  change g 0 • x + g 1 • y + g 2 • crossProduct x y = 0 at h1
  have h2 := congrArg (fun v => crossProduct x y ⬝ᵥ v) h1
  simp only [dotProduct_add, dotProduct_smul, dotProduct_zero] at h2
  rw [dotProduct_comm _ x, dotProduct_comm _ y, dot_self_cross, dot_cross_self, smul_zero,
    smul_zero, zero_add, zero_add, smul_eq_mul] at h2
  have hg2 : g 2 = 0 := (mul_eq_zero.mp h2).resolve_right
    fun h0 => hcr (dotProduct_self_eq_zero.mp h0)
  rw [hg2, zero_smul, add_zero] at hg
  have h3 := hXY ![g 0, g 1] (by simpa [Fin.sum_univ_two] using hg)
  have h30 : g 0 = 0 := h3 0
  have h31 : g 1 = 0 := h3 1
  intro i
  fin_cases i <;> assumption

/-- An algebra in which the bracket of independent elements is independent of both has no real
eigenvector of `ad X` other than multiples of `X`. -/
private theorem lie_ne_smul {X Y : 𝔤} (h : LinearIndependent ℝ ![X, Y, ⁅X, Y⁆]) (c : ℝ) :
    ⁅X, Y⁆ ≠ c • Y := by
  intro hc
  rw [Fintype.linearIndependent_iff] at h
  have h2 := h ![0, -c, 1] (by simp [Fin.sum_univ_three, hc]) 2
  simp at h2

/-- **The real three-dimensional algebras.** `su(2)` is the algebra with structure constants
`α = β = 1` and `sl(2, ℝ)` the one with `α = β = -1`. For arbitrary nonzero `α, β` the algebra
`[b₀, b₁] = b₂`, `[b₁, b₂] = α b₀`, `[b₂, b₀] = β b₁` is `su(2)` if both constants are positive and
`sl(2, ℝ)` otherwise, and never both. -/
theorem threeDimensionalSimple_real :
    (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) ↔ IsThreeDimensionalSimple ℝ 𝔤 1 1) ∧
    (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↔
      IsThreeDimensionalSimple ℝ 𝔤 (-1) (-1)) ∧
    ∀ α β : ℝ, IsThreeDimensionalSimple ℝ 𝔤 α β →
      (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) ↔ 0 < α ∧ 0 < β) ∧
      (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↔ ¬ (0 < α ∧ 0 < β)) := by
  have hpos : ∀ α β : ℝ, IsThreeDimensionalSimple ℝ 𝔤 α β →
      (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) ↔ 0 < α ∧ 0 < β) := by
    rintro α β ⟨hα, hβ, b, h01, h12, h20⟩
    refine ⟨fun ⟨e⟩ => ?_, fun h => su2_of_pos h.1 h.2 b h01 h12 h20⟩
    exact pos_of_no_eigenvector hα hβ b h01 h12 h20 fun hXY =>
      lie_ne_smul (independent_lie_of_su2 e hXY)
  have hneg : ∀ α β : ℝ, IsThreeDimensionalSimple ℝ 𝔤 α β →
      (Nonempty (𝔤 ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↔ ¬ (0 < α ∧ 0 < β)) := by
    intro α β h
    refine ⟨fun ⟨e⟩ h' => ?_, fun h' => (su2_or_sl2 h).resolve_left fun h2 =>
      h' ((hpos α β h).mp h2)⟩
    have h1 := (hpos _ _ (structure_of_sl2 e)).mp ((hpos α β h).mpr h')
    linarith [h1.1]
  refine ⟨⟨fun ⟨e⟩ => isThreeDimensionalSimple_of_su2 e, fun h => (hpos 1 1 h).mpr (by norm_num)⟩,
    ⟨fun ⟨e⟩ => structure_of_sl2 e, fun h => (hneg _ _ h).mpr (by norm_num)⟩, fun α β h =>
      ⟨hpos α β h, hneg α β h⟩⟩

/-- **The strict closure characterises `su(2)`.** Let `dim 𝔤 ≥ 2`. The span of `X, Y, [X, Y]` is a
three-dimensional subalgebra for all linearly independent `X, Y` iff `𝔤 ≅ su(2)`. No form, no
compactness and no upper bound on the dimension is assumed; in dimension at most one the condition
on `X, Y` is empty. -/
theorem strict_planeClosed_iff_su2 (hdim : 2 ≤ Module.rank ℝ 𝔤) :
    (∀ X Y : 𝔤, LinearIndependent ℝ ![X, Y] → LinearIndependent ℝ ![X, Y, ⁅X, Y⁆] ∧
      ∃ S : LieSubalgebra ℝ 𝔤, S.toSubmodule = span ℝ {X, Y, ⁅X, Y⁆}) ↔
    Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) := by
  constructor
  · intro h
    have hne : ∀ {X Y : 𝔤}, LinearIndependent ℝ ![X, Y] → ∀ c : ℝ, ⁅X, Y⁆ ≠ c • Y := by
      intro X Y hXY
      exact lie_ne_smul (h X Y hXY).1
    have hsm : ∀ X : 𝔤, X ≠ 0 → ∃ Y, LinearIndependent ℝ ![X, Y] := by
      intro X hX
      by_contra hcon
      push Not at hcon
      have h1 : Module.rank ℝ 𝔤 ≤ 1 := by
        rw [rank_le_one_iff]
        refine ⟨X, fun Y => ?_⟩
        by_contra hY
        push Not at hY
        exact hcon Y ((LinearIndependent.pair_iff' hX).mpr hY)
      exact absurd (hdim.trans h1) (by norm_num)
    have hP : PlaneClosed ℝ 𝔤 := planeClosed_of_strict fun X Y hXY => (h X Y hXY).2
    obtain ⟨X₀, hX₀⟩ : ∃ X : 𝔤, X ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have : Subsingleton 𝔤 := ⟨fun a b => by rw [hcon a, hcon b]⟩
      rw [rank_subsingleton'] at hdim
      exact absurd hdim (by norm_num)
    rcases (planeClosed_iff_classification three_ne_zero).mp hP with
      h1 | ⟨t, V, p, q, h1⟩ | ⟨t, V, Z, h1⟩ | ⟨α, β, hα, hβ, b, h01, h12, h20⟩
    · -- all double brackets vanish
      obtain ⟨Y, hY⟩ := hsm X₀ hX₀
      have h2 := (h X₀ Y hY).1
      have h3 : LinearIndependent ℝ ![X₀, ⁅X₀, Y⁆] := by
        have := h2.comp ![0, 2] (by decide)
        convert this using 1
        ext i; fin_cases i <;> rfl
      exact absurd (by rw [h1, zero_smul]) (hne h3 0)
    · -- a complement that is an abelian ideal
      obtain ⟨Y, hY⟩ := hsm t h1.ne_zero
      obtain ⟨a, v, hv, rfl⟩ := exists_decomposition h1.isCompl Y
      have hv0 : v ≠ 0 := by
        rintro rfl
        rw [add_zero] at hY
        exact (LinearIndependent.pair_iff' h1.ne_zero).mp hY a rfl
      have htv : LinearIndependent ℝ ![t, v] := by
        rw [LinearIndependent.pair_iff' h1.ne_zero]
        rintro c rfl
        exact hv0 (disjoint_def.mp h1.isCompl.1 _ (smul_mem _ _ (mem_span_singleton_self t)) hv)
      have h2 : LinearIndependent ℝ ![v, ⁅t, v⁆] := by
        rw [LinearIndependent.pair_iff' hv0]
        intro c hc
        exact hne htv c hc.symm
      exact absurd (by rw [h1.abelian v hv _ (h1.stable v hv), zero_smul]) (hne h2 0)
    · -- weights one and two
      obtain ⟨Y, hY⟩ := hsm t h1.ne_zero
      obtain ⟨a, m, hm, rfl⟩ := exists_decomposition h1.isCompl Y
      obtain ⟨v, hv, z, hz, rfl⟩ := mem_sup.mp hm
      have hind : ∀ m ∈ V ⊔ Z, m ≠ 0 → LinearIndependent ℝ ![t, m] := by
        intro m hm hm0
        rw [LinearIndependent.pair_iff' h1.ne_zero]
        rintro c rfl
        exact hm0 (disjoint_def.mp h1.isCompl.1 _ (smul_mem _ _ (mem_span_singleton_self t)) hm)
      have hv0 : v = 0 := by
        by_contra hv0
        exact hne (hind v (mem_sup_left hv) hv0) 1 (by rw [h1.one v hv, one_smul])
      have hz0 : z = 0 := by
        by_contra hz0
        exact hne (hind z (mem_sup_right hz) hz0) 2 (h1.two z hz)
      rw [hv0, hz0, add_zero, add_zero] at hY
      exact absurd rfl ((LinearIndependent.pair_iff' h1.ne_zero).mp hY a)
    · -- three-dimensional: real eigenvectors are excluded
      obtain ⟨hα', hβ'⟩ := pos_of_no_eigenvector hα hβ b h01 h12 h20 hne
      exact su2_of_pos hα' hβ' b h01 h12 h20
  · rintro ⟨e⟩ X Y hXY
    exact ⟨independent_lie_of_su2 e hXY,
      (planeClosed_iff_classification three_ne_zero).mpr
        (Or.inr (Or.inr (Or.inr ⟨_, _, isThreeDimensionalSimple_of_su2 e⟩))) X Y⟩

/-- **With an invariant inner product one direction suffices.** Let `B` be positive definite and
`ad`-invariant and let a single non-central `X` satisfy `[X, [X, Y]] ∈ span {X, Y, [X, Y]}` for
all `Y`. Then `𝔤 ≅ su(2)`. The dimension is not assumed finite and symmetry of `B` is not used. -/
theorem su2_of_one_direction (B : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hinv : ∀ x y z : 𝔤, B ⁅x, y⁆ z = -B y ⁅x, z⁆) {X : 𝔤} (hX : ∃ Y : 𝔤, ⁅X, Y⁆ ≠ 0)
    (h : ∀ Y : 𝔤, ⁅X, ⁅X, Y⁆⁆ ∈ span ℝ {X, Y, ⁅X, Y⁆}) : Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) := by
  -- symmetrise the form
  obtain ⟨C, hC, hCpos, hCinv⟩ : ∃ C : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ, (∀ x y, C x y = C y x) ∧
      (∀ x, x ≠ 0 → 0 < C x x) ∧ ∀ x y z : 𝔤, C ⁅x, y⁆ z = -C y ⁅x, z⁆ := by
    refine ⟨B + B.flip, fun x y => ?_, fun x hx => ?_, fun x y z => ?_⟩
    · simp [add_comm]
    · have := hpos x hx
      simp; linarith
    · have h1 := hinv x y z
      have h2 := hinv x z y
      simp only [LinearMap.add_apply, LinearMap.flip_apply]
      linarith
  obtain ⟨Y₀, hY₀⟩ := hX
  have hX0 : X ≠ 0 := by rintro rfl; simp at hY₀
  have hXX := hCpos X hX0
  have hself : ∀ Z : 𝔤, C ⁅X, Z⁆ Z = 0 := by
    intro Z
    have := hCinv X Z Z
    rw [hC Z] at this
    linarith
  have hperp : ∀ Z : 𝔤, C ⁅X, Z⁆ X = 0 := by
    intro Z; rw [hCinv, lie_self, map_zero, neg_zero]
  obtain ⟨p, q, hpq⟩ := quadratic_mod_self_iff.mp h
  -- a vector orthogonal to `X` which does not commute with it
  obtain ⟨Y, hYX, hY⟩ : ∃ Y : 𝔤, C Y X = 0 ∧ ⁅X, Y⁆ ≠ 0 := by
    refine ⟨Y₀ - (C Y₀ X / C X X) • X, ?_, ?_⟩
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp; ring
    · rwa [lie_sub, lie_smul, lie_self, smul_zero, sub_zero]
  have hY0 : Y ≠ 0 := by rintro rfl; simp at hY
  obtain ⟨r, hr⟩ := hpq Y
  have hr0 : r = 0 := by
    have h1 := congrArg (fun U => C U X) hr
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hperp, hYX,
      smul_eq_mul, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hXX.ne'
  rw [hr0, zero_smul, add_zero] at hr
  have hp : p = 0 := by
    have h1 := congrArg (fun U => C U ⁅X, Y⁆) hr
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hself, smul_eq_mul,
      hC Y, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (hCpos _ hY).ne'
  have hq : q < 0 := by
    have h1 := congrArg (fun U => C U Y) hr
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hself, smul_eq_mul,
      mul_zero, zero_add] at h1
    rw [hCinv] at h1
    have h2 := hCpos _ hY
    have h3 := hCpos _ hY0
    by_contra hneg
    nlinarith [mul_nonneg (not_lt.mp hneg) h3.le]
  rcases shapes_of_one_direction three_ne_zero hX0 hq.ne hpq with
    ⟨V, hV⟩ | ⟨hp', -⟩ | ⟨-, b, ω, hω, hb2, h01, h12, h20⟩ | ⟨h2, -⟩
  · exfalso
    obtain ⟨a, v, hv, e⟩ := exists_decomposition hV.isCompl Y₀
    have hXv : ⁅X, v⁆ ≠ 0 := by
      rw [e, lie_add, lie_smul, lie_self, smul_zero, zero_add] at hY₀
      exact hY₀
    have h1 := hCinv v ⁅X, v⁆ X
    rw [hV.abelian v hv _ (hV.stable v hv), map_zero, LinearMap.zero_apply, ← lie_skew v X,
      map_neg, neg_neg] at h1
    exact (hCpos _ hXv).ne h1
  · exact absurd hp hp'
  · have hωpos : 0 < ω := by
      have h1 : ⁅X, b 0⁆ = b 1 := by
        rw [hb2, smul_lie] at h20
        exact smul_right_injective 𝔤 hω h20
      have h2 := hCinv (b 0) (b 1) X
      rw [h01, hb2, ← lie_skew, map_neg, neg_neg, h1, map_smul, LinearMap.smul_apply,
        smul_eq_mul] at h2
      have h3 := hCpos _ (b.ne_zero 1)
      rw [← h2] at h3
      by_contra hh
      nlinarith [mul_nonneg (neg_nonneg.mpr (not_lt.mp hh)) hXX.le]
    refine su2_of_pos ?_ hωpos b h01 h12 h20
    nlinarith [mul_pos hωpos (neg_pos.mpr hq)]
  · exact absurd h2 two_ne_zero

/-- **Compact plane-closed Lie algebras.** With a positive definite invariant form, the span of
`X, Y, [X, Y]` is a subalgebra for all `X, Y` iff the algebra is abelian or `su(2)`. The dimension
is arbitrary. -/
theorem planeClosed_iff_of_posDef (B : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (hinv : ∀ x y z : 𝔤, B ⁅x, y⁆ z = -B y ⁅x, z⁆) :
    PlaneClosed ℝ 𝔤 ↔ (∀ X Y : 𝔤, ⁅X, Y⁆ = 0) ∨ Nonempty (𝔤 ≃ₗ⁅ℝ⁆ su2) := by
  constructor
  · intro h
    by_cases hab : ∀ X Y : 𝔤, ⁅X, Y⁆ = 0
    · exact Or.inl hab
    push Not at hab
    obtain ⟨X, Y, hXY⟩ := hab
    have h2 : PlaneClosed ℝ 𝔤 ↔ ∀ X Y : 𝔤, ⁅X, ⁅X, Y⁆⁆ ∈ span ℝ {X, Y, ⁅X, Y⁆} :=
      planeClosed_tfae.1.out 1 2
    exact Or.inr (su2_of_one_direction B hpos hinv ⟨Y, hXY⟩ (h2.mp h X))
  · rintro (h | h)
    · exact (planeClosed_iff_classification three_ne_zero).mpr (Or.inl fun X Y Z => h X _)
    · exact (planeClosed_iff_classification three_ne_zero).mpr
        (Or.inr (Or.inr (Or.inr ⟨1, 1, threeDimensionalSimple_real.1.mp h⟩)))

end Real

end D5.S3.Algebra.PlaneClosedLie.CompactForm
