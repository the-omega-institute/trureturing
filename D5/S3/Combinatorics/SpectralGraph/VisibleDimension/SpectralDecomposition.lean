/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/SpectralDecomposition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The visible dimension of a vertex counts the eigenspaces that it sees. -/

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-!
# Spectral decomposition of the visible dimension

`X` is a finite set, `K` a real symmetric matrix indexed by `X`, and `Aut(K)` is the group of
permutations preserving `K`.  The visible dimension `v_x(K)` of a vertex `x` is the dimension of the
span of the vectors `K ^ j δ_x`, `j ≥ 0`.

A polynomial in `K` acts on the component of `δ_x` in an eigenspace by a scalar, and Lagrange
interpolation recovers each component, so `v_x(K)` is the number of eigenspaces on which `δ_x` has a
nonzero component.  An automorphism commutes with the orthogonal projections to the eigenspaces.  If
the automorphisms are transitive, the components of all `δ_x` in one eigenspace have the same
length, and the trace of the projection determines it.
-/

set_option autoImplicit false

open scoped Matrix InnerProductSpace
open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The coordinate vector of a vertex. -/
local notation "δ" x:max => EuclideanSpace.single x (1 : ℝ)

/-- `Aut(K)`: the permutations `g` with `K (g x) (g y) = K x y` for all `x` and `y`. -/
def autGroup (K : Matrix X X ℝ) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∀ x y, K (g x) (g y) = K x y}
  mul_mem' {a b} ha hb x y := by
    simp only [Set.mem_ofPred_eq, Equiv.Perm.mul_apply] at *
    rw [ha, hb]
  one_mem' x y := rfl
  inv_mem' {a} ha x y := by
    have := ha (a⁻¹ x) (a⁻¹ y)
    simpa using this.symm

/-- The visible dimension of `K` from the vertex `x`: the dimension of the span of all
`K ^ j δ_x`, `j ≥ 0`. -/
noncomputable def visibleDim (K : Matrix X X ℝ) (x : X) : ℕ :=
  finrank ℝ (Submodule.span ℝ (Set.range fun j : ℕ => (K ^ j) *ᵥ Pi.single x (1 : ℝ)))

/-- The eigenspace `{f | K f = μ f}` inside `ℝ^X` with its standard inner product. -/
noncomputable def eigSpace (K : Matrix X X ℝ) (μ : ℝ) : Submodule ℝ (EuclideanSpace ℝ X) :=
  End.eigenspace (Matrix.toEuclideanLin K) μ

/-- The multiplicity of `μ` as an eigenvalue of `K` (zero if `μ` is not an eigenvalue). -/
noncomputable def mult (K : Matrix X X ℝ) (μ : ℝ) : ℕ := finrank ℝ (eigSpace K μ)

private theorem mem_eigSpace {K : Matrix X X ℝ} {μ : ℝ} {f : EuclideanSpace ℝ X} :
    f ∈ eigSpace K μ ↔ ∀ x, ∑ y, K x y * f y = μ * f x := by
  rw [eigSpace, End.mem_eigenspace_iff]
  constructor
  · intro h x
    have := congrArg (fun g : EuclideanSpace ℝ X => g x) h
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct] using this
  · intro h
    ext x
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec, dotProduct] using h x

private theorem mem_spectrum_iff {K : Matrix X X ℝ} {μ : ℝ}
    : μ ∈ spectrum ℝ K ↔ eigSpace K μ ≠ ⊥ := by
  have h1 : spectrum ℝ (Matrix.toEuclideanLin K) = spectrum ℝ K := by
    exact Matrix.spectrum_toLpLin (A := K) 2
  rw [← h1, ← End.hasEigenvalue_iff_mem_spectrum]
  rfl

private theorem mem_spectrum_iff_mult {K : Matrix X X ℝ} {μ : ℝ}
    : μ ∈ spectrum ℝ K ↔ 0 < mult K μ := by
  rw [mem_spectrum_iff, mult, Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot]

private theorem finite_spectrum (K : Matrix X X ℝ) : (spectrum ℝ K).Finite :=
    Matrix.finite_real_spectrum

private theorem isSymm_toLin {K : Matrix X X ℝ} (hK : K.IsSymm) :
    (Matrix.toEuclideanLin K).IsSymmetric := by
  rw [Matrix.isSymmetric_toEuclideanLin_iff]
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Every vector is the sum of its components in the eigenspaces. -/
private theorem sum_proj {K : Matrix X X ℝ} (hK : K.IsSymm) (v : EuclideanSpace ℝ X) :
    ∑ μ ∈ (finite_spectrum K).toFinset, (eigSpace K μ).starProjection v = v := by
  classical
  have hT := isSymm_toLin hK
  have h1 : (⨆ μ, eigSpace K μ) = ⊤ := by
    have := hT.orthogonalComplement_iSup_eigenspaces_eq_bot
    rwa [Submodule.orthogonal_eq_bot_iff] at this
  have hV := (hT.orthogonalFamily_eigenspaces.comp
    (Subtype.coe_injective (p := fun μ => μ ∈ (finite_spectrum K).toFinset)))
  have h2 : (⨆ μ : {μ // μ ∈ (finite_spectrum K).toFinset}, eigSpace K μ) = ⊤ := by
    rw [eq_top_iff, ← h1]
    refine iSup_le fun μ => ?_
    by_cases h : μ ∈ (finite_spectrum K).toFinset
    · exact le_iSup (fun μ : {μ // μ ∈ (finite_spectrum K).toFinset} => eigSpace K μ) ⟨μ, h⟩
    · rw [Set.Finite.mem_toFinset, mem_spectrum_iff, not_not] at h
      rw [h]; exact bot_le
  have h3 := hV.sum_projection_of_mem_iSup v (by
    have : v ∈ (⨆ μ : {μ // μ ∈ (finite_spectrum K).toFinset}, eigSpace K μ) := by
      rw [h2]; trivial
    exact this)
  rw [← Finset.sum_coe_sort]
  exact h3

private theorem aeval_proj {K : Matrix X X ℝ} (hK : K.IsSymm) (p : Polynomial ℝ)
    (v : EuclideanSpace ℝ X) :
    Polynomial.aeval (Matrix.toEuclideanLin K) p v
      = ∑ μ ∈ (finite_spectrum K).toFinset, p.eval μ • (eigSpace K μ).starProjection v := by
  conv_lhs => rw [← sum_proj hK v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hm : (eigSpace K μ).starProjection v ∈ eigSpace K μ := Submodule.starProjection_apply_mem _ _
  by_cases h0 : (eigSpace K μ).starProjection v = 0
  · rw [h0]; simp
  · exact End.aeval_apply_of_hasEigenvector ⟨hm, h0⟩

private theorem visibleDim_eq_finrank (K : Matrix X X ℝ) (x : X) :
    visibleDim K x = finrank ℝ (Submodule.span ℝ
      (Set.range fun j : ℕ => ((Matrix.toEuclideanLin K) ^ j) (δ x))) := by
  rw [visibleDim]
  set e := (WithLp.linearEquiv 2 ℝ (X → ℝ)).symm
  rw [← LinearEquiv.finrank_map_eq e, Submodule.map_span, ← Set.range_comp]
  have : (e ∘ fun j : ℕ => (K ^ j) *ᵥ Pi.single x (1 : ℝ))
      = fun j : ℕ => ((Matrix.toEuclideanLin K) ^ j) (δ x) := by
    funext j
    rw [← Matrix.toLpLin_pow]
    rfl
  exact congrArg (fun f : ℕ → EuclideanSpace ℝ X =>
    finrank ℝ (Submodule.span ℝ (Set.range f))) this

/-- **The visible dimension counts eigenspaces.**  For a real symmetric matrix `v_x(K)` is the
number of eigenspaces on which `δ_x` has a nonzero component. -/
theorem visibleDim_eq_ncard {K : Matrix X X ℝ} (hK : K.IsSymm) (x : X) :
    visibleDim K x = {μ | (eigSpace K μ).starProjection (δ x) ≠ 0}.ncard := by
  classical
  set S : Set ℝ := {μ | (eigSpace K μ).starProjection (δ x) ≠ 0}
  set T := Matrix.toEuclideanLin K
  have hSs : S ⊆ spectrum ℝ K := by
    intro μ hμ
    rw [mem_spectrum_iff]
    intro h
    apply hμ
    have : (eigSpace K μ).starProjection (δ x) ∈ eigSpace K μ :=
      Submodule.starProjection_apply_mem _ _
    exact (Submodule.mem_bot ℝ).1 (h.le this)
  have hfin : S.Finite := (finite_spectrum K).subset hSs
  have : Fintype S := hfin.fintype
  rw [visibleDim_eq_finrank]
  have hli : LinearIndependent ℝ
      (fun μ : S => (eigSpace K (μ : ℝ)).starProjection (δ x)) :=
    End.eigenvectors_linearIndependent T S _ fun μ =>
      ⟨Submodule.starProjection_apply_mem _ _, μ.2⟩
  have hspan : Submodule.span ℝ (Set.range fun j : ℕ => (T ^ j) (δ x))
      = Submodule.span ℝ (Set.range fun μ : S => (eigSpace K (μ : ℝ)).starProjection (δ x)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h := aeval_proj hK (Polynomial.X ^ j) (δ x)
      simp only [map_pow, Polynomial.aeval_X] at h
      simp only [SetLike.mem_coe]
      rw [show (T ^ j) (δ x) = _ from h]
      refine Submodule.sum_mem _ fun μ _ => Submodule.smul_mem _ _ ?_
      by_cases hμ : μ ∈ S
      · exact Submodule.subset_span ⟨⟨μ, hμ⟩, rfl⟩
      · have : (eigSpace K μ).starProjection (δ x) = 0 := by simpa [S] using hμ
        rw [this]; exact zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨⟨μ, hμ⟩, rfl⟩
      have hμ' : μ ∈ (finite_spectrum K).toFinset := by simpa using hSs hμ
      have h := aeval_proj hK (Lagrange.basis (finite_spectrum K).toFinset id μ) (δ x)
      rw [Finset.sum_eq_single μ] at h
      · rw [show (Lagrange.basis (finite_spectrum K).toFinset id μ).eval μ = 1 from
          Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hμ', one_smul] at h
        simp only [SetLike.mem_coe]
        rw [← h, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · intro ν hν hne
        rw [show (Lagrange.basis (finite_spectrum K).toFinset id μ).eval ν = 0 from
          Lagrange.eval_basis_of_ne (v := id) (Ne.symm hne) hν, zero_smul]
      · intro h'; exact absurd hμ' h'
  rw [hspan, finrank_span_eq_card hli, Set.ncard_eq_toFinset_card' S, Set.toFinset_card]

/-! ### Transitive symmetry -/

/-- The permutation operator `(P_σ f)(x) = f (σ⁻¹ x)`. -/
noncomputable def permOp (σ : Equiv.Perm X) : EuclideanSpace ℝ X ≃ₗᵢ[ℝ] EuclideanSpace ℝ X :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ

omit [DecidableEq X] in
private theorem permOp_apply (σ : Equiv.Perm X) (f : EuclideanSpace ℝ X) (x : X) :
    permOp σ f x = f (σ⁻¹ x) := rfl

omit [DecidableEq X] in
private theorem permOp_apply' (σ : Equiv.Perm X) (f : EuclideanSpace ℝ X) (x : X) :
    permOp σ f (σ x) = f x := by simp [permOp_apply]

private theorem permOp_δ (σ : Equiv.Perm X) (x : X) : permOp σ (δ x) = δ (σ x) := by
  simp [permOp]

omit [DecidableEq X] in
private theorem permOp_permOp_inv (σ : Equiv.Perm X) (f : EuclideanSpace ℝ X) :
    permOp σ (permOp σ⁻¹ f) = f := by
  ext x
  rw [permOp_apply, permOp_apply, inv_inv]
  exact congrArg f (σ.apply_symm_apply x)

private theorem permOp_mem {K : Matrix X X ℝ} {σ : Equiv.Perm X} (hσ : σ ∈ autGroup K) {μ : ℝ}
    {f : EuclideanSpace ℝ X} (hf : f ∈ eigSpace K μ) : permOp σ f ∈ eigSpace K μ := by
  rw [mem_eigSpace] at *
  intro x
  rw [permOp_apply, ← hf (σ⁻¹ x), ← Equiv.sum_comp σ⁻¹ (fun y => K (σ⁻¹ x) y * f y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [permOp_apply, (autGroup K).inv_mem hσ x y]

private theorem proj_permOp {K : Matrix X X ℝ} {σ : Equiv.Perm X} (hσ : σ ∈ autGroup K) (μ : ℝ)
    (v : EuclideanSpace ℝ X) : (eigSpace K μ).starProjection (permOp σ v)
      = permOp σ ((eigSpace K μ).starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (permOp_mem hσ (Submodule.starProjection_apply_mem _ _)) ?_
  intro w hw
  rw [← map_sub]
  rw [← permOp_permOp_inv σ w, LinearIsometryEquiv.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _
    (permOp_mem ((autGroup K).inv_mem hσ) hw)

private theorem sum_norm_sq_proj (K : Matrix X X ℝ) (μ : ℝ) :
    ∑ x, ‖(eigSpace K μ).starProjection (δ x)‖ ^ 2 = mult K μ := by
  have h1 : LinearMap.trace ℝ _ ((eigSpace K μ).starProjection : _ →ₗ[ℝ] _) = mult K μ :=
    LinearMap.IsProj.trace (p := eigSpace K μ)
      ⟨fun v => Submodule.starProjection_apply_mem _ _,
        fun v hv => (Submodule.starProjection_eq_self_iff).2 hv⟩
  rw [← h1, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun X ℝ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [EuclideanSpace.basisFun_apply]
  have := Submodule.re_inner_starProjection_eq_normSq (𝕜 := ℝ) (eigSpace K μ) (δ x)
  rw [real_inner_comm]
  simpa [eq_comm] using this

section Transitive

variable {G : Type*} [Group G] [MulAction G X]

omit [Fintype X] [DecidableEq X] in
private theorem toPerm_mem {K : Matrix X X ℝ} (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y)
    (g : G) : MulAction.toPerm g ∈ autGroup K := fun x y => hG g x y

variable [MulAction.IsPretransitive G X]

/-- **Every vertex carries the same spectral measure**: if a transitive group preserves `K`, then
`‖E_μ δ_x‖² = mult(μ) / |X|`. -/
theorem norm_sq_proj {K : Matrix X X ℝ} (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y)
    (μ : ℝ) (x : X) :
    ‖(eigSpace K μ).starProjection (δ x)‖ ^ 2 = mult K μ / Fintype.card X := by
  have hc : ∀ y, ‖(eigSpace K μ).starProjection (δ y)‖ ^ 2
      = ‖(eigSpace K μ).starProjection (δ x)‖ ^ 2 := by
    intro y
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    have : δ (g • x) = permOp (MulAction.toPerm g) (δ x) := (permOp_δ (MulAction.toPerm g) x).symm
    rw [this, proj_permOp (toPerm_mem hG g), LinearIsometryEquiv.norm_map]
  have h := sum_norm_sq_proj K μ
  simp_rw [hc] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hN : (Fintype.card X : ℝ) ≠ 0 := by
    have : Nonempty X := ⟨x⟩
    exact_mod_cast Fintype.card_ne_zero
  field_simp
  linarith

/-- **Under a transitive symmetry group the visible dimension of every vertex is the number of
distinct eigenvalues.** -/
theorem visibleDim_eq_card_spectrum {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) (x : X) :
    visibleDim K x = (spectrum ℝ K).ncard := by
  rw [visibleDim_eq_ncard hK]
  congr 1
  ext μ
  have hN : (0 : ℝ) < Fintype.card X := by
    have : Nonempty X := ⟨x⟩
    exact_mod_cast Fintype.card_pos
  rw [Set.mem_ofPred_eq, mem_spectrum_iff_mult, ← norm_ne_zero_iff, ← sq_pos_iff,
    norm_sq_proj hG μ x, div_pos_iff_of_pos_right hN, Nat.cast_pos]

end Transitive

private theorem sum_mult {K : Matrix X X ℝ} (hK : K.IsSymm) :
    ∑ μ ∈ (finite_spectrum K).toFinset, mult K μ = Fintype.card X := by
  have h : (∑ μ ∈ (finite_spectrum K).toFinset, (mult K μ : ℝ)) = Fintype.card X := by
    simp_rw [← sum_norm_sq_proj K]
    rw [Finset.sum_comm]
    have : ∀ x : X, ∑ μ ∈ (finite_spectrum K).toFinset,
        ‖(eigSpace K μ).starProjection (δ x)‖ ^ 2 = 1 := by
      intro x
      have h1 : ∀ μ, ‖(eigSpace K μ).starProjection (δ x)‖ ^ 2
          = ⟪(eigSpace K μ).starProjection (δ x), δ x⟫_ℝ := fun μ => by
        have := Submodule.re_inner_starProjection_eq_normSq (𝕜 := ℝ) (eigSpace K μ) (δ x)
        simpa using this.symm
      simp_rw [h1]
      rw [← sum_inner, sum_proj hK]
      simp
    simp [this]
  exact_mod_cast h

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition
