/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/FullVisibility
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/FullVisibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full visibility under transitive symmetry means w(x+y) on F_2^r, injective transform. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

/-!
# Transitive symmetry and full visibility

Let `K` be a real symmetric matrix with a transitive group of automorphisms.  A vertex sees all
dimensions exactly when every eigenvalue is simple.  Then every automorphism acts on every
eigenspace as `1` or `-1`, so it is an involution, and the automorphism group is elementary abelian.
A transitive abelian permutation group is simply transitive.  So the vertices can be labelled by
`F_2^r` in such a way that the automorphisms are the translations, and `K(x,y)` depends only on
`x + y`.
-/

set_option autoImplicit false

open scoped Matrix
open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility

open SpectralDecomposition TranslationMatrices

open private mem_spectrum_iff_mult finite_spectrum sum_proj permOp_δ permOp_mem
  toPerm_mem sum_mult from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

open private card_eq_two_pow from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.TranslationMatrices

/-- The coordinate vector of a vertex. -/
local notation "δ" x:max => EuclideanSpace.single x (1 : ℝ)

variable {X : Type*} [Fintype X] [DecidableEq X]

section Relabel

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The visible dimension does not change under a bijection of the index sets. -/
private theorem visibleDim_relabel (e : X ≃ Y) {K : Matrix X X ℝ} {K' : Matrix Y Y ℝ}
    (h : ∀ x y, K x y = K' (e x) (e y)) (x : X) : visibleDim K x = visibleDim K' (e x) := by
  have hpow : ∀ (j : ℕ) x y, (K ^ j) x y = (K' ^ j) (e x) (e y) := by
    intro j
    induction j with
    | zero => intro x y; simp [Matrix.one_apply]
    | succ j ih =>
      intro x y
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun z _ => by rw [ih, h]
  let L : (Y → ℝ) ≃ₗ[ℝ] (X → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e
  have hL : (fun j : ℕ => (K ^ j) *ᵥ Pi.single x (1 : ℝ))
      = L ∘ fun j : ℕ => (K' ^ j) *ᵥ Pi.single (e x) (1 : ℝ) := by
    funext j; ext y
    simp only [Function.comp, Matrix.mulVec_single_one, Matrix.col_apply]
    exact hpow j y x
  rw [visibleDim, visibleDim, hL, Set.range_comp]
  have := Submodule.map_span L.toLinearMap (Set.range fun j : ℕ => (K' ^ j) *ᵥ Pi.single (e x) (1
      : ℝ))
  rw [show (⇑L '' Set.range fun j : ℕ => (K' ^ j) *ᵥ Pi.single (e x) (1 : ℝ))
    = ⇑L.toLinearMap '' Set.range fun j : ℕ => (K' ^ j) *ᵥ Pi.single (e x) (1 : ℝ) from rfl, ← this]
  exact LinearEquiv.finrank_map_eq L _

end Relabel

/-- A finite group of exponent two is `(ℤ/2)^r`. -/
private theorem exists_equiv_F2 {A : Type*} [Group A] [Finite A] (h : ∀ a : A, a ^ 2 = 1) {r : ℕ}
    (hr : Nat.card A = 2 ^ r) : Nonempty (A ≃* Multiplicative (Fin r → ZMod 2)) := by
  let _ : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun a b =>
        Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_of_pow_eq_one (h g)) a b }
  let _ : Module (ZMod 2) (Additive A) := AddCommGroup.zmodModule (n := 2) fun a => h a.toMul
  have : Fintype (Additive A) := Fintype.ofFinite _
  have hf : finrank (ZMod 2) (Additive A) = r := by
    have h1 := card_eq_two_pow (V := Additive A)
    rw [← Nat.card_eq_fintype_card] at h1
    exact Nat.pow_right_injective le_rfl (h1.symm.trans hr)
  let b := finBasisOfFinrankEq (ZMod 2) (Additive A) hf
  exact ⟨MulEquiv.toAdditiveLeft.symm b.equivFun.toAddEquiv⟩

/-- If all eigenvalues of `K` are simple, every automorphism of `K` is an involution. -/
private theorem sq_eq_one_of_simple {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hs : ∀ μ ∈ spectrum ℝ K, mult K μ = 1) {σ : Equiv.Perm X} (hσ : σ ∈ autGroup K) :
    σ ^ 2 = 1 := by
  have h1 : ∀ μ ∈ spectrum ℝ K, ∀ f ∈ eigSpace K μ, permOp σ (permOp σ f) = f := by
    intro μ hμ f hf
    by_cases hf0 : f = 0
    · rw [hf0]; simp
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨f, hf⟩ : eigSpace K μ)
      (by simpa [Subtype.ext_iff] using hf0)).1 (hs μ hμ) ⟨_, permOp_mem hσ hf⟩
    have hc : c • f = permOp σ f := congrArg Subtype.val hc
    have hn : ‖c • f‖ = ‖f‖ := by rw [hc, LinearIsometryEquiv.norm_map]
    rw [norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 hf0), Real.norm_eq_abs] at hn
    rw [← hc, map_smul, ← hc, smul_smul, ← abs_mul_abs_self, hn]; simp
  have h2 : ∀ v, permOp σ (permOp σ v) = v := by
    intro v
    conv_lhs => rw [← sum_proj hK v]
    conv_rhs => rw [← sum_proj hK v]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun μ hμ => h1 μ (by simpa using hμ) _
      (Submodule.starProjection_apply_mem _ _)
  ext x
  have h3 := h2 (δ x)
  rw [permOp_δ, permOp_δ] at h3
  have h4 := congrArg (fun f : EuclideanSpace ℝ X => f x) h3
  simp only [PiLp.single_apply] at h4
  rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_contra hne
  rw [ite_eq_right (Ne.symm hne)] at h4
  simp at h4

section FullVisibility

variable {G : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]

/-- If all eigenvalues of `K` are simple and `G` is transitive, `K` is `w(x + y)` on `F_2^r`, and
`Aut(K)` is exactly the group of translations, realised by `G`. -/
private theorem exists_xor_of_simple {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) (x₀ : X)
    (hs : ∀ μ ∈ spectrum ℝ K, mult K μ = 1) :
    ∃ (r : ℕ) (e : X ≃ (Fin r → ZMod 2)) (w : (Fin r → ZMod 2) → ℝ),
      Fintype.card X = 2 ^ r ∧ (∀ x y, K x y = w (e x + e y)) ∧
      (∀ σ, σ ∈ autGroup K ↔ ∃ t, ∀ x, e (σ x) = t + e x) ∧
      ∀ σ ∈ autGroup K, ∃ g : G, ∀ x, g • x = σ x := by
  have hsq : ∀ σ : autGroup K, σ ^ 2 = 1 := fun σ =>
    Subtype.ext (sq_eq_one_of_simple hK hs σ.2)
  have hcomm : ∀ σ τ : autGroup K, σ * τ = τ * σ := fun σ τ =>
    Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_of_pow_eq_one (hsq g)) σ τ
  let φ : autGroup K → X := fun σ => σ.1 x₀
  have hsurjG : ∀ x, ∃ g : G, φ ⟨MulAction.toPerm g, toPerm_mem hG g⟩ = x := fun x =>
    MulAction.exists_smul_eq G x₀ x
  have hφ : Function.Bijective φ := by
    constructor
    · intro σ τ h
      apply Subtype.ext
      ext x
      obtain ⟨g, rfl⟩ := hsurjG x
      set ρ : autGroup K := ⟨MulAction.toPerm g, toPerm_mem hG g⟩
      change (σ * ρ).1 x₀ = (τ * ρ).1 x₀
      rw [hcomm σ ρ, hcomm τ ρ]
      exact congrArg ρ.1 h
    · intro x; obtain ⟨g, hg⟩ := hsurjG x; exact ⟨_, hg⟩
  have hp : IsPGroup 2 (autGroup K) := fun q => ⟨1, by simpa using hsq q⟩
  obtain ⟨r, hr⟩ := (IsPGroup.iff_card (p := 2)).1 hp
  obtain ⟨ψ⟩ := exists_equiv_F2 hsq hr
  let e : X ≃ (Fin r → ZMod 2) :=
    (Equiv.ofBijective φ hφ).symm.trans (ψ.toEquiv.trans Multiplicative.toAdd)
  have he : ∀ σ : autGroup K, e (σ.1 x₀) = (ψ σ).toAdd := by
    intro σ
    change (ψ ((Equiv.ofBijective φ hφ).symm (φ σ))).toAdd = _
    rw [Equiv.ofBijective_symm_apply_apply]
  have heq : ∀ (σ : autGroup K) x, e (σ.1 x) = (ψ σ).toAdd + e x := by
    intro σ x
    obtain ⟨τ, rfl⟩ := hφ.surjective x
    change e ((σ * τ).1 x₀) = _ + e (τ.1 x₀)
    rw [he, he, map_mul, toAdd_mul]
  have hcard : Fintype.card X = 2 ^ r := by
    rw [← hr, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr (Equiv.ofBijective φ hφ)).symm
  refine ⟨r, e, fun t => K x₀ (e.symm t), hcard, ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨σ, rfl⟩ := hφ.surjective x
    obtain ⟨y', rfl⟩ : ∃ y', σ.1 y' = y := ⟨σ.1.symm y, by simp⟩
    change K (σ.1 x₀) (σ.1 y') = _
    rw [σ.2 x₀ y']
    congr 1
    rw [eq_comm, Equiv.symm_apply_eq]
    change e (σ.1 x₀) + e (σ.1 y') = e y'
    rw [he, heq, ← add_assoc, ZModModule.add_self, zero_add]
  · intro σ
    constructor
    · intro hσ; exact ⟨_, heq ⟨σ, hσ⟩⟩
    · rintro ⟨t, ht⟩
      have : σ = (ψ.symm (Multiplicative.ofAdd t)).1 := by
        ext x
        apply e.injective
        rw [ht, heq]; simp
      rw [this]; exact Subtype.property _
  · intro σ hσ
    obtain ⟨g, hg⟩ := hsurjG (σ x₀)
    have := hφ.injective (a₁ := ⟨MulAction.toPerm g, toPerm_mem hG g⟩) (a₂ := ⟨σ, hσ⟩) hg
    exact ⟨g, fun x => by
      have h := congrArg (fun τ : autGroup K => τ.1 x) this
      exact h⟩

private theorem mult_eq_one_of_visibleDim_eq_card {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) (x : X) :
    visibleDim K x = Fintype.card X ↔ ∀ μ ∈ spectrum ℝ K, mult K μ = 1 := by
  rw [visibleDim_eq_card_spectrum hK hG, Set.ncard_eq_toFinset_card _ (finite_spectrum K),
    ← sum_mult hK, Finset.card_eq_sum_ones, Finset.sum_eq_sum_iff_of_le]
  · simp [eq_comm]
  · intro μ hμ
    exact mem_spectrum_iff_mult.1 (by simpa using hμ)

/-- For `K(x,y) = w(x + y)` in labels from `F_2^r`, a vertex sees all dimensions exactly when the
Walsh transform of `w` is injective. -/
private theorem visibleDim_eq_card_iff_injective {K : Matrix X X ℝ} {r : ℕ}
    (e : X ≃ (Fin r → ZMod 2)) (w : (Fin r → ZMod 2) → ℝ) (hw : ∀ x y, K x y = w (e x + e y))
    (x : X) : visibleDim K x = Fintype.card X ↔ Function.Injective (walsh w) := by
  rw [visibleDim_relabel (K' := xorMatrix w) e hw, Fintype.card_congr e]
  exact ((xorMatrix_spectrum w).2 (e x)).2

/-- **Full visibility.**  For a real symmetric matrix with a transitive symmetry group the following
are equivalent: the visible dimension is `|X|`; all eigenvalues are simple; `|X| = 2^r` and, after a
bijection `X ≃ F_2^r`, `K(x,y) = w(x + y)` with injective Walsh transform. -/
theorem fullVisibility_tfae {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) (x : X) :
    [visibleDim K x = Fintype.card X,
      ∀ μ ∈ spectrum ℝ K, mult K μ = 1,
      ∃ (r : ℕ) (e : X ≃ (Fin r → ZMod 2)) (w : (Fin r → ZMod 2) → ℝ),
        Fintype.card X = 2 ^ r ∧ (∀ x y, K x y = w (e x + e y)) ∧
        Function.Injective (walsh w)].TFAE := by
  have h12 := mult_eq_one_of_visibleDim_eq_card hK hG x
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨r, e, w, hc, hw, -, -⟩ := exists_xor_of_simple hK hG x h
    exact ⟨r, e, w, hc, hw, (visibleDim_eq_card_iff_injective e w hw x).1 (h12.2 h)⟩
  tfae_have 3 → 1 := by
    rintro ⟨r, e, w, -, hw, hinj⟩
    exact (visibleDim_eq_card_iff_injective e w hw x).2 hinj
  tfae_finish

/-- **Full visibility forces the group.**  If a vertex of a real symmetric matrix with a transitive
symmetry group `G` sees all dimensions, then, after a bijection `e : X ≃ F_2^r`, the matrix is
`w(x + y)` with injective Walsh transform, the automorphisms of `K` are exactly the translations of
`F_2^r`, and they are all realised by `G`. -/
theorem fullVisibility_group {K : Matrix X X ℝ} (hK : K.IsSymm)
    (hG : ∀ (g : G) (x y : X), K (g • x) (g • y) = K x y) {x₀ : X}
    (h : visibleDim K x₀ = Fintype.card X) :
    ∃ (r : ℕ) (e : X ≃ (Fin r → ZMod 2)) (w : (Fin r → ZMod 2) → ℝ),
      Fintype.card X = 2 ^ r ∧ (∀ x y, K x y = w (e x + e y)) ∧ Function.Injective (walsh w) ∧
      (∀ σ, σ ∈ autGroup K ↔ ∃ t, ∀ x, e (σ x) = t + e x) ∧
      ∀ σ ∈ autGroup K, ∃ g : G, ∀ x, g • x = σ x := by
  obtain ⟨r, e, w, hc, hw, hA, hg⟩ :=
    exists_xor_of_simple hK hG x₀ ((mult_eq_one_of_visibleDim_eq_card hK hG x₀).1 h)
  exact ⟨r, e, w, hc, hw, (visibleDim_eq_card_iff_injective e w hw x₀).1 h, hA, hg⟩

end FullVisibility

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.FullVisibility
