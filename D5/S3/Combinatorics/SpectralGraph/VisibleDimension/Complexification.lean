/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/Complexification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A real summand is irreducible iff it stays so over C or splits into two conjugates. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RepresentationTheory.Character
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

/-!
# Complexification of the real permutation representation

Let a group `G` act on a finite set `Y`.  A subrepresentation `W` of `ℝ^Y` has the complexification
`W ⊗ ℂ ⊆ ℂ^Y`, the functions with real and imaginary part in `W`.  Complex conjugation maps
subrepresentations of `ℂ^Y` to subrepresentations.

If `W` is irreducible, a subrepresentation of `W ⊗ ℂ` that is stable under conjugation is generated
by its real functions and is therefore `0` or `W ⊗ ℂ`.  So `W ⊗ ℂ` is irreducible, or it is the
direct sum of an irreducible `T` and its conjugate.  An `ℝ`-basis of `W` always gives real matrices
on `W ⊗ ℂ`.  In the second case `T` has no basis with real matrices: the real and imaginary parts of
the vectors of such a basis would span a proper invariant subspace of `W`.

Conversely, a proper nonzero subrepresentation `W'` of `W` has a complexification strictly between
`0` and `W ⊗ ℂ`.  In the second case it would be a complement of the conjugate of `T`, hence
isomorphic to `T`, although `W' ⊗ ℂ` is of real type and `T` is not.
-/

set_option autoImplicit false

open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification

open SpectralDecomposition IrreducibleLength

open private permOp_apply from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.SpectralDecomposition

open private permRep_apply isIrreducible_iff_isAtom from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

section Submodules

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private theorem length_iSup_of_indep {α : Type*} [Fintype α] {U : α → Submodule R M}
    (h : iSupIndep U) :
    Module.length R (⨆ a, U a : Submodule R M) = ∑ a, Module.length R (U a) := by
  classical
  have hinj : Function.Injective (DirectSum.coeLinearMap U) := h.dfinsupp_lsum_injective
  rw [← DirectSum.range_coeLinearMap, ← (LinearEquiv.ofInjective _ hinj).length_eq,
    (DirectSum.linearEquivFunOnFintype R α fun a => U a).length_eq, Module.length_pi_of_fintype]

private theorem simple_injective {N N' : Submodule R M} (h : IsSimpleModule R N) (φ : N →ₗ[R] N')
    (hφ : φ ≠ 0) : Function.Injective φ := φ.injective_or_eq_zero.resolve_right hφ

/-- Two submodules with a common complement in `T ⊔ Q` are isomorphic. -/
private theorem equiv_of_atoms {T Q S : Submodule R M} (hT : IsAtom T) (hQ : IsAtom Q)
    (hTQ : Disjoint T Q) (hS : S ≠ ⊥) (hle : S ≤ T ⊔ Q) (hQS : ¬ Q ≤ S) :
    Nonempty (S ≃ₗ[R] T) := by
  have hSQ : Disjoint S Q := (hQ.not_le_iff_disjoint.1 hQS).symm
  have h1 : Q ⋖ T ⊔ Q := covBy_sup_of_inf_covBy_left (by
    rw [disjoint_iff.1 hTQ]; exact bot_covBy_iff.2 hT)
  have h2 : S ⊔ Q = T ⊔ Q := (h1.eq_or_eq le_sup_right (sup_le hle le_sup_right)).resolve_left
    fun h => hS (hSQ.eq_bot_of_le (h ▸ le_sup_left))
  have key : ∀ P : Submodule R M, Disjoint P Q →
      Nonempty (P ≃ₗ[R] (P ⊔ Q : Submodule R M) ⧸ Q.comap (P ⊔ Q).subtype) := fun P hP =>
    ⟨(Submodule.quotEquivOfEqBot _ (by
      rw [Submodule.disjoint_iff_comap_eq_bot.1 hP, inf_bot_eq])).symm.trans
        (LinearMap.quotientInfEquivSupQuotient P Q)⟩
  obtain ⟨e⟩ := key S hSQ
  obtain ⟨e'⟩ := key T hTQ
  rw [h2] at e
  exact ⟨e.trans e'.symm⟩

end Submodules

section Types

open scoped MonoidAlgebra

/-- A complex representation is of **real type** if in some basis all its matrices are real. -/
def IsRealType {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∃ (n : ℕ) (b : Basis (Fin n) ℂ V), ∀ g i j, (b.repr (ρ g (b j)) i).im = 0

/-- A complex representation is of **complex type** if its character is not real-valued. -/
def IsComplexType {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop := ∃ g, (ρ.character g).im ≠ 0

/-- A complex representation is of **quaternionic type** if its character is real-valued, but it is
not of real type. -/
def IsQuaternionicType {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop := (∀ g, (ρ.character g).im = 0) ∧ ¬ IsRealType ρ

private theorem IsRealType.character_real {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (h : IsRealType ρ) (g : G) : (ρ.character g).im = 0 := by
  obtain ⟨n, b, hb⟩ := h
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact hb g i i

private theorem IsRealType.congr {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
    (e : V ≃ₗ[ℂ] V') (he : ∀ g v, e (ρ g v) = ρ' g (e v)) (h : IsRealType ρ) : IsRealType ρ' := by
  obtain ⟨n, b, hb⟩ := h
  refine ⟨n, b.map e, fun g i j => ?_⟩
  rw [Basis.map_apply, ← he, Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply]
  exact hb g i j

private theorem character_congr {G V V' : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ G V} {ρ' : Representation ℂ G V'}
    (e : V ≃ₗ[ℂ] V') (he : ∀ g v, e (ρ g v) = ρ' g (e v)) (g : G) :
    ρ.character g = ρ'.character g := by
  have : ρ' g = e.conj (ρ g) := by
    ext v
    rw [LinearEquiv.conj_apply_apply, he, e.apply_symm_apply]
  rw [Representation.character, Representation.character, this, LinearMap.trace_conj']

variable (G : Type*) [Group G] (Y : Type*) [MulAction G Y]

/-- The complex permutation representation `(g f)(y) = f (g⁻¹ y)` of `G` on `ℂ^Y`. -/
def permRepC : Representation ℂ G (Y → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun y => g⁻¹ • y
  map_one' := by ext f y; simp [LinearMap.funLeft_apply]
  map_mul' a b := by ext f y; simp [LinearMap.funLeft_apply, mul_smul]

variable {G Y}

private theorem permRepC_apply (g : G) (f : Y → ℂ) (y : Y) : permRepC G Y g f y = f (g⁻¹ • y) := rfl

private theorem permRep_apply' [Fintype Y] (g : G) (f : EuclideanSpace ℝ Y) (y : Y) :
    permRep G Y g f y = f (g⁻¹ • y) := by
  rw [permRep_apply, permOp_apply]; rfl

/-- `ℂ`-linear map underlying a homomorphism of submodules. -/
private def linOf {N N' : Subrepresentation (permRepC G Y)}
    (φ : N.asSubmodule →ₗ[ℂ[G]] N'.asSubmodule) : N.toSubmodule →ₗ[ℂ] N'.toSubmodule where
  toFun v := ⟨(φ ⟨v.1, v.2⟩).1, (φ ⟨v.1, v.2⟩).2⟩
  map_add' v w := Subtype.ext (congrArg Subtype.val (φ.map_add ⟨v.1, v.2⟩ ⟨w.1, w.2⟩))
  map_smul' c v := by
    have h : ∀ (K : Subrepresentation (permRepC G Y)) (u : K.asSubmodule),
        @Eq (Y → ℂ) (MonoidAlgebra.single (1 : G) c • u).1 (c • (u.1 : Y → ℂ)) := by
      intro K u
      have := Representation.single_smul (permRepC G Y) c (1 : G) u.1
      rw [map_one] at this
      exact this
    have h1 : (⟨c • v.1, (c • v).2⟩ : N.asSubmodule) = MonoidAlgebra.single (1 : G) c •
        ⟨v.1, v.2⟩ :=
      Subtype.ext (h N ⟨v.1, v.2⟩).symm
    apply Subtype.ext
    change (φ ⟨c • v.1, (c • v).2⟩).1 = c • (φ ⟨v.1, v.2⟩).1
    rw [h1, map_smul]
    exact h N' _

private theorem linOf_equivariant {N N' : Subrepresentation (permRepC G Y)}
    (φ : N.asSubmodule →ₗ[ℂ[G]] N'.asSubmodule) (g : G) (v : N.toSubmodule) :
    linOf φ (N.toRepresentation g v) = N'.toRepresentation g (linOf φ v) := by
  have h : ∀ (K : Subrepresentation (permRepC G Y)) (u : K.asSubmodule),
      @Eq (Y → ℂ) (MonoidAlgebra.single g (1 : ℂ) • u).1 (permRepC G Y g u.1) := by
    intro K u
    have := Representation.single_smul (permRepC G Y) (1 : ℂ) g u.1
    rw [one_smul] at this
    exact this
  apply Subtype.ext
  have h1 : (⟨permRepC G Y g v.1, N.apply_mem_toSubmodule g v.2⟩ : N.asSubmodule)
      = MonoidAlgebra.single g (1 : ℂ) • ⟨v.1, v.2⟩ := Subtype.ext (h N ⟨v.1, v.2⟩).symm
  change (φ ⟨permRepC G Y g v.1, N.apply_mem_toSubmodule g v.2⟩).1 = permRepC G Y g (φ ⟨v.1, v.2⟩).1
  rw [h1, map_smul]
  exact h N' _

private theorem linOf_bijective {N N' : Subrepresentation (permRepC G Y)}
    {φ : N.asSubmodule →ₗ[ℂ[G]] N'.asSubmodule} (h : Function.Bijective φ) :
    Function.Bijective (linOf φ) := by
  constructor
  · intro v w hvw
    have h1 : φ ⟨v.1, v.2⟩ = φ ⟨w.1, w.2⟩ := Subtype.ext (congrArg Subtype.val hvw)
    exact Subtype.ext (congrArg Subtype.val (h.1 h1))
  · intro w
    obtain ⟨v, hv⟩ := h.2 ⟨w.1, w.2⟩
    exact ⟨⟨v.1, v.2⟩, Subtype.ext (congrArg Subtype.val hv)⟩

private theorem congr_of_hom {N N' : Subrepresentation (permRepC G Y)}
    (φ : N.asSubmodule →ₗ[ℂ[G]] N'.asSubmodule) (hφ : Function.Bijective φ) :
    (IsRealType N.toRepresentation → IsRealType N'.toRepresentation) ∧
      N.toRepresentation.character = N'.toRepresentation.character := by
  let e := LinearEquiv.ofBijective (linOf φ) (linOf_bijective hφ)
  have he : ∀ g v, e (N.toRepresentation g v) = N'.toRepresentation g (e v) := linOf_equivariant φ
  exact ⟨IsRealType.congr e he, funext (character_congr e he)⟩

end Types

section Complexify

open Finset
open scoped ComplexConjugate MonoidAlgebra

variable {G : Type*} [Group G] {Y : Type*} [MulAction G Y]

/-- Real part of a complex function. -/
noncomputable def reMap : (Y → ℂ) →ₗ[ℝ] EuclideanSpace ℝ Y where
  toFun f := WithLp.toLp 2 fun y => (f y).re
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp

/-- Imaginary part of a complex function. -/
noncomputable def imMap : (Y → ℂ) →ₗ[ℝ] EuclideanSpace ℝ Y where
  toFun f := WithLp.toLp 2 fun y => (f y).im
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp

/-- A real function as a complex function. -/
noncomputable def ofR : EuclideanSpace ℝ Y →ₗ[ℝ] (Y → ℂ) where
  toFun f := fun y => (f y : ℂ)
  map_add' f g := by ext y; simp
  map_smul' c f := by ext y; simp

private theorem reMap_apply (f : Y → ℂ) (y : Y) : reMap f y = (f y).re := rfl
private theorem imMap_apply (f : Y → ℂ) (y : Y) : imMap f y = (f y).im := rfl
private theorem ofR_apply (f : EuclideanSpace ℝ Y) (y : Y) : ofR f y = (f y : ℂ) := rfl

private theorem reMap_ofR (f : EuclideanSpace ℝ Y) : reMap (ofR f) = f := by ext y; simp
    [reMap_apply, ofR_apply]
private theorem imMap_ofR (f : EuclideanSpace ℝ Y) : imMap (ofR f) = 0 := by ext y; simp
    [imMap_apply, ofR_apply]

private theorem re_add_im (f : Y → ℂ) : ofR (reMap f) + Complex.I • ofR (imMap f) = f := by
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, ofR_apply, reMap_apply, imMap_apply, smul_eq_mul]
  rw [mul_comm]; exact Complex.re_add_im (f y)

/-- The complex conjugate of a subrepresentation of `ℂ^Y`. -/
noncomputable def conjRep (T : Subrepresentation (permRepC G Y))
    : Subrepresentation (permRepC G Y) where
  toSubmodule :=
    { carrier := {f | (fun y => conj (f y)) ∈ T.toSubmodule}
      add_mem' := fun {f g} hf hg => by
        have h : (fun y => conj ((f + g) y)) = (fun y => conj (f y)) + fun y => conj (g y) := by
          ext y; simp
        change (fun y => conj ((f + g) y)) ∈ T.toSubmodule
        rw [h]; exact add_mem hf hg
      zero_mem' := by
        have h : (fun y => conj ((0 : Y → ℂ) y)) = 0 := by ext y; simp
        change (fun y => conj ((0 : Y → ℂ) y)) ∈ T.toSubmodule
        rw [h]; exact zero_mem _
      smul_mem' := fun c f hf => by
        have h : (fun y => conj ((c • f) y)) = conj c • fun y => conj (f y) := by ext y; simp
        change (fun y => conj ((c • f) y)) ∈ T.toSubmodule
        rw [h]; exact Submodule.smul_mem _ _ hf }
  apply_mem_toSubmodule g f hf := T.apply_mem_toSubmodule g hf

private theorem mem_conjRep {T : Subrepresentation (permRepC G Y)} {f : Y → ℂ} :
    f ∈ conjRep T ↔ (fun y => conj (f y)) ∈ T := Iff.rfl

private theorem conjRep_conjRep (T : Subrepresentation (permRepC G Y))
    : conjRep (conjRep T) = T := by
  apply SetLike.ext
  intro f
  rw [mem_conjRep, mem_conjRep]
  simp

private theorem conjRep_mono {T T' : Subrepresentation (permRepC G Y)} (h : T ≤ T') :
    conjRep T ≤ conjRep T' := fun _ hf => h hf

private theorem conjRep_isAtom {T : Subrepresentation (permRepC G Y)} (h : IsAtom T) :
    IsAtom (conjRep T) := by
  have hbot : conjRep (⊥ : Subrepresentation (permRepC G Y)) = ⊥ :=
    le_bot_iff.1 ((conjRep_mono (bot_le : ⊥ ≤ conjRep ⊥)).trans (conjRep_conjRep ⊥).le)
  refine ⟨fun h0 => h.1 ?_, fun S hS => ?_⟩
  · rw [← conjRep_conjRep T, h0, hbot]
  · have h1 : conjRep S ≤ T := by rw [← conjRep_conjRep T]; exact conjRep_mono hS.le
    rcases h.le_iff.1 h1 with h2 | h2
    · rw [← conjRep_conjRep S, h2, hbot]
    · exact absurd hS (by rw [← h2, conjRep_conjRep]; exact lt_irrefl _)

private theorem isAtom_asSubmodule {T : Subrepresentation (permRepC G Y)} :
    IsAtom T ↔ IsSimpleModule ℂ[G] T.asSubmodule := by
  rw [isSimpleModule_iff_isAtom]
  exact (OrderIso.isAtom_iff Subrepresentation.subrepresentationSubmoduleOrderIso T).symm

private theorem asSubmodule_sup (T T' : Subrepresentation (permRepC G Y)) :
    (T ⊔ T').asSubmodule = T.asSubmodule ⊔ T'.asSubmodule :=
  map_sup (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := permRepC G Y)) T T'

variable [Fintype Y]

private theorem reMap_permRepC (g : G) (f : Y → ℂ) : reMap (permRepC G Y g f) = permRep G Y g
    (reMap f) := by
  ext y; rw [permRep_apply', reMap_apply, permRepC_apply, reMap_apply]

private theorem imMap_permRepC (g : G) (f : Y → ℂ) : imMap (permRepC G Y g f) = permRep G Y g
    (imMap f) := by
  ext y; rw [permRep_apply', imMap_apply, permRepC_apply, imMap_apply]

private theorem ofR_permRep (g : G) (f : EuclideanSpace ℝ Y) :
    ofR (permRep G Y g f) = permRepC G Y g (ofR f) := by
  ext y; rw [permRepC_apply, ofR_apply, permRep_apply', ofR_apply]

/-- The complexification `W ⊗ ℂ ⊆ ℂ^Y` of a subrepresentation `W ⊆ ℝ^Y`. -/
noncomputable def complexify (W : Subrepresentation (permRep G Y))
    : Subrepresentation (permRepC G Y) where
  toSubmodule :=
    { carrier := {f | reMap f ∈ W.toSubmodule ∧ imMap f ∈ W.toSubmodule}
      add_mem' := fun {f g} hf hg => ⟨by rw [map_add]; exact add_mem hf.1 hg.1,
        by rw [map_add]; exact add_mem hf.2 hg.2⟩
      zero_mem' := ⟨by rw [map_zero]; exact zero_mem _, by rw [map_zero]; exact zero_mem _⟩
      smul_mem' := fun c f hf => by
        have h1 : reMap (c • f) = c.re • reMap f - c.im • imMap f := by
          ext y; simp [reMap_apply, imMap_apply]
        have h2 : imMap (c • f) = c.re • imMap f + c.im • reMap f := by
          ext y; simp [reMap_apply, imMap_apply]
        constructor
        · rw [h1]
          exact sub_mem (Submodule.smul_mem _ _ hf.1) (Submodule.smul_mem _ _ hf.2)
        · rw [h2]
          exact add_mem (Submodule.smul_mem _ _ hf.2) (Submodule.smul_mem _ _ hf.1) }
  apply_mem_toSubmodule g f hf := ⟨by
    rw [reMap_permRepC]; exact W.apply_mem_toSubmodule g hf.1, by
    rw [imMap_permRepC]; exact W.apply_mem_toSubmodule g hf.2⟩

private theorem mem_complexify {W : Subrepresentation (permRep G Y)} {f : Y → ℂ} :
    f ∈ complexify W ↔ reMap f ∈ W ∧ imMap f ∈ W := Iff.rfl

/-- The real functions in a complex subrepresentation. -/
private noncomputable def realPts (S : Subrepresentation (permRepC G Y))
    : Subrepresentation (permRep G Y) where
  toSubmodule := (S.toSubmodule.restrictScalars ℝ).comap ofR
  apply_mem_toSubmodule g f hf := by
    change ofR (permRep G Y g f) ∈ S.toSubmodule
    rw [ofR_permRep]; exact S.apply_mem_toSubmodule g hf

private theorem mem_realPts {S : Subrepresentation (permRepC G Y)} {f : EuclideanSpace ℝ Y} :
    f ∈ realPts S ↔ ofR f ∈ S := Iff.rfl

private theorem re_im_mem {S : Subrepresentation (permRepC G Y)} (hS : S ≤ conjRep S) {f : Y → ℂ}
    (hf : f ∈ S) : reMap f ∈ realPts S ∧ imMap f ∈ realPts S := by
  have h1 : (fun y => conj (f y)) ∈ S := hS hf
  constructor
  · rw [mem_realPts]
    have : ofR (reMap f) = (1 / 2 : ℂ) • (f + fun y => conj (f y)) := by
      ext y
      simp only [ofR_apply, reMap_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [Complex.add_conj]; push_cast; ring
    rw [this]
    exact S.toSubmodule.smul_mem _ (S.toSubmodule.add_mem hf h1)
  · rw [mem_realPts]
    have : ofR (imMap f) = (-Complex.I / 2 : ℂ) • (f - fun y => conj (f y)) := by
      ext y
      simp only [ofR_apply, imMap_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [Complex.sub_conj]; push_cast
      linear_combination ((f y).im : ℂ) * Complex.I_sq
    rw [this]
    exact S.toSubmodule.smul_mem _ (S.toSubmodule.sub_mem hf h1)

private theorem eq_bot_of_realPts {S : Subrepresentation (permRepC G Y)} (hS : S ≤ conjRep S)
    (h : realPts S = ⊥) : S = ⊥ := by
  refine le_bot_iff.1 fun f hf => ?_
  obtain ⟨h1, h2⟩ := re_im_mem hS hf
  rw [h] at h1 h2
  have h1 : reMap f = 0 := h1
  have h2 : imMap f = 0 := h2
  change f = 0
  rw [← re_add_im f, h1, h2, map_zero, smul_zero, add_zero]

private theorem complexify_le {S : Subrepresentation (permRepC G Y)}
    {W : Subrepresentation (permRep G Y)} (h : W ≤ realPts S) : complexify W ≤ S := by
  intro f hf
  rw [← re_add_im f]
  exact S.toSubmodule.add_mem (h hf.1) (S.toSubmodule.smul_mem _ (h hf.2))

private theorem complexify_le_conj (W : Subrepresentation (permRep G Y)) :
    complexify W ≤ conjRep (complexify W) := by
  intro f hf
  rw [mem_conjRep, mem_complexify]
  have h1 : reMap (fun y => conj (f y)) = reMap f := by ext y; simp [reMap_apply]
  have h2 : imMap (fun y => conj (f y)) = -imMap f := by ext y; simp [imMap_apply]
  rw [h1, h2]
  exact ⟨hf.1, W.toSubmodule.neg_mem hf.2⟩

private theorem realPts_le {S : Subrepresentation (permRepC G Y)}
    {W : Subrepresentation (permRep G Y)}
    (h : S ≤ complexify W) : realPts S ≤ W := by
  intro f hf
  have := (h hf).1
  rwa [reMap_ofR] at this

/-- If the complexification of the irreducible `W` is not irreducible, it is the direct sum of an
irreducible subrepresentation and its conjugate. -/
private theorem complexify_split {W : Subrepresentation (permRep G Y)} (hW : IsAtom W)
    {T : Subrepresentation (permRepC G Y)} (hT : IsAtom T) (hTW : T ≤ complexify W)
    (hne : T ≠ complexify W) : Disjoint T (conjRep T) ∧ T ⊔ conjRep T = complexify W := by
  have hTW' : conjRep T ≤ complexify W := by
    have := conjRep_mono (hTW.trans (complexify_le_conj W))
    rwa [conjRep_conjRep] at this
  constructor
  · rw [disjoint_iff]
    have hS : T ⊓ conjRep T ≤ conjRep (T ⊓ conjRep T) := by
      intro f hf
      refine ⟨hf.2, ?_⟩
      have h1 : f ∈ conjRep (conjRep T) := by rw [conjRep_conjRep]; exact hf.1
      exact h1
    have h1 : realPts (T ⊓ conjRep T) ≤ W := realPts_le (inf_le_left.trans hTW)
    rcases hW.le_iff.1 h1 with h2 | h2
    · exact eq_bot_of_realPts hS h2
    · exact absurd (le_antisymm hTW ((complexify_le h2.ge).trans inf_le_left)) hne
  · apply le_antisymm (sup_le hTW hTW')
    have hS : T ⊔ conjRep T ≤ conjRep (T ⊔ conjRep T) := by
      refine sup_le ?_ (conjRep_mono le_sup_left)
      have := conjRep_mono (le_sup_right : conjRep T ≤ T ⊔ conjRep T)
      rwa [conjRep_conjRep] at this
    have h1 : realPts (T ⊔ conjRep T) ≤ W := realPts_le (sup_le hTW hTW')
    rcases hW.le_iff.1 h1 with h2 | h2
    · exact absurd (le_bot_iff.1 (le_sup_left.trans (eq_bot_of_realPts hS h2).le)) hT.1
    · exact complexify_le h2.ge

omit [Fintype Y] in
private theorem isAtomic_permRepC [Finite Y] : IsAtomic
    (Submodule ℂ[G] (permRepC G Y).asModule) := by
  have h1 : IsArtinian ℂ (permRepC G Y).asModule :=
    inferInstanceAs (IsArtinian ℂ (Y → ℂ))
  have : IsArtinian ℂ[G] (permRepC G Y).asModule := isArtinian_of_tower ℂ h1
  infer_instance

private theorem complexify_ne_bot {W : Subrepresentation (permRep G Y)} (hW : W ≠ ⊥) :
    complexify W ≠ ⊥ := by
  intro h
  apply hW
  refine le_bot_iff.1 fun f hf => ?_
  have h1 : ofR f ∈ complexify W := by
    rw [mem_complexify, reMap_ofR, imMap_ofR]; exact ⟨hf, W.toSubmodule.zero_mem⟩
  rw [h] at h1
  have h1 : ofR f = 0 := h1
  change f = 0
  rw [← reMap_ofR f, h1, map_zero]

private theorem exists_split {W : Subrepresentation (permRep G Y)} (hW : IsAtom W)
    (h : ¬ IsAtom (complexify W)) : ∃ T : Subrepresentation (permRepC G Y), IsAtom T ∧
      T ≤ complexify W ∧ Disjoint T.asSubmodule (conjRep T).asSubmodule ∧
      (complexify W).asSubmodule = T.asSubmodule ⊔ (conjRep T).asSubmodule := by
  have := isAtomic_permRepC (G := G) (Y := Y)
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := permRepC G Y)
  obtain h0 | ⟨T', hT', hTW'⟩ := IsAtomic.eq_bot_or_exists_atom_le (e (complexify W))
  · exact absurd ((map_eq_bot_iff e).1 h0) (complexify_ne_bot hW.1)
  obtain ⟨T, rfl⟩ := e.surjective T'
  have hT : IsAtom T := (OrderIso.isAtom_iff e T).1 hT'
  have hTW : T ≤ complexify W := e.le_iff_le.1 hTW'
  obtain ⟨h1, h2⟩ := complexify_split hW hT hTW fun h3 => h (h3 ▸ hT)
  refine ⟨T, hT, hTW, h1.map_orderIso e, ?_⟩
  rw [← h2, asSubmodule_sup]

/-- The complexification of an irreducible real representation has one or two constituents. -/
private theorem length_complexify {W : Subrepresentation (permRep G Y)} (hW : IsAtom W)
    [Decidable (IsAtom (complexify W))] :
    Module.length ℂ[G] (complexify W).asSubmodule = if IsAtom (complexify W) then 1 else 2 := by
  classical
  split_ifs with h
  · rw [Module.length_eq_one_iff]; exact isAtom_asSubmodule.1 h
  · obtain ⟨T, hT, -, h1, h2⟩ := exists_split hW h
    let U : Bool → Submodule ℂ[G] (permRepC G Y).asModule :=
      fun b => cond b T.asSubmodule (conjRep T).asSubmodule
    have hU : iSupIndep U := by
      rw [iSupIndep_pair (i := true) (j := false) (by decide) (by decide)]
      exact h1
    have h3 : (complexify W).asSubmodule = ⨆ b, U b := by rw [iSup_bool_eq]; exact h2
    rw [h3, length_iSup_of_indep hU, Fintype.sum_bool]
    have h4 : Module.length ℂ[G] (U true) = 1 :=
      Module.length_eq_one_iff.2 (isAtom_asSubmodule.1 hT)
    have h5 : Module.length ℂ[G] (U false) = 1 :=
      Module.length_eq_one_iff.2 (isAtom_asSubmodule.1 (conjRep_isAtom hT))
    rw [h4, h5]; rfl

private theorem complexify_internal_aux {ι : Type*} [DecidableEq ι]
    {W : ι → Subrepresentation (permRep G Y)}
    (hW : DirectSum.IsInternal fun i => (W i).toSubmodule) :
    DirectSum.IsInternal fun i => (complexify (W i)).toSubmodule := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hW ⊢
  constructor
  · have hW1 := hW.1
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hW1 ⊢
    intro s v hv h0 i hi
    have h1 := hW1 s (fun i => reMap (v i)) (fun i hi => (hv i hi).1)
      (by rw [← map_sum, h0, map_zero]) i hi
    have h2 := hW1 s (fun i => imMap (v i)) (fun i hi => (hv i hi).2)
      (by rw [← map_sum, h0, map_zero]) i hi
    have h3 := re_add_im (v i)
    rw [show reMap (v i) = 0 from h1, show imMap (v i) = 0 from h2, map_zero, smul_zero,
      add_zero] at h3
    exact h3.symm
  · rw [eq_top_iff]
    have key : ∀ f : EuclideanSpace ℝ Y, ofR f ∈ ⨆ i, (complexify (W i)).toSubmodule := by
      intro f
      have hf : f ∈ ⨆ i, (W i).toSubmodule := by rw [hW.2]; trivial
      refine Submodule.iSup_induction (fun i => (W i).toSubmodule)
        (motive := fun f => ofR f ∈ ⨆ i, (complexify (W i)).toSubmodule) hf ?_ ?_ ?_
      · intro i v hv
        refine Submodule.mem_iSup_of_mem (p := fun i => (complexify (W i)).toSubmodule) i ?_
        change ofR v ∈ complexify (W i)
        rw [mem_complexify, reMap_ofR, imMap_ofR]; exact ⟨hv, (W i).toSubmodule.zero_mem⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro v w hv hw
        rw [map_add]; exact Submodule.add_mem _ hv hw
    intro f _
    rw [← re_add_im f]
    exact Submodule.add_mem _ (key (reMap f)) (Submodule.smul_mem _ _ (key (imMap f)))

/-- The complexifications of the summands of `ℝ^Y` decompose `ℂ^Y`. -/
private theorem complexify_internal {ι : Type*} [DecidableEq ι]
    {W : ι → Subrepresentation (permRep G Y)}
    (hW : DirectSum.IsInternal fun i => (W i).toSubmodule) :
    DirectSum.IsInternal fun i => (complexify (W i)).asSubmodule :=
  complexify_internal_aux hW

/-- An `ℝ`-basis of `W` is a `ℂ`-basis of its complexification. -/
private theorem exists_basis_complexify (W : Subrepresentation (permRep G Y)) :
    ∃ b : Basis (Fin (finrank ℝ W.toSubmodule)) ℂ (complexify W).toSubmodule,
      ∀ i, ((b i : (complexify W).toSubmodule) : Y → ℂ)
        = ofR (finBasis ℝ W.toSubmodule i : EuclideanSpace ℝ Y) := by
  set w := finBasis ℝ W.toSubmodule
  let v : Fin (finrank ℝ W.toSubmodule) → (complexify W).toSubmodule := fun i =>
    ⟨ofR (w i).1, by
      change ofR (w i).1 ∈ complexify W
      rw [mem_complexify, reMap_ofR, imMap_ofR]; exact ⟨(w i).2, W.toSubmodule.zero_mem⟩⟩
  have hv : ∀ i, ((v i : (complexify W).toSubmodule) : Y → ℂ) = ofR (w i).1 := fun i => rfl
  have hre : ∀ c : Fin (finrank ℝ W.toSubmodule) → ℂ,
      ((∑ i, c i • v i : (complexify W).toSubmodule) : Y → ℂ)
        = ofR (∑ i, (c i).re • w i : W.toSubmodule).1
          + Complex.I • ofR (∑ i, (c i).im • w i : W.toSubmodule).1 := by
    intro c
    ext y
    simp only [Submodule.coe_sum, Submodule.coe_smul, hv, Finset.sum_apply, Pi.smul_apply,
      Pi.add_apply, map_sum, map_smul, ofR_apply, smul_eq_mul, Complex.real_smul]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Complex.re_add_im (c i)]
    ring
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 : ((∑ i, c i • v i : (complexify W).toSubmodule) : Y → ℂ) = 0 :=
      congrArg Subtype.val hc
    rw [hre] at h1
    have h2 := congrArg reMap h1
    have h3 := congrArg imMap h1
    have e1 : ∀ a b : EuclideanSpace ℝ Y, reMap (ofR a + Complex.I • ofR b) = a := by
      intro a b; ext y; simp [reMap_apply, ofR_apply]
    have e2 : ∀ a b : EuclideanSpace ℝ Y, imMap (ofR a + Complex.I • ofR b) = b := by
      intro a b; ext y; simp [imMap_apply, ofR_apply]
    rw [e1, map_zero] at h2
    rw [e2, map_zero] at h3
    have h4 := Fintype.linearIndependent_iff.1 w.linearIndependent _ (Subtype.ext h2) i
    have h5 := Fintype.linearIndependent_iff.1 w.linearIndependent _ (Subtype.ext h3) i
    exact Complex.ext h4 h5
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    rintro ⟨f, hf⟩ -
    have h1 : (⟨f, hf⟩ : (complexify W).toSubmodule) = ∑ i,
        ((w.repr ⟨reMap f, hf.1⟩ i : ℂ) + (w.repr ⟨imMap f, hf.2⟩ i : ℂ) * Complex.I) • v i := by
      apply Subtype.ext
      rw [hre]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, zero_add]
      rw [w.sum_repr, w.sum_repr]
      exact (re_add_im f).symm
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli hsp, fun i => by rw [Basis.mk_apply]⟩

private theorem complexify_isRealType (W : Subrepresentation (permRep G Y)) :
    IsRealType (complexify W).toRepresentation := by
  obtain ⟨b, hb⟩ := exists_basis_complexify W
  refine ⟨_, b, fun g i j => ?_⟩
  set w := finBasis ℝ W.toSubmodule
  have h1 : (complexify W).toRepresentation g (b j)
      = ∑ i, ((w.repr (W.toRepresentation g (w j)) i : ℝ) : ℂ) • b i := by
    apply Subtype.ext
    change permRepC G Y g (b j).1 = _
    rw [hb, ← ofR_permRep]
    have h2 : permRep G Y g (w j).1 = (∑ i, w.repr (W.toRepresentation g (w j)) i • w i :
        W.toSubmodule).1 := by rw [w.sum_repr]; rfl
    rw [h2, Submodule.coe_sum, map_sum, Submodule.coe_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Submodule.coe_smul, map_smul, hb]
    ext y
    simp
  rw [h1, map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, Complex.ofReal_im]

private theorem finrank_complexify (W : Subrepresentation (permRep G Y)) :
    finrank ℂ (complexify W).toSubmodule = finrank ℝ W.toSubmodule := by
  obtain ⟨b, -⟩ := exists_basis_complexify W
  rw [finrank_eq_card_basis b, Fintype.card_fin]

/-- A representation of real type does not map to a reducible complexification of an irreducible
real representation. -/
private theorem hom_eq_zero_of_realType {W : Subrepresentation (permRep G Y)} (hW : IsAtom W)
    (hWC : ¬ IsAtom (complexify W)) {T : Subrepresentation (permRepC G Y)}
    (hT : IsSimpleModule ℂ[G] T.asSubmodule) (hTr : IsRealType T.toRepresentation)
    (φ : T.asSubmodule →ₗ[ℂ[G]] (complexify W).asSubmodule) : φ = 0 := by
  classical
  obtain ⟨n, b, hb⟩ := hTr
  by_contra hφ
  have hinj : Function.Injective φ :=
    simple_injective (R := ℂ[G]) (N := T.asSubmodule) (N' := (complexify W).asSubmodule) hT φ hφ
  have hinj' : Function.Injective (linOf φ) := by
    intro v w hvw
    have h1 : φ ⟨v.1, v.2⟩ = φ ⟨w.1, w.2⟩ := Subtype.ext (congrArg Subtype.val hvw)
    exact Subtype.ext (congrArg Subtype.val (hinj h1))
  -- the dimension of `T` is smaller than that of `W`
  have hlt : n < finrank ℝ W.toSubmodule := by
    have h1 : finrank ℂ T.toSubmodule = n := by rw [finrank_eq_card_basis b, Fintype.card_fin]
    rw [← h1, ← finrank_complexify]
    refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj') fun h2 => hWC ?_
    have h3 : Function.Surjective (linOf φ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).1 hinj'
    have h4 : Function.Surjective φ := by
      intro w
      obtain ⟨v, hv⟩ := h3 ⟨w.1, w.2⟩
      exact ⟨⟨v.1, v.2⟩, Subtype.ext (congrArg Subtype.val hv)⟩
    rw [isAtom_asSubmodule]
    exact (LinearEquiv.ofBijective φ ⟨hinj, h4⟩).isSimpleModule_iff.1 hT
  -- a real `G`-equivariant map kills `T`
  have key : ∀ F : (Y → ℂ) →ₗ[ℝ] EuclideanSpace ℝ Y,
      (∀ g f, F (permRepC G Y g f) = permRep G Y g (F f)) →
      (∀ f ∈ complexify W, F f ∈ W) → ∀ i, F (linOf φ (b i)).1 = 0 := by
    intro F hFg hFW i
    let S : Submodule ℝ (EuclideanSpace ℝ Y) :=
      Submodule.span ℝ (Set.range fun i => F (linOf φ (b i)).1)
    have hSW : S ≤ W.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hFW _ (linOf φ (b i)).2
    have hSg : ∀ g, ∀ v ∈ S, permRep G Y g v ∈ S := by
      intro g v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        have h1 : (linOf φ (T.toRepresentation g (b j))).1 = permRepC G Y g (linOf φ (b j)).1 :=
          congrArg Subtype.val (linOf_equivariant φ g (b j))
        simp only
        rw [← hFg, ← h1, ← b.sum_repr (T.toRepresentation g (b j)), map_sum, Submodule.coe_sum,
          map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        have h2 : b.repr (T.toRepresentation g (b j)) i
            = (((b.repr (T.toRepresentation g (b j)) i).re : ℝ) : ℂ) :=
          Complex.ext rfl (hb g i j)
        rw [h2, map_smul, Submodule.coe_smul]
        have h3 : ∀ (c : ℝ) (f : Y → ℂ), (c : ℂ) • f = c • f := fun c f => by
          ext y; simp
        rw [h3, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    let S' : Subrepresentation (permRep G Y) := ⟨S, hSg⟩
    have hS' : S' ≤ W := hSW
    rcases hW.le_iff.1 hS' with h1 | h1
    · have h2 : F (linOf φ (b i)).1 ∈ S' := Submodule.subset_span ⟨i, rfl⟩
      rw [h1] at h2
      exact h2
    · exfalso
      have h2 : S = W.toSubmodule := congrArg Subrepresentation.toSubmodule h1
      have h3 : finrank ℝ S ≤ n := by
        have := finrank_range_le_card (R := ℝ) (fun i => F (linOf φ (b i)).1)
        rwa [Fintype.card_fin] at this
      rw [h2] at h3
      omega
  have h1 := key reMap reMap_permRepC (fun f hf => hf.1)
  have h2 := key imMap imMap_permRepC (fun f hf => hf.2)
  have h3 : linOf φ = 0 := by
    refine b.ext fun i => Subtype.ext ?_
    rw [← re_add_im (linOf φ (b i)).1, h1, h2, map_zero, smul_zero, add_zero]
    rfl
  apply hφ
  ext v
  exact congrArg Subtype.val (LinearMap.congr_fun h3 ⟨v.1, v.2⟩)

private theorem realPts_complexify (W : Subrepresentation (permRep G Y)) :
    realPts (complexify W) = W := by
  refine le_antisymm (realPts_le le_rfl) fun f hf => ?_
  rw [mem_realPts, mem_complexify, reMap_ofR, imMap_ofR]
  exact ⟨hf, W.toSubmodule.zero_mem⟩

private theorem complexify_mono {W W' : Subrepresentation (permRep G Y)} (h : W ≤ W') :
    complexify W ≤ complexify W' := fun _ hf => ⟨h hf.1, h hf.2⟩

/-- **Complexification of an irreducible real representation.**  Let `W` be a subrepresentation of
`ℝ^Y`.  Then `W ⊗ ℂ` is of real type.  Moreover `W` is irreducible if and only if `W ⊗ ℂ` is
irreducible, or `W ⊗ ℂ` is the direct sum of an irreducible subrepresentation `T`, which is not of
real type, and the conjugate of `T`. -/
theorem isIrreducible_iff_complexify {W : Subrepresentation (permRep G Y)} :
    IsRealType (complexify W).toRepresentation ∧
    (W.toRepresentation.IsIrreducible ↔
      (complexify W).toRepresentation.IsIrreducible ∨
      ∃ T : Subrepresentation (permRepC G Y), T.toRepresentation.IsIrreducible ∧
        ¬ IsRealType T.toRepresentation ∧ Disjoint T (conjRep T) ∧
        T ⊔ conjRep T = complexify W) := by
  refine ⟨complexify_isRealType W, ?_⟩
  constructor
  · intro hW
    have hWa := (isIrreducible_iff_isAtom W).1 hW
    by_cases h : IsAtom (complexify W)
    · exact Or.inl ((isIrreducible_iff_isAtom _).2 h)
    · obtain ⟨T, hT, hTW, -, -⟩ := exists_split hWa h
      obtain ⟨h1, h2⟩ := complexify_split hWa hT hTW fun h3 => h (h3 ▸ hT)
      refine Or.inr ⟨T, (isIrreducible_iff_isAtom T).2 hT, fun hr => ?_, h1, h2⟩
      have hs := isAtom_asSubmodule.1 hT
      have hle : T.asSubmodule ≤ (complexify W).asSubmodule := hTW
      have h3 := hom_eq_zero_of_realType hWa h hs hr (Submodule.inclusion hle)
      refine hT.1 (le_bot_iff.1 fun f hf => ?_)
      exact congrArg Subtype.val (LinearMap.congr_fun h3 ⟨f, hf⟩)
  · intro h
    have hne : complexify W ≠ ⊥ := by
      rcases h with h | ⟨T, hT, -, -, hTW⟩
      · exact ((isIrreducible_iff_isAtom _).1 h).1
      · exact fun h0 => ((isIrreducible_iff_isAtom _).1 hT).1
          (le_bot_iff.1 (le_sup_left.trans (hTW.trans h0).le))
    refine (isIrreducible_iff_isAtom W).2 ⟨fun h0 => hne ?_, fun W' hW' => ?_⟩
    · refine eq_bot_of_realPts (complexify_le_conj W) ?_
      rw [realPts_complexify, h0]
    · by_contra hW0
      have hS0 := complexify_ne_bot hW0
      have hSW : complexify W' ≤ complexify W := complexify_mono hW'.le
      have hlt : ¬ complexify W ≤ complexify W' := fun h1 => hW'.not_ge (by
        rw [← realPts_complexify W]; exact realPts_le h1)
      rcases h with h | ⟨T, hT, hTr, hd, hTW⟩
      · rcases ((isIrreducible_iff_isAtom _).1 h).le_iff.1 hSW with h1 | h1
        · exact hS0 h1
        · exact hlt h1.ge
      · have hTa := (isIrreducible_iff_isAtom _).1 hT
        have hTS : ¬ conjRep T ≤ complexify W' := fun h1 => hlt (by
          have h2 := conjRep_mono (h1.trans (complexify_le_conj W'))
          rw [conjRep_conjRep, conjRep_conjRep] at h2
          rw [← hTW]; exact sup_le h2 h1)
        let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := permRepC G Y)
        obtain ⟨φ⟩ := equiv_of_atoms (T := T.asSubmodule) (Q := (conjRep T).asSubmodule)
          (S := (complexify W').asSubmodule) ((OrderIso.isAtom_iff e T).2 hTa)
          ((OrderIso.isAtom_iff e _).2 (conjRep_isAtom hTa)) (hd.map_orderIso e)
          (fun h1 => hS0 ((map_eq_bot_iff e).1 h1))
          (by rw [← asSubmodule_sup, hTW]; exact hSW) hTS
        exact hTr ((congr_of_hom φ.toLinearMap φ.bijective).1 (complexify_isRealType W'))

end Complexify

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification
