/- GID: D5/S3/Combinatorics/SpectralGraph/VisibleDimension/ConstituentTypes
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/VisibleDimension/ConstituentTypes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The real length of a permutation action from the types of its complex constituents. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.SimpleModule.Basic
import D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification

/-!
# The number of irreducible real summands through complex constituents

Let a group `G` act on a finite set `Y` and decompose `ℂ^Y` into irreducible complex
representations.  Each irreducible real summand of `ℝ^Y` contributes one summand of real type or two
conjugate summands that are not of real type.  Counting simple summands with a property that is
invariant under isomorphism does not depend on the decomposition, so `ℓ(G,Y)` is the number of
summands of real type plus half the number of the others.  Conjugate characters occur equally often,
and characters of quaternionic type occur an even number of times.

For a transitive action the orthogonality relations express the multiplicity of an irreducible
representation `E` as the dimension of the space of vectors fixed by a point stabiliser (Frobenius
reciprocity).  For a regular action this is the dimension of `E`.  The group may be infinite: it
acts through a finite group of permutations of `Y`.  If the kernel of the action is trivial on `E`,
then `E` is a representation of that finite group.  Otherwise no constituent has the character of
`E`, because traces separate the operators of an irreducible representation, and the vectors fixed
by the kernel form a proper subrepresentation, which is `0`.
-/

set_option autoImplicit false

open Module

namespace D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes

open SpectralDecomposition IrreducibleLength Complexification

open private isIrreducible_iff_isAtom from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.IrreducibleLength

open private length_iSup_of_indep IsRealType.congr IsRealType.character_real congr_of_hom
  permRepC_apply mem_conjRep conjRep_isAtom isAtom_asSubmodule asSubmodule_sup complexify_split
  exists_split length_complexify complexify_internal complexify_isRealType hom_eq_zero_of_realType
  from
  D5.S3.Combinatorics.SpectralGraph.VisibleDimension.Complexification

/-! ### Simple submodules with a given property -/

section Constituents

open Finset

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The sum of all simple submodules with the property `Q`. -/
private def simpleSum (Q : Submodule R M → Prop) : Submodule R M :=
  ⨆ T : {T : Submodule R M // IsSimpleModule R T ∧ Q T}, T.1

private theorem simpleSum_eq {α : Type*} [Finite α] [DecidableEq α] {U : α → Submodule R M}
    (hU : DirectSum.IsInternal U) (Q : Submodule R M → Prop) (q : α → Prop)
    (h1 : ∀ a, q a → U a ≤ simpleSum Q)
    (h2 : ∀ a, ¬ q a → ∀ T : Submodule R M, IsSimpleModule R T → Q T →
      ∀ φ : T →ₗ[R] U a, φ = 0) :
    simpleSum Q = ⨆ a : {a // q a}, U a.1 := by
  have : Fintype α := Fintype.ofFinite α
  apply le_antisymm
  · refine iSup_le fun T t ht => ?_
    let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU
    let π : ∀ a, M →ₗ[R] U a := fun a =>
      (DirectSum.component R α (fun a => U a) a).comp e.symm.toLinearMap
    have hsum : t = ∑ a, (π a t : M) := by
      have h4 : e (e.symm t) = e (∑ a, DirectSum.of (fun a => U a) a ((e.symm t) a)) := by
        rw [DirectSum.sum_univ_of]
      rw [e.apply_symm_apply, map_sum] at h4
      refine h4.trans (Finset.sum_congr rfl fun a _ => ?_)
      exact DirectSum.coeLinearMap_of U a _
    rw [hsum]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : q a
    · exact Submodule.mem_iSup_of_mem (p := fun a : {a // q a} => U a.1) ⟨a, ha⟩ (π a t).2
    · have h4 := h2 a ha T.1 T.2.1 T.2.2 ((π a).comp T.1.subtype)
      have h5 : π a t = 0 := LinearMap.congr_fun h4 ⟨t, ht⟩
      rw [h5]; exact zero_mem _
  · exact iSup_le fun a => h1 a.1 a.2

private theorem le_simpleSum {Q : Submodule R M → Prop} {T : Submodule R M} (h : IsSimpleModule R T)
    (hQ : Q T) : T ≤ simpleSum Q :=
  le_iSup (fun T : {T : Submodule R M // IsSimpleModule R T ∧ Q T} => T.1) ⟨T, h, hQ⟩

private theorem length_simpleSum {α : Type*} [Fintype α] [DecidableEq α] {U : α → Submodule R M}
    (hU : DirectSum.IsInternal U) (Q : Submodule R M → Prop) (q : α → Prop) [DecidablePred q]
    (h1 : ∀ a, q a → U a ≤ simpleSum Q)
    (h2 : ∀ a, ¬ q a → ∀ T : Submodule R M, IsSimpleModule R T → Q T →
      ∀ φ : T →ₗ[R] U a, φ = 0) (n : ℕ) (h3 : ∀ a, q a → Module.length R (U a) = n) :
    Module.length R (simpleSum Q) = (n * #{a | q a} : ℕ) := by
  have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top U).1 hU).1
  rw [simpleSum_eq hU Q q h1 h2]
  refine (length_iSup_of_indep (U := fun a : {a // q a} => U a.1)
    (hind.comp Subtype.val_injective)).trans ?_
  rw [sum_congr rfl fun a _ => h3 a.1 a.2, sum_const, card_univ, Fintype.card_subtype, nsmul_eq_mul,
    mul_comm, Nat.cast_mul]

/-- The number of summands with an isomorphism-invariant property `Q` is the same in all
decompositions into simple submodules. -/
private theorem card_filter_simple {α : Type*} [Fintype α] [DecidableEq α] {U : α → Submodule R M}
    (hU : DirectSum.IsInternal U) (hs : ∀ a, IsSimpleModule R (U a)) (Q : Submodule R M → Prop)
    (hQ : ∀ N N' : Submodule R M, (N ≃ₗ[R] N') → Q N → Q N') [DecidablePred fun a => Q (U a)] :
    (#{a | Q (U a)} : ℕ∞) = Module.length R (simpleSum Q) := by
  rw [length_simpleSum hU Q (fun a => Q (U a)) (fun a ha => le_simpleSum (hs a) ha) ?_ 1
    (fun a _ => by rw [Module.length_eq_one_iff.2 (hs a)]; rfl), one_mul]
  intro a ha T hT hQT φ
  have := hs a
  refine φ.bijective_or_eq_zero.resolve_left fun hb => ha ?_
  exact hQ _ _ (LinearEquiv.ofBijective φ hb) hQT

private theorem length_eq_sum_internal {α : Type*} [Fintype α] [DecidableEq α]
    {U : α → Submodule R M}
    (hU : DirectSum.IsInternal U) : Module.length R M = ∑ a, Module.length R (U a) := by
  have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top U).1 hU
  rw [← Module.length_top, ← h.2, length_iSup_of_indep h.1]

private theorem length_eq_card_of_simple {α : Type*} [Fintype α] [DecidableEq α]
    {U : α → Submodule R M}
    (hU : DirectSum.IsInternal U) (hs : ∀ a, IsSimpleModule R (U a)) :
    Module.length R M = Fintype.card α := by
  rw [length_eq_sum_internal hU]
  simp

/-- Homomorphisms into the sum of two disjoint submodules. -/
private theorem hom_sup_eq_zero {T T' P : Submodule R M} (h : Disjoint T T')
    (h1 : ∀ φ : P →ₗ[R] T, φ = 0) (h2 : ∀ φ : P →ₗ[R] T', φ = 0)
    (φ : P →ₗ[R] (T ⊔ T' : Submodule R M)) : φ = 0 := by
  let f : T × T' →ₗ[R] M := T.subtype.coprod T'.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ hab
    have h3 : (a : M) + b = 0 := by simpa [f] using hab
    have h4 : (a : M) ∈ T' := by rw [eq_neg_of_add_eq_zero_left h3]; exact neg_mem b.2
    have h5 : (a : M) = 0 := Submodule.disjoint_def.1 h _ a.2 h4
    rw [h5, zero_add] at h3
    exact Prod.ext (Subtype.ext h5) (Subtype.ext h3)
  have hr : LinearMap.range f = T ⊔ T' := (Submodule.sup_eq_range T T').symm
  let e : (T × T') ≃ₗ[R] (T ⊔ T' : Submodule R M) :=
    (LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hr)
  have h3 := h1 ((LinearMap.fst R T T').comp (e.symm.toLinearMap.comp φ))
  have h4 := h2 ((LinearMap.snd R T T').comp (e.symm.toLinearMap.comp φ))
  ext p
  have h5 : e.symm (φ p) = 0 := Prod.ext (LinearMap.congr_fun h3 p) (LinearMap.congr_fun h4 p)
  have h6 : φ p = 0 := by rw [← e.apply_symm_apply (φ p), h5, map_zero]
  rw [h6]; rfl

private theorem exists_simple_decomposition [IsSemisimpleModule R M] [IsNoetherian R M] :
    ∃ (n : ℕ) (U : Fin n → Submodule R M),
      DirectSum.IsInternal U ∧ ∀ i, IsSimpleModule R (U i) := by
  classical
  obtain ⟨s, hs1, hs2, hs3⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R M
  have hfin : s.Finite := WellFoundedGT.finite_of_sSupIndep hs1
  have : Fintype s := hfin.fintype
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨_, fun i => (e i).1, ?_, fun i => hs3 _ (e i).2⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨((sSupIndep_iff s).1 hs1).comp e.injective, ?_⟩
  rw [← hs2, sSup_eq_iSup']
  exact e.iSup_comp (g := fun m : s => (m : Submodule R M))

private theorem simple_eq_zero {N N' : Submodule R M} (h : IsSimpleModule R N)
    (h' : IsSimpleModule R N')
    (φ : N →ₗ[R] N') (hφ : ¬ Function.Bijective φ) : φ = 0 :=
  φ.bijective_or_eq_zero.resolve_left hφ

end Constituents

/-! ### The number `ℓ(G,Y)` through the types of the complex irreducible constituents -/

section Types

open Finset
open scoped ComplexConjugate MonoidAlgebra

variable {G : Type*} [Group G] {Y : Type*} [MulAction G Y]

/-- The matrices of the conjugate representation are the conjugate matrices. -/
private theorem exists_basis_conj (T : Subrepresentation (permRepC G Y)) {n : ℕ}
    (b : Basis (Fin n) ℂ T.toSubmodule) :
    ∃ b' : Basis (Fin n) ℂ (conjRep T).toSubmodule, ∀ g i j,
      b'.repr ((conjRep T).toRepresentation g (b' j)) i
        = conj (b.repr (T.toRepresentation g (b j)) i) := by
  let c : (conjRep T).toSubmodule → T.toSubmodule := fun v => ⟨fun y => conj (v.1 y), v.2⟩
  have hmem : ∀ v : T.toSubmodule, (fun y => conj (v.1 y)) ∈ conjRep T := fun v => by
    rw [mem_conjRep]
    simp only [Complex.conj_conj]
    exact v.2
  let c' : T.toSubmodule → (conjRep T).toSubmodule := fun v => ⟨fun y => conj (v.1 y), hmem v⟩
  have hcc' : ∀ v, c (c' v) = v := fun v => Subtype.ext (funext fun y => Complex.conj_conj _)
  have hc'c : ∀ v, c' (c v) = v := fun v => Subtype.ext (funext fun y => Complex.conj_conj _)
  have hadd : ∀ v w, c (v + w) = c v + c w := fun v w =>
    Subtype.ext (funext fun y => map_add _ _ _)
  have hsmul : ∀ (a : ℂ) v, c (a • v) = conj a • c v := fun a v =>
    Subtype.ext (funext fun y => map_mul _ _ _)
  let E : (conjRep T).toSubmodule ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i => conj (b.repr (c v) i)
      map_add' := fun v w => by
        funext i
        rw [hadd, map_add, Finsupp.add_apply, map_add]; rfl
      map_smul' := fun a v => by
        funext i
        rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Complex.conj_conj]; rfl
      invFun := fun x => c' (∑ i, conj (x i) • b i)
      left_inv := fun v => by
        simp only [Complex.conj_conj]
        rw [b.sum_repr, hc'c]
      right_inv := fun x => by
        funext i
        change conj (b.repr (c (c' (∑ i, conj (x i) • b i))) i) = x i
        rw [hcc', b.repr_sum_self, Complex.conj_conj] }
  have hE : ∀ v i, E v i = conj (b.repr (c v) i) := fun _ _ => rfl
  refine ⟨Basis.ofEquivFun E, fun g i j => ?_⟩
  have h1 : c (Basis.ofEquivFun E j) = b j := by
    apply b.repr.injective
    ext i
    have h2 : E (Basis.ofEquivFun E j) i = (Pi.single j 1 : Fin n → ℂ) i := by
      rw [Basis.coe_ofEquivFun, E.apply_symm_apply]
    rw [hE] at h2
    have h3 := congrArg conj h2
    rw [Complex.conj_conj] at h3
    rw [h3, Basis.repr_self, Pi.single_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have h2 : c ((conjRep T).toRepresentation g (Basis.ofEquivFun E j))
      = T.toRepresentation g (c (Basis.ofEquivFun E j)) := rfl
  rw [Basis.ofEquivFun_repr_apply, hE, h2, h1]

private theorem conjRep_character [Finite Y] (T : Subrepresentation (permRepC G Y)) (g : G) :
    (conjRep T).toRepresentation.character g = conj (T.toRepresentation.character g) := by
  have : Fintype Y := Fintype.ofFinite Y
  obtain ⟨b', hb'⟩ := exists_basis_conj T (finBasis ℂ T.toSubmodule)
  rw [Representation.character, Representation.character, LinearMap.trace_eq_matrix_trace ℂ b',
    LinearMap.trace_eq_matrix_trace ℂ (finBasis ℂ T.toSubmodule), Matrix.trace, Matrix.trace,
    map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  exact hb' g i i

/-- Conjugating the summands of a decomposition of `ℂ^Y` gives a decomposition. -/
private theorem conjRep_internal {ι : Type*} [DecidableEq ι]
    {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule) :
    DirectSum.IsInternal fun i => (conjRep (V i)).toSubmodule := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hV ⊢
  constructor
  · have h0 := hV.1
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at h0 ⊢
    intro s v hv hs i hi
    have h1 := h0 s (fun i y => conj (v i y)) (fun i hi => hv i hi) (by
      funext y
      have h2 := congrArg conj (congrFun hs y)
      rw [Finset.sum_apply, map_sum] at h2
      rw [Finset.sum_apply, h2]; exact map_zero _) i hi
    funext y
    have h2 := congrArg conj (congrFun h1 y)
    rw [Complex.conj_conj] at h2
    rw [h2]; exact map_zero _
  · rw [eq_top_iff]
    intro f _
    have key : ∀ f ∈ ⨆ i, (V i).toSubmodule,
        (fun y => conj (f y)) ∈ ⨆ i, (conjRep (V i)).toSubmodule := by
      intro f hf
      refine Submodule.iSup_induction (fun i => (V i).toSubmodule)
        (motive := fun f => (fun y => conj (f y)) ∈ ⨆ i, (conjRep (V i)).toSubmodule) hf ?_ ?_ ?_
      · intro i v hv
        refine Submodule.mem_iSup_of_mem i ?_
        change (fun y => conj (v y)) ∈ conjRep (V i)
        rw [mem_conjRep]
        simp only [Complex.conj_conj]
        exact hv
      · have h : (fun y => conj ((0 : Y → ℂ) y)) = 0 := by funext y; exact map_zero _
        rw [h]; exact zero_mem _
      · intro v w hv hw
        have h : (fun y => conj ((v + w) y)) = (fun y => conj (v y)) + fun y => conj (w y) := by
          funext y; exact map_add _ _ _
        rw [h]; exact add_mem hv hw
    have h := key (fun y => conj (f y)) (by rw [hV.2]; trivial)
    simp only [Complex.conj_conj] at h
    exact h

private theorem ncard_eq_card_filter {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    {i | p i}.ncard = #{i | p i} := by
  rw [← Set.ncard_coe_finset]; simp

private theorem irreducible_simple {T : Subrepresentation (permRepC G Y)}
    (h : T.toRepresentation.IsIrreducible) : IsSimpleModule ℂ[G] T.asSubmodule :=
  isAtom_asSubmodule.1 ((isIrreducible_iff_isAtom T).1 h)

/-- A decomposition into irreducible subrepresentations is finite. -/
private theorem finite_index [Finite Y] {ι : Type*} [DecidableEq ι]
    {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (hirr : ∀ i, (V i).toRepresentation.IsIrreducible) : Finite ι :=
  WellFoundedGT.finite_of_iSupIndep
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 hV).1 fun i h =>
      ((isIrreducible_iff_isAtom _).1 (hirr i)).1 (Subrepresentation.toSubmodule_injective h)

/-- **Conjugate characters.**  In every decomposition of `ℂ^Y` into irreducible representations the
characters `χ` and `χ̄` have the same multiplicity. -/
private theorem ncard_character_conj [Finite Y] {ι : Type*} [Finite ι] [DecidableEq ι]
    {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (hirr : ∀ i, (V i).toRepresentation.IsIrreducible) (χ : G → ℂ) :
    {i | (V i).toRepresentation.character = fun g => conj (χ g)}.ncard
      = {i | (V i).toRepresentation.character = χ}.ncard := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let Q : Submodule ℂ[G] (permRepC G Y).asModule → Prop := fun N =>
    (Subrepresentation.ofSubmodule' N).toRepresentation.character = χ
  have hQ : ∀ N N' : Submodule ℂ[G] (permRepC G Y).asModule, (N ≃ₗ[ℂ[G]] N') → Q N → Q N' :=
    fun N N' e h => (congr_of_hom (N := Subrepresentation.ofSubmodule' N)
      (N' := Subrepresentation.ofSubmodule' N') e.toLinearMap e.bijective).2.symm.trans h
  have h1 := card_filter_simple (U := fun i => (V i).asSubmodule) hV
    (fun i => irreducible_simple (hirr i)) Q hQ
  have h2 := card_filter_simple (U := fun i => (conjRep (V i)).asSubmodule) (conjRep_internal hV)
    (fun i => isAtom_asSubmodule.1 (conjRep_isAtom ((isIrreducible_iff_isAtom _).1 (hirr i)))) Q hQ
  have h3 := h2.trans h1.symm
  have h4 : #{i | Q (conjRep (V i)).asSubmodule} = #{i | Q (V i).asSubmodule} := by
    exact_mod_cast h3
  rw [ncard_eq_card_filter, ncard_eq_card_filter]
  refine Eq.trans (congrArg card (filter_congr fun i _ => ?_)) h4
  change _ ↔ (conjRep (V i)).toRepresentation.character = χ
  constructor
  · intro h; funext g; rw [conjRep_character, h, Complex.conj_conj]
  · intro h; funext g; rw [← h, conjRep_character, Complex.conj_conj]

/-- The finite group of permutations of `Y` that are given by elements of `G`. -/
private abbrev permImage (G Y : Type*) [Group G] [MulAction G Y] : Subgroup (Equiv.Perm Y) :=
  (MulAction.toPermHom G Y).range

/-- A subrepresentation of `ℂ^Y`, regarded as a subrepresentation for the group of permutations. -/
private def toImage (T : Subrepresentation (permRepC G Y)) :
    Subrepresentation (permRepC (permImage G Y) Y) :=
  ⟨T.toSubmodule, by rintro ⟨_, g, rfl⟩ v hv; exact T.apply_mem_toSubmodule g hv⟩

private theorem toImage_isAtom {T : Subrepresentation (permRepC G Y)} (hT : IsAtom T) :
    IsAtom (toImage T) := by
  refine ⟨fun h0 => hT.1 ?_, fun S hS => ?_⟩
  · have h1 : (toImage T).toSubmodule = (⊥ : Submodule ℂ (Y → ℂ)) := by rw [h0]; rfl
    exact Subrepresentation.toSubmodule_injective h1
  · let S' : Subrepresentation (permRepC G Y) := ⟨S.toSubmodule, fun g v hv =>
      S.apply_mem_toSubmodule ⟨MulAction.toPermHom G Y g, g, rfl⟩ hv⟩
    have h1 : S' < T := hS
    have h2 := hT.2 S' h1
    have h3 : S'.toSubmodule = (⊥ : Submodule ℂ (Y → ℂ)) := by rw [h2]; rfl
    exact Subrepresentation.toSubmodule_injective h3

/-- Irreducible constituents of `ℂ^Y` with the same character have the same type. -/
private theorem isRealType_of_character_eq [Finite Y] {T T' : Subrepresentation (permRepC G Y)}
    (hT : IsAtom T) (hT' : IsAtom T')
    (h : T.toRepresentation.character = T'.toRepresentation.character)
    (hr : IsRealType T.toRepresentation) : IsRealType T'.toRepresentation := by
  classical
  let H := permImage G Y
  have : Fintype H := Fintype.ofFinite H
  have : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  let σ := (toImage T).toRepresentation
  let σ' := (toImage T').toRepresentation
  have i1 : σ.IsIrreducible := (isIrreducible_iff_isAtom _).2 (toImage_isAtom hT)
  have i2 : σ'.IsIrreducible := (isIrreducible_iff_isAtom _).2 (toImage_isAtom hT')
  have hchar : σ.character = σ'.character := by
    funext ⟨_, g, rfl⟩
    exact congrFun h g
  have h1 := Representation.char_orthonormal σ σ
  have h2 := Representation.char_orthonormal σ' σ
  rw [ite_eq_left ⟨Representation.Equiv.refl _⟩, hchar] at h1
  rw [hchar, h1] at h2
  have h3 : Nonempty (σ.Equiv σ') := by
    by_contra h3
    rw [ite_eq_right h3] at h2
    exact one_ne_zero h2
  obtain ⟨φ⟩ := h3
  refine IsRealType.congr (ρ' := T'.toRepresentation) φ.toLinearEquiv (fun g v => ?_) hr
  exact LinearMap.congr_fun (φ.isIntertwining' ⟨MulAction.toPermHom G Y g, g, rfl⟩) v

/-- An irreducible representation of a finite group is finite-dimensional. -/
private theorem finiteDimensional_of_irreducible [Finite G] {E : Type*} [AddCommGroup E]
    [Module ℂ E] (ρ : Representation ℂ G E) (hρ : ρ.IsIrreducible) : FiniteDimensional ℂ E := by
  have hne : ∃ v : E, v ≠ 0 := by
    by_contra h
    push Not at h
    have : (⊥ : Subrepresentation ρ) = ⊤ := by
      apply SetLike.ext
      intro v
      rw [h v]
      exact ⟨fun _ => trivial, fun _ => Submodule.zero_mem _⟩
    exact bot_ne_top this
  obtain ⟨v, hv⟩ := hne
  let S : Subrepresentation ρ := ⟨Submodule.span ℂ (Set.range fun g => ρ g v), by
    intro g w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      refine Submodule.subset_span ⟨g * h, ?_⟩
      simp only [map_mul, Module.End.mul_apply]
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx⟩
  have hvS : v ∈ S := Submodule.subset_span ⟨1, by simp only [map_one, Module.End.one_apply]⟩
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun h => hv (by
    rw [h] at hvS; exact hvS)
  have h1 : Submodule.span ℂ (Set.range fun g => ρ g v) = ⊤ :=
    congrArg Subrepresentation.toSubmodule hS
  exact ⟨by rw [← h1]; exact Submodule.fg_span (Set.finite_range _)⟩

/-- Multiplicities in `ℂ^Y` for a transitive action of a finite group. -/
private theorem ncard_character_eq_finrank_of_finite [Finite G] [MulAction.IsPretransitive G Y]
    (y : Y) {ι : Type*} [DecidableEq ι] {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (hirr : ∀ i, (V i).toRepresentation.IsIrreducible)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E) (hρ : ρ.IsIrreducible) :
    {i | (V i).toRepresentation.character = ρ.character}.ncard
      = finrank ℂ (Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype)) := by
  classical
  have : Finite Y := Finite.of_surjective _ (MulAction.surjective_smul G y)
  have : Fintype Y := Fintype.ofFinite Y
  have := finite_index hV hirr
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype G := Fintype.ofFinite G
  have hG0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG0
  have hfd := finiteDimensional_of_irreducible ρ hρ
  let S := MulAction.stabilizer G y
  have hS0 : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have : Invertible (Nat.card S : ℂ) := invertibleOfNonzero hS0
  have hcard : (Nat.card G : ℂ) = Fintype.card Y * Nat.card S := by
    rw [← S.index_mul_card, MulAction.index_stabilizer_of_transitive, Nat.card_eq_fintype_card,
      Nat.cast_mul]
  -- the character of `ℂ^Y` counts fixed points
  have htr : ∀ g : G, ∑ i, (V i).toRepresentation.character g
      = ∑ z : Y, if g⁻¹ • z = z then 1 else 0 := by
    intro g
    have h1 : LinearMap.trace ℂ (Y → ℂ) (permRepC G Y g)
        = ∑ i, (V i).toRepresentation.character g :=
      LinearMap.trace_eq_sum_trace_restrict hV fun i => (V i).apply_mem_toSubmodule g
    rw [← h1, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace]
    refine sum_congr rfl fun z _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
      permRepC_apply, Pi.single_apply]
  have hkey : ∀ i, (Nat.card G : ℂ)⁻¹ * ∑ g : G, (V i).toRepresentation.character g
      * ρ.character g⁻¹ = if (V i).toRepresentation.character = ρ.character then 1 else 0 := by
    intro i
    have := hirr i
    split_ifs with h
    · rw [h, Representation.char_orthonormal ρ ρ, ite_eq_left ⟨Representation.Equiv.refl _⟩]
    · rw [Representation.char_orthonormal, ite_eq_right]
      rintro ⟨φ⟩
      exact h (Representation.char_iso φ).symm
  -- all stabilisers contribute equally
  have hstab : ∀ z : Y, ∑ g : G, (if g • z = z then ρ.character g else 0)
      = ∑ g : G, if g • y = y then ρ.character g else 0 := by
    intro z
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G y z
    refine (Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ fun g => ?_).symm
    change _ = if (h * g * h⁻¹) • h • y = h • y then ρ.character (h * g * h⁻¹) else 0
    rw [Representation.char_conj, smul_smul, inv_mul_cancel_right, mul_smul, smul_left_cancel_iff]
  have hinv : ∑ g : G, (if g • y = y then ρ.character g else 0)
      = Nat.card S * (finrank ℂ (Representation.invariants (ρ.comp S.subtype)) : ℂ) := by
    rw [← Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp S.subtype),
      mul_inv_cancel_left₀ hS0, ← sum_filter]
    exact sum_subtype _ (fun g => by simp [S, MulAction.mem_stabilizer_iff]) _
  have h1 : (({i | (V i).toRepresentation.character = ρ.character}.ncard : ℕ) : ℂ)
      = (finrank ℂ (Representation.invariants (ρ.comp S.subtype)) : ℂ) := by
    rw [ncard_eq_card_filter, card_filter]
    push_cast
    rw [← sum_congr rfl fun i _ => hkey i, ← mul_sum, sum_comm]
    have h2 : ∑ g : G, ∑ i, (V i).toRepresentation.character g * ρ.character g⁻¹
        = ∑ z : Y, ∑ g : G, if g • z = z then ρ.character g else 0 := by
      rw [sum_comm (s := (univ : Finset Y)), ← Equiv.sum_comp (Equiv.inv G)]
      refine sum_congr rfl fun g _ => ?_
      rw [← sum_mul, htr, sum_mul]
      exact sum_congr rfl fun z _ => by rw [ite_mul, one_mul, zero_mul, Equiv.inv_apply, inv_inv]
    rw [h2, sum_congr rfl fun z _ => hstab z, sum_const, card_univ, hinv, nsmul_eq_mul,
      ← mul_assoc (Fintype.card Y : ℂ), ← hcard, inv_mul_cancel_left₀ hG0]
  exact_mod_cast h1

/-- **Traces separate operators.**  If `T` is an endomorphism of a finite-dimensional irreducible
complex representation and `tr (ρ(g) T) = 0` for all `g`, then `T = 0`, because the operators `ρ(g)`
span all endomorphisms. -/
private theorem eq_zero_of_trace {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (ρ : Representation ℂ G E) (hρ : ρ.IsIrreducible) (T : E →ₗ[ℂ] E)
    (h : ∀ g, LinearMap.trace ℂ E (ρ g ∘ₗ T) = 0) : T = 0 := by
  classical
  have hall : ∀ a : ℂ[G], LinearMap.trace ℂ E (ρ.asAlgebraHom a ∘ₗ T) = 0 := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => rw [Representation.asAlgebraHom_of]; exact h g
    | add a b ha hb => rw [map_add, LinearMap.add_comp, map_add, ha, hb, add_zero]
    | smul c a ha => rw [map_smul, LinearMap.smul_comp, map_smul, ha, smul_zero]
  -- by the density theorem every endomorphism comes from the group algebra
  have hsurj : ∀ f : E →ₗ[ℂ] E, ∃ a : ℂ[G], ρ.asAlgebraHom a = f := by
    intro f
    let f' : Module.End (Module.End ℂ[G] ρ.asModule) ρ.asModule :=
      { toFun := fun v => ρ.asModuleEquiv.symm (f (ρ.asModuleEquiv v))
        map_add' := fun v w => by simp only [map_add]
        map_smul' := fun s v => by
          have hb : Function.Bijective (algebraMap ℂ (Module.End ℂ[G] ρ.asModule)) :=
            IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ
          obtain ⟨c, rfl⟩ := hb.2 s
          simp }
    obtain ⟨s, hs⟩ := (inferInstance : Module.Finite ℂ ρ.asModule).fg_top
    obtain ⟨a, ha⟩ := jacobson_density (R := ℂ[G]) f' s
    refine ⟨a, ?_⟩
    have key : ρ.asModuleEquiv.symm.toLinearMap ∘ₗ ρ.asAlgebraHom a ∘ₗ ρ.asModuleEquiv.toLinearMap
        = ρ.asModuleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ ρ.asModuleEquiv.toLinearMap := by
      refine LinearMap.ext_on_range (v := ((↑) : s → ρ.asModule)) (by simpa using hs) ?_
      rintro ⟨m, hm⟩
      change ρ.asModuleEquiv.symm (ρ.asAlgebraHom a (ρ.asModuleEquiv m)) = f' m
      rw [ha m hm, ← Representation.asModuleEquiv_map_smul, LinearEquiv.symm_apply_apply]
    ext v
    have := LinearMap.congr_fun key (ρ.asModuleEquiv.symm v)
    simpa using this
  let b := finBasis ℂ E
  apply (LinearMap.toMatrix b b).injective
  rw [map_zero, Matrix.ext_iff_trace_mul_left]
  intro x
  obtain ⟨a, ha⟩ := hsurj ((LinearMap.toMatrix b b).symm x)
  have h1 := hall a
  rw [ha, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_comp b b b,
    LinearEquiv.apply_symm_apply] at h1
  rw [h1, Matrix.mul_zero, Matrix.trace_zero]

/-- If the kernel of the action is trivial on `E`, the multiplicity of `E` is computed in the finite
group of permutations. -/
private theorem ncard_character_eq_finrank_of_ker [Finite Y] [MulAction.IsPretransitive G Y]
    (y : Y) {ι : Type*} [DecidableEq ι] {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (hirr : ∀ i, (V i).toRepresentation.IsIrreducible)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E) (hρ : ρ.IsIrreducible)
    (hK : ∀ k ∈ (MulAction.toPermHom G Y).ker, ρ k = 1) :
    {i | (V i).toRepresentation.character = ρ.character}.ncard
      = finrank ℂ (Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype)) := by
  let π := MulAction.toPermHom G Y
  let σ : Representation ℂ (permImage G Y) E :=
    (QuotientGroup.lift π.ker ρ hK).comp (QuotientGroup.quotientKerEquivRange π).symm.toMonoidHom
  have hσ : ∀ g, σ ⟨π g, g, rfl⟩ = ρ g := by
    intro g
    have h1 : (QuotientGroup.quotientKerEquivRange π).symm ⟨π g, g, rfl⟩ = (g : G ⧸ π.ker) := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change QuotientGroup.lift π.ker ρ hK ((QuotientGroup.quotientKerEquivRange π).symm _) = _
    rw [h1]; rfl
  have : MulAction.IsPretransitive (permImage G Y) Y := ⟨fun a b => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a b
    exact ⟨⟨π g, g, rfl⟩, hg⟩⟩
  have hσi : σ.IsIrreducible := by
    have hn : Nontrivial (Subrepresentation σ) := by
      refine ⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤) ?_⟩
      exact Subrepresentation.toSubmodule_injective
        (congrArg (Subrepresentation.toSubmodule (ρ := σ)) h)
    refine ⟨fun S => ?_⟩
    let S' : Subrepresentation ρ := ⟨S.toSubmodule, fun g v hv => by
      rw [← hσ]; exact S.apply_mem_toSubmodule _ hv⟩
    exact (eq_bot_or_eq_top S').imp
      (fun h => Subrepresentation.toSubmodule_injective
        (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) h))
      (fun h => Subrepresentation.toSubmodule_injective
        (congrArg (Subrepresentation.toSubmodule (ρ := ρ)) h))
  have h := ncard_character_eq_finrank_of_finite y (V := fun i => toImage (V i)) hV
    (fun i => (isIrreducible_iff_isAtom _).2
      (toImage_isAtom ((isIrreducible_iff_isAtom _).1 (hirr i)))) σ hσi
  have h1 : {i | (V i).toRepresentation.character = ρ.character}
      = {i | (toImage (V i)).toRepresentation.character = σ.character} := by
    ext i
    constructor
    · intro h
      funext ⟨_, g, rfl⟩
      refine (congrFun h g).trans ?_
      rw [Representation.character, Representation.character, hσ]
    · intro h
      funext g
      refine (congrFun h ⟨π g, g, rfl⟩).trans ?_
      rw [Representation.character, Representation.character, hσ]
  have h2 : Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype)
      = Representation.invariants (σ.comp (MulAction.stabilizer (permImage G Y) y).subtype) := by
    ext v
    constructor
    · rintro hv ⟨⟨_, g, rfl⟩, hg⟩
      exact (LinearMap.congr_fun (hσ g) v).trans (hv ⟨g, hg⟩)
    · rintro hv ⟨g, hg⟩
      exact (LinearMap.congr_fun (hσ g) v).symm.trans (hv ⟨⟨π g, g, rfl⟩, hg⟩)
  rw [h1, h, h2]

/-- If an element `k` of the kernel of the action is not trivial on `E`, no constituent of `ℂ^Y` has
the character of `E`. -/
private theorem character_ne_of_ker {T : Subrepresentation (permRepC G Y)} [Finite Y]
    (hT : IsAtom T) {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E)
    (hρ : ρ.IsIrreducible) {k : G} (hk : k ∈ (MulAction.toPermHom G Y).ker) (hk1 : ρ k ≠ 1) :
    T.toRepresentation.character ≠ ρ.character := by
  intro hi
  have hfd : FiniteDimensional ℂ E := by
    by_contra hfd
    have h1 := congrFun hi 1
    have h0 : ρ.character 1 = 0 := by
      rw [Representation.character, LinearMap.trace, dite_eq_right]
      · rfl
      · rintro ⟨s, ⟨b⟩⟩
        exact hfd (Module.Finite.of_basis b)
    rw [h0, Representation.char_one] at h1
    have h3 : finrank ℂ T.toSubmodule = 0 := by exact_mod_cast h1
    exact hT.1 (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.1 h3))
  refine hk1 (sub_eq_zero.1 (eq_zero_of_trace ρ hρ (ρ k - 1) fun g => ?_))
  have h1 : ρ g ∘ₗ (ρ k - 1) = ρ (g * k) - ρ g := by
    rw [map_mul, LinearMap.comp_sub]; rfl
  rw [h1, map_sub, sub_eq_zero]
  change ρ.character (g * k) = ρ.character g
  rw [← hi]
  refine congrArg (LinearMap.trace ℂ _) (LinearMap.ext fun v => Subtype.ext ?_)
  have h2 : ∀ y : Y, k⁻¹ • y = y := fun y => by
    have h3 : k • y = y := congrArg (fun p : Equiv.Perm Y => p y) (MonoidHom.mem_ker.1 hk)
    rw [inv_smul_eq_iff, h3]
  funext y
  change v.1 ((g * k)⁻¹ • y) = v.1 (g⁻¹ • y)
  rw [mul_inv_rev, mul_smul, h2]

/-- If the kernel of the action is not trivial on the irreducible representation `E`, a point
stabiliser fixes only the zero vector of `E`. -/
private theorem invariants_eq_bot_of_ker (y : Y) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (hρ : ρ.IsIrreducible) {k : G}
    (hk : k ∈ (MulAction.toPermHom G Y).ker) (hk1 : ρ k ≠ 1) :
    Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype) = ⊥ := by
  let S : Subrepresentation ρ :=
    ⟨Representation.invariants (ρ.comp (MulAction.toPermHom G Y).ker.subtype), by
      rintro g v hv ⟨k, hk⟩
      have h1 : ρ (g⁻¹ * k * g) v = v := hv ⟨g⁻¹ * k * g, by
        simpa using (inferInstance : (MulAction.toPermHom G Y).ker.Normal).conj_mem k hk g⁻¹⟩
      change ρ k (ρ g v) = ρ g v
      conv_rhs => rw [← h1, ← Module.End.mul_apply, ← map_mul]
      rw [← Module.End.mul_apply, ← map_mul]
      congr 2
      group⟩
  have hS : S = ⊥ := (eq_bot_or_eq_top S).resolve_right fun h => hk1 (by
    ext v
    have h1 : v ∈ S := by rw [h]; trivial
    exact h1 ⟨k, hk⟩)
  refine eq_bot_iff.2 fun v hv => ?_
  have h1 : v ∈ S := fun ⟨k, hk⟩ => hv ⟨k, congrArg (fun p : Equiv.Perm Y => p y)
    (MonoidHom.mem_ker.1 hk)⟩
  rw [hS] at h1
  exact h1

/-- **Multiplicities.**  Let a group `G` act transitively on a finite set `Y`, and decompose `ℂ^Y`
into irreducible complex representations.  An irreducible complex representation `E` of `G` occurs
with multiplicity equal to the dimension of the space of vectors fixed by the stabiliser of a point
`y`.  In particular, its multiplicity is `dim E` if the action is regular. -/
theorem ncard_character_eq_finrank [Finite Y] [MulAction.IsPretransitive G Y] (y : Y)
    {ι : Type*} [DecidableEq ι] {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (hirr : ∀ i, (V i).toRepresentation.IsIrreducible)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E) (hρ : ρ.IsIrreducible) :
    {i | (V i).toRepresentation.character = ρ.character}.ncard
        = finrank ℂ (Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype)) ∧
      ((∀ g : G, g • y = y → g = 1) →
        {i | (V i).toRepresentation.character = ρ.character}.ncard = finrank ℂ E) := by
  have main : {i | (V i).toRepresentation.character = ρ.character}.ncard
      = finrank ℂ (Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype)) := by
    by_cases hK : ∀ k ∈ (MulAction.toPermHom G Y).ker, ρ k = 1
    · exact ncard_character_eq_finrank_of_ker y hV hirr ρ hρ hK
    · push Not at hK
      obtain ⟨k, hk, hk1⟩ := hK
      have h1 : {i | (V i).toRepresentation.character = ρ.character} = ∅ :=
        Set.eq_empty_of_forall_notMem fun i =>
          character_ne_of_ker ((isIrreducible_iff_isAtom _).1 (hirr i)) ρ hρ hk hk1
      rw [h1, Set.ncard_empty, invariants_eq_bot_of_ker y ρ hρ hk hk1, finrank_bot]
  refine ⟨main, fun hreg => main.trans ?_⟩
  have h1 : Representation.invariants (ρ.comp (MulAction.stabilizer G y).subtype) = ⊤ := by
    refine eq_top_iff.2 fun v _ g => ?_
    have h2 : (MulAction.stabilizer G y).subtype g = 1 := hreg _ g.2
    rw [MonoidHom.comp_apply, h2, map_one]; rfl
  rw [h1, finrank_top]

variable [Fintype Y]

omit [Fintype Y] in
/-- `ℂ^Y` is a direct sum of irreducible complex representations. -/
private theorem exists_irreducible_decomposition_complex [Finite Y] :
    ∃ (n : ℕ) (V : Fin n → Subrepresentation (permRepC G Y)),
      DirectSum.IsInternal (fun i => (V i).toSubmodule) ∧
      ∀ i, (V i).toRepresentation.IsIrreducible := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  obtain ⟨W, hW, hWirr⟩ := (irreducible_decomposition.{_, _, 0} (G := G) (Y := Y)).1
  have hC : ⨆ j, (complexify (W j)).asSubmodule = ⊤ :=
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      fun j => (complexify (W j)).asSubmodule).1 (complexify_internal hW)).2
  have hss : ∀ j, IsSemisimpleModule ℂ[G] (complexify (W j)).asSubmodule := by
    intro j
    by_cases h : IsAtom (complexify (W j))
    · have := isAtom_asSubmodule.1 h
      infer_instance
    · obtain ⟨T, hT, -, -, h7⟩ := exists_split ((isIrreducible_iff_isAtom _).1 (hWirr j)) h
      have h1 := isAtom_asSubmodule.1 hT
      have h2 := isAtom_asSubmodule.1 (conjRep_isAtom hT)
      rw [h7]
      exact IsSemisimpleModule.sup inferInstance inferInstance
  have hall : IsSemisimpleModule ℂ[G] (permRepC G Y).asModule :=
    isSemisimpleModule_of_isSemisimpleModule_submodule' hss hC
  have hnoeth : IsNoetherian ℂ[G] (permRepC G Y).asModule := by
    have h1 : IsNoetherian ℂ (permRepC G Y).asModule :=
      inferInstanceAs (IsNoetherian ℂ (Y → ℂ))
    exact isNoetherian_of_tower ℂ h1
  obtain ⟨n, U, hU, hs⟩ :=
    exists_simple_decomposition (R := ℂ[G]) (M := (permRepC G Y).asModule)
  refine ⟨n, fun i => Subrepresentation.ofSubmodule' (U i), hU, fun i => ?_⟩
  exact (isIrreducible_iff_isAtom _).2 (isAtom_asSubmodule.2 (hs i))

private theorem card_types {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (hirr : ∀ i, (V i).toRepresentation.IsIrreducible) :
    2 * irrLength G Y = Fintype.card ι + {i | IsRealType (V i).toRepresentation}.ncard := by
  classical
  obtain ⟨W, hW, hWirr⟩ := (irreducible_decomposition.{_, _, 0} (G := G) (Y := Y)).1
  have hWa : ∀ j, IsAtom (W j) := fun j => (isIrreducible_iff_isAtom _).1 (hWirr j)
  have hC := complexify_internal hW
  -- the total length
  have h1 := length_eq_card_of_simple (U := fun i => (V i).asSubmodule) hV
    fun i => irreducible_simple (hirr i)
  have h2 := (length_eq_sum_internal hC).trans
    (sum_congr rfl fun j _ => length_complexify (hWa j))
  rw [h1] at h2
  have h2' : Fintype.card ι = ∑ j, if IsAtom (complexify (W j)) then 1 else 2 := by
    exact_mod_cast h2
  have h3 : ∑ j, (if IsAtom (complexify (W j)) then 1 else 2)
      + #{j | IsAtom (complexify (W j))} = 2 * irrLength G Y := by
    rw [card_filter, ← sum_add_distrib, sum_congr rfl fun j _ =>
      show (if IsAtom (complexify (W j)) then 1 else 2)
        + (if IsAtom (complexify (W j)) then 1 else 0) = 2 by split_ifs <;> rfl,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  -- the constituents of real type
  let Q : Submodule ℂ[G] (permRepC G Y).asModule → Prop := fun N =>
    IsRealType (Subrepresentation.ofSubmodule' N).toRepresentation
  have hQ : ∀ N N' : Submodule ℂ[G] (permRepC G Y).asModule, (N ≃ₗ[ℂ[G]] N') → Q N → Q N' :=
    fun N N' e h => (congr_of_hom (N := Subrepresentation.ofSubmodule' N)
      (N' := Subrepresentation.ofSubmodule' N') e.toLinearMap e.bijective).1 h
  have h4 := card_filter_simple (U := fun i => (V i).asSubmodule) hV
    (fun i => irreducible_simple (hirr i)) Q hQ
  have h5 := length_simpleSum hC Q (fun j => IsAtom (complexify (W j)))
    (fun j hj => le_simpleSum (isAtom_asSubmodule.1 hj) (complexify_isRealType (W j)))
    (fun j hj T hT hQT φ => hom_eq_zero_of_realType (hWa j) hj
      (T := Subrepresentation.ofSubmodule' T) hT hQT φ) 1
    (fun j hj => by rw [length_complexify (hWa j), ite_eq_left hj]; rfl)
  rw [one_mul] at h5
  have h6 : #{i | Q (V i).asSubmodule} = #{j | IsAtom (complexify (W j))} := by
    exact_mod_cast h4.trans h5
  rw [ncard_eq_card_filter, h2', ← h3]
  exact congrArg _ h6.symm

omit [Fintype Y] in
/-- **Quaternionic characters.**  In every decomposition of `ℂ^Y` into irreducible representations
the character of a summand of quaternionic type has even multiplicity. -/
private theorem even_ncard_quaternionic [Finite Y] {ι : Type*} [Finite ι] [DecidableEq ι]
    {V : ι → Subrepresentation (permRepC G Y)}
    (hV : DirectSum.IsInternal fun i => (V i).toSubmodule)
    (hirr : ∀ i, (V i).toRepresentation.IsIrreducible) {i₀ : ι}
    (h₀ : IsQuaternionicType (V i₀).toRepresentation) :
    Even {i | (V i).toRepresentation.character = (V i₀).toRepresentation.character}.ncard := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨W, hW, hWirr⟩ := (irreducible_decomposition.{_, _, 0} (G := G) (Y := Y)).1
  have hWa : ∀ j, IsAtom (W j) := fun j => (isIrreducible_iff_isAtom _).1 (hWirr j)
  have hC := complexify_internal hW
  have hVa : ∀ i, IsAtom (V i) := fun i => (isIrreducible_iff_isAtom _).1 (hirr i)
  set χ := (V i₀).toRepresentation.character with hχ
  have hχr : ∀ g, conj (χ g) = χ g := fun g => Complex.conj_eq_iff_im.2 (h₀.1 g)
  let Q : Submodule ℂ[G] (permRepC G Y).asModule → Prop := fun N =>
    (Subrepresentation.ofSubmodule' N).toRepresentation.character = χ
  have hQ : ∀ N N' : Submodule ℂ[G] (permRepC G Y).asModule, (N ≃ₗ[ℂ[G]] N') → Q N → Q N' :=
    fun N N' e h => (congr_of_hom (N := Subrepresentation.ofSubmodule' N)
      (N' := Subrepresentation.ofSubmodule' N') e.toLinearMap e.bijective).2.symm.trans h
  have hconj : ∀ T : Subrepresentation (permRepC G Y), T.toRepresentation.character = χ →
      (conjRep T).toRepresentation.character = χ := by
    intro T hT; funext g; rw [conjRep_character, hT, hχr]
  have h4 := card_filter_simple (U := fun i => (V i).asSubmodule) hV
    (fun i => irreducible_simple (hirr i)) Q hQ
  have h5 := length_simpleSum hC Q
    (fun j => ¬ IsAtom (complexify (W j)) ∧ ∃ T, IsAtom T ∧ T ≤ complexify (W j) ∧
      T.toRepresentation.character = χ) ?_ ?_ 2 ?_
  · have h6 : #{i | Q (V i).asSubmodule} = 2 * #{j | ¬ IsAtom (complexify (W j)) ∧
        ∃ T, IsAtom T ∧ T ≤ complexify (W j) ∧ T.toRepresentation.character = χ} := by
      exact_mod_cast h4.trans h5
    rw [ncard_eq_card_filter]
    exact ⟨_, h6.trans (two_mul _)⟩
  · rintro j ⟨hj, T, hT, hTW, hTχ⟩
    have h6 := (complexify_split (hWa j) hT hTW fun h => hj (h ▸ hT)).2
    have h7 : (complexify (W j)).asSubmodule = T.asSubmodule ⊔ (conjRep T).asSubmodule := by
      rw [← h6, asSubmodule_sup]
    rw [h7]
    exact sup_le (le_simpleSum (isAtom_asSubmodule.1 hT) hTχ)
      (le_simpleSum (isAtom_asSubmodule.1 (conjRep_isAtom hT)) (hconj T hTχ))
  · intro j hj P hP hPχ
    have schur : ∀ T : Subrepresentation (permRepC G Y), IsAtom T →
        T.toRepresentation.character ≠ χ → ∀ φ : P →ₗ[ℂ[G]] T.asSubmodule, φ = 0 := by
      intro T hT hTχ φ
      refine simple_eq_zero (R := ℂ[G]) (N := P) (N' := T.asSubmodule) hP
        (isAtom_asSubmodule.1 hT) φ fun hb => hTχ ?_
      exact (congr_of_hom (N := Subrepresentation.ofSubmodule' P) φ hb).2.symm.trans hPχ
    by_cases hj' : IsAtom (complexify (W j))
    · refine schur _ hj' fun h => h₀.2 ?_
      exact isRealType_of_character_eq hj' (hVa i₀) h (complexify_isRealType (W j))
    · obtain ⟨T, hT, hTW, h6, h7⟩ := exists_split (hWa j) hj'
      rw [h7]
      have hTW' : conjRep T ≤ complexify (W j) := by
        have h8 : (conjRep T).asSubmodule ≤ (complexify (W j)).asSubmodule := by
          rw [h7]; exact le_sup_right
        exact h8
      refine hom_sup_eq_zero h6 (schur T hT fun h => hj ⟨hj', T, hT, hTW, h⟩)
        (schur _ (conjRep_isAtom hT) fun h => hj ⟨hj', _, conjRep_isAtom hT, hTW', h⟩)
  · intro j hj
    rw [length_complexify (hWa j), ite_eq_right hj.1]; rfl

/-- **The number `ℓ(G,Y)` in terms of the complex constituents.**  `ℂ^Y` is a direct sum of
irreducible complex representations.  For every such decomposition, `ℓ(G,Y)` is the number of
summands of real type, plus half the number of summands of complex type, plus half the number of
summands of quaternionic type; the characters `χ` and `χ̄` have the same multiplicity, and the
character of a summand of quaternionic type has even multiplicity. -/
theorem irrLength_eq_types :
    (∃ (n : ℕ) (V : Fin n → Subrepresentation (permRepC G Y)),
      DirectSum.IsInternal (fun i => (V i).toSubmodule) ∧
      ∀ i, (V i).toRepresentation.IsIrreducible) ∧
    ∀ {ι : Type*} [DecidableEq ι] {V : ι → Subrepresentation (permRepC G Y)},
      DirectSum.IsInternal (fun i => (V i).toSubmodule) →
      (∀ i, (V i).toRepresentation.IsIrreducible) →
      2 * irrLength G Y = 2 * {i | IsRealType (V i).toRepresentation}.ncard
        + {i | IsComplexType (V i).toRepresentation}.ncard
        + {i | IsQuaternionicType (V i).toRepresentation}.ncard ∧
      (∀ χ : G → ℂ, {i | (V i).toRepresentation.character = fun g => conj (χ g)}.ncard
        = {i | (V i).toRepresentation.character = χ}.ncard) ∧
      ∀ i₀, IsQuaternionicType (V i₀).toRepresentation →
        Even {i | (V i).toRepresentation.character = (V i₀).toRepresentation.character}.ncard := by
  classical
  refine ⟨exists_irreducible_decomposition_complex, fun {ι} _ {V} hV hirr => ?_⟩
  have := finite_index hV hirr
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨?_, ncard_character_conj hV hirr, fun _ h₀ => even_ncard_quaternionic hV hirr h₀⟩
  rw [card_types hV hirr, two_mul]
  have h : Fintype.card ι = {i | IsRealType (V i).toRepresentation}.ncard
      + {i | IsComplexType (V i).toRepresentation}.ncard
      + {i | IsQuaternionicType (V i).toRepresentation}.ncard := by
    rw [ncard_eq_card_filter, ncard_eq_card_filter, ncard_eq_card_filter, card_filter, card_filter,
      card_filter, ← sum_add_distrib, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
    refine sum_congr rfl fun i _ => ?_
    by_cases h1 : IsRealType (V i).toRepresentation
    · have h2 : ¬ IsComplexType (V i).toRepresentation := fun ⟨g, hg⟩ =>
        hg (IsRealType.character_real h1 g)
      have h3 : ¬ IsQuaternionicType (V i).toRepresentation := fun h => h.2 h1
      simp [h1, h2, h3]
    · by_cases h2 : IsComplexType (V i).toRepresentation
      · have h3 : ¬ IsQuaternionicType (V i).toRepresentation := fun h =>
          h2.elim fun g hg => hg (h.1 g)
        simp [h1, h2, h3]
      · have h3 : IsQuaternionicType (V i).toRepresentation :=
          ⟨fun g => by by_contra hg; exact h2 ⟨g, hg⟩, h1⟩
        simp [h1, h2, h3]
  omega

end Types

end D5.S3.Combinatorics.SpectralGraph.VisibleDimension.ConstituentTypes
