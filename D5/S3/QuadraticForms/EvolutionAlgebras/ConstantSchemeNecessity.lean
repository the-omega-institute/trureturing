/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Constant points force split separable scalars and a central cyclic subgroup. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.PairedDigraphRingPoints
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Necessary conditions for constant automorphism points

In finite free coordinates a scalar is recovered from a single diagonal entry.
Apply this to the universal root of unity and then specialize to points over the
base field to recover a central subgroup of the acting group.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

namespace D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity

open Polynomial Function
open PairedDigraphRingPoints (Aut)

universe u v w

private abbrev Product (R : Type*) [CommRing R] (ι : Type*) (n : ℕ) :=
  MultilinearMap R (fun _ : Fin (n + 1) => ι → R) (ι → R)

section Scalars

variable {R ι : Type*} [CommRing R] {n : ℕ}

/-- Multiplication by an (n)th root of unity preserves an ((n+1))-linear product. -/
def scalarAut (μ : Product R ι n) : rootsOfUnity n R →* Aut μ where
  toFun a := ⟨LinearEquiv.smulOfUnit a.val, fun x => by
    have ha : a.val.val ^ n = 1 := (mem_rootsOfUnity' _ _).mp a.prop
    change a.val.val • μ x = μ (fun k => a.val.val • x k)
    rw [μ.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_succ, ha, one_mul]⟩
  map_one' := by
    apply Subtype.ext
    ext x i
    simp [LinearEquiv.smulOfUnit]
  map_mul' a b := by
    apply Subtype.ext
    ext x i
    change (a.val.val * b.val.val) * x i = a.val.val * (b.val.val * x i)
    exact mul_assoc _ _ _

private theorem scalarAut_injective [Nonempty ι] (μ : Product R ι n) :
    Injective (scalarAut μ) := by
  intro a b hab
  apply rootsOfUnity.coe_injective
  let i : ι := Classical.choice ‹Nonempty ι›
  have h := congrArg (fun f : Aut μ => f.val (fun _ => 1) i) hab
  change a.val.val * 1 = b.val.val * 1 at h
  simpa only [mul_one] using h

private theorem scalarAut_central (μ : Product R ι n) (a : rootsOfUnity n R) (f : Aut μ) :
    f * scalarAut μ a = scalarAut μ a * f := by
  apply Subtype.ext
  ext x i
  exact congrFun (f.val.map_smul a.val.val x) i

/-- The scalar subgroup is central, and its image is defined by coordinate equations.
The selected diagonal coordinate determines the scalar, including over the zero ring. -/
theorem scalarAut_closedCentral [Fintype ι] [DecidableEq ι] (μ : Product R ι n) (hn : n ≠ 0) (i₀ : ι) :
    Injective (scalarAut μ) ∧
    (scalarAut μ).range ≤ Subgroup.center (Aut μ) ∧
    ∀ f : Aut μ, f ∈ (scalarAut μ).range ↔
      let a := f.val (Pi.single i₀ 1) i₀
      a ^ n = 1 ∧ ∀ i j, f.val (Pi.single j 1) i = if i = j then a else 0 := by
  let : Nonempty ι := ⟨i₀⟩
  refine ⟨scalarAut_injective μ, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact Subgroup.mem_center_iff.mpr (scalarAut_central μ a)
  intro f
  dsimp only
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨?_, fun i j => ?_⟩
    · change (a.val.val * (Pi.single i₀ 1 : ι → R) i₀) ^ n = 1
      simpa using (mem_rootsOfUnity' n a.val).mp a.prop
    · change a.val.val * (Pi.single j 1 : ι → R) i =
        if i = j then a.val.val * (Pi.single i₀ 1 : ι → R) i₀ else 0
      by_cases h : i = j <;> simp [h]
  · rintro ⟨ha, hcoeff⟩
    let a := f.val (Pi.single i₀ 1) i₀
    let z : rootsOfUnity n R :=
      ⟨Units.ofPowEqOne a n ha hn, (mem_rootsOfUnity' _ _).mpr ha⟩
    refine ⟨z, Subtype.ext ?_⟩
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun R ι).ext
    intro j
    rw [Pi.basisFun_apply]
    funext i
    change a * (Pi.single j 1 : ι → R) i = f.val (Pi.single j 1) i
    rw [hcoeff]
    by_cases h : i = j <;> simp [h, a]

end Scalars

section Coefficients

variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Extend the structure constants of the product in the coordinate basis. -/
def extendProduct (μ : Product K ι n) (R : Type*) [CommRing R] [Algebra K R] :
    Product R ι n :=
  ∑ t : Fin (n + 1) → ι,
    (MultilinearMap.mkPiRing R _ (fun i =>
      algebraMap K R (μ (fun k => Pi.single (t k) 1) i))).compLinearMap
        (fun k => LinearMap.proj (t k))

/-- A fixed action describes all automorphisms by complete orthogonal idempotents.
The formula specifies the matrix on each point ring, with coefficients extended from K. -/
def HasConstantPoints {H : Type w} [Group H] [Fintype H]
    (μ : Product K ι n) (ρ : H →* Aut μ) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra K R],
    ∃ e : {q : H → R // CompleteOrthogonalIdempotents q} ≃ Aut (extendProduct μ R),
      ∀ q i j, (e q).val (Pi.single j 1) i =
        ∑ g, q.val g * algebraMap K R ((ρ g).val (Pi.single j 1) i)

private theorem scalar_described {H : Type w} [Group H] [Fintype H]
    {μ : Product K ι n} {ρ : H →* Aut μ} (hconst : HasConstantPoints μ ρ)
    {R : Type u} [CommRing R] [Algebra K R] (a : rootsOfUnity n R) :
    ∃ q : H → R, CompleteOrthogonalIdempotents q ∧
      ∀ i j, a.val.val * (Pi.single j 1 : ι → R) i =
        ∑ g, q g * algebraMap K R ((ρ g).val (Pi.single j 1) i) := by
  obtain ⟨e, he⟩ := hconst R
  obtain ⟨q, hq⟩ := e.surjective (scalarAut (extendProduct μ R) a)
  refine ⟨q.val, q.prop, fun i j => ?_⟩
  have h := he q i j
  rw [hq] at h
  exact h

private theorem scalar_lifts {H : Type w} [Group H] [Fintype H]
    {μ : Product K ι n} {ρ : H →* Aut μ} (hconst : HasConstantPoints μ ρ)
    (a : rootsOfUnity n K) : ∃ g, ρ g = scalarAut μ a := by
  classical
  obtain ⟨q, hq, hcoeff⟩ := scalar_described hconst a
  have hne : ∃ g, q g ≠ 0 := by
    by_contra! h
    have hs := hq.complete
    simp [h] at hs
  obtain ⟨g, hg⟩ := hne
  have hg₁ : q g = 1 := (IsIdempotentElem.iff_eq_zero_or_one.mp (hq.idem g)).resolve_left hg
  refine ⟨g, Subtype.ext ?_⟩
  apply LinearEquiv.toLinearMap_injective
  apply (Pi.basisFun K ι).ext
  intro j
  rw [Pi.basisFun_apply]
  funext i
  change (ρ g).val (Pi.single j 1) i = a.val.val * (Pi.single j 1 : ι → K) i
  rw [hcoeff, Finset.sum_eq_single g]
  · simp [hg₁]
  · intro h _ hh
    have ho := hq.ortho hh
    simp [hg₁] at ho
    simp [ho]
  · simp

end Coefficients

section UniversalRoot

variable {K : Type u} [Field K] {H : Type w} [Fintype H] {n : ℕ}

private abbrev RootRing (K : Type*) [Field K] (n : ℕ) :=
  AdjoinRoot (X ^ n - 1 : K[X])

private def partitionHom {R : Type*} [CommRing R] [Algebra K R]
    (q : H → R) (hq : CompleteOrthogonalIdempotents q) : (H → K) →ₐ[K] R where
  toFun a := ∑ g, q g * algebraMap K R (a g)
  map_zero' := by simp
  map_one' := by simpa using hq.complete
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_mul' a b := by
    classical
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.mul_sum, Finset.sum_eq_single g]
    · simp [mul_mul_mul_comm, (hq.idem g).eq]
    · intro h _ hh
      rw [mul_mul_mul_comm, hq.ortho hh.symm, zero_mul]
    · simp
  commutes' k := by
    change (∑ g, q g * algebraMap K R k) = algebraMap K R k
    rw [← Finset.sum_mul, hq.complete, one_mul]

private theorem quotient_of_constant_points {ι : Type v} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Group H] {μ : Product K ι n} {ρ : H →* Aut μ}
    (hn : n ≠ 0) (hconst : HasConstantPoints μ ρ) :
    ∃ F : (H → K) →ₐ[K] RootRing K n, Surjective F := by
  classical
  let z := AdjoinRoot.root (X ^ n - 1 : K[X])
  have hz : z ^ n = 1 := by
    have he : aeval z (X ^ n - 1 : K[X]) = 0 :=
      (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
    exact sub_eq_zero.mp (by simpa only [map_sub, map_pow, aeval_X, map_one] using he)
  let a : rootsOfUnity n (RootRing K n) :=
    ⟨Units.ofPowEqOne z n hz hn, (mem_rootsOfUnity' _ _).mpr hz⟩
  obtain ⟨q, hq, hcoeff⟩ := scalar_described hconst a
  let i : ι := Classical.choice ‹Nonempty ι›
  let F : (H → K) →ₐ[K] RootRing K n := partitionHom q hq
  let c : H → K := fun g => (ρ g).val (Pi.single i 1) i
  have hFc : F c = z := by simpa [a, F, c, partitionHom] using (hcoeff i i).symm
  refine ⟨F, fun y => ?_⟩
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective (g := (X ^ n - 1 : K[X])) y
  exact ⟨aeval c p, by rw [← AlgHom.comp_apply, ← aeval_algHom, hFc, AdjoinRoot.aeval_eq]⟩

omit [Fintype H] in
private theorem split_separable_of_quotient [Finite H]
    (F : (H → K) →ₐ[K] RootRing K n) (hF : Surjective F) :
    (X ^ n - 1 : K[X]).Splits ∧ (X ^ n - 1 : K[X]).Separable := by
  classical
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨c, hc⟩ := hF (AdjoinRoot.root (X ^ n - 1 : K[X]))
  let s := Finset.univ.image c
  let p : K[X] := ∏ a ∈ s, (X - C a)
  have hp : aeval c p = 0 := by
    funext g
    change Pi.evalAlgHom K (fun _ : H => K) g (aeval c p) = 0
    rw [← AlgHom.comp_apply, ← aeval_algHom]
    change aeval (c g) p = 0
    rw [show p = ∏ a ∈ s, (X - C a) by rfl, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem c (Finset.mem_univ g))
    simp
  have hdvd : (X ^ n - 1 : K[X]) ∣ p := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, ← hc, aeval_algHom,
      AlgHom.comp_apply, hp, map_zero]
  have hsep : p.Separable :=
    separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ e => e)
  have hsplit : p.Splits := Splits.prod (fun a _ => Splits.X_sub_C a)
  exact ⟨hsplit.of_dvd hsep.ne_zero hdvd, hsep.of_dvd hdvd⟩

private theorem exists_primitive (hn : n ≠ 0) (hsplit : (X ^ n - 1 : K[X]).Splits)
    (hsep : (X ^ n - 1 : K[X]).Separable) : ∃ ζ : K, IsPrimitiveRoot ζ n := by
  classical
  let : NeZero n := ⟨hn⟩
  apply card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
  let e : {x // x ∈ nthRoots n (1 : K)} ≃ ↥(nthRoots n (1 : K)).toFinset :=
    Equiv.subtypeEquivRight (fun _ => Multiset.mem_toFinset.symm)
  rw [Nat.card_congr ((rootsOfUnityEquivNthRoots K n).trans e), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  have hd : (X ^ n - 1 : K[X]).natDegree = n := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have hroots : nthRoots n (1 : K) = (X ^ n - 1 : K[X]).roots := by simp [nthRoots]
  rw [hroots, Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hsplit.natDegree_eq_card_roots, hd]

end UniversalRoot

/-- The necessary direction for a nonzero finite-dimensional algebra with an
((n+1))-linear product and constant all-ring automorphism points. -/
theorem constant_points_necessary {K : Type u} [Field K] {ι : Type v}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {n : ℕ} (hn : n ≠ 0)
    {H : Type w} [Group H] [Fintype H] {μ : Product K ι n} (ρ : H →* Aut μ)
    (hfaithful : Injective ρ) (hconst : HasConstantPoints μ ρ) :
    (X ^ n - 1 : K[X]).Splits ∧ (X ^ n - 1 : K[X]).Separable ∧
    ∃ ζ : K, IsPrimitiveRoot ζ n ∧
      ∃ C : Subgroup H, C ≤ Subgroup.center H ∧ IsCyclic C ∧ Nat.card C = n := by
  classical
  obtain ⟨F, hF⟩ := quotient_of_constant_points hn hconst
  obtain ⟨hsplit, hsep⟩ := split_separable_of_quotient F hF
  obtain ⟨ζ, hζ⟩ := exists_primitive hn hsplit hsep
  choose lift hlift using scalar_lifts hconst
  let j : rootsOfUnity n K →* H := {
    toFun := lift
    map_one' := hfaithful (by rw [hlift, map_one, map_one])
    map_mul' a b := hfaithful (by rw [hlift, map_mul (scalarAut μ), map_mul ρ, hlift, hlift]) }
  have hj : Injective j := fun a b hab => scalarAut_injective μ
    ((hlift a).symm.trans ((congrArg ρ hab).trans (hlift b)))
  let e : rootsOfUnity n K ≃* j.range := MonoidHom.ofInjective hj
  let : NeZero n := ⟨hn⟩
  refine ⟨hsplit, hsep, ζ, hζ, j.range, ?_,
    isCyclic_of_surjective e e.surjective, (Nat.card_congr e.toEquiv).symm.trans hζ.card_rootsOfUnity⟩
  rintro _ ⟨a, rfl⟩
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply hfaithful
  simpa only [map_mul, show ∀ a, ρ (j a) = scalarAut μ a from hlift] using
    scalarAut_central μ a (ρ g)

end D5.S3.QuadraticForms.EvolutionAlgebras.ConstantSchemeNecessity
