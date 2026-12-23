/- GID: D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/AffinePrimeDimension
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/AffinePrimeDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The affine prime height formula gives a common dimension for unmixed components. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension
public import D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

/-! The affine prime height formula gives a common dimension for unmixed components. -/

public section

namespace CummingsDaSilva

open D5.S3.Algebra.CommutativeAlgebra
open Algebra Ideal

set_option autoImplicit false
set_option warningAsError true

universe u v

set_option maxHeartbeats 600000 in
-- The normalization and transcendence-degree towers require several inferred algebra instances.
/-- For an affine domain over a field, the height of a prime and the dimension
of its quotient add to the dimension of the domain. -/
private theorem affine_height_add_quotient_dim (k : Type u) (A : Type v) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (P : Ideal A) [P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (A ⧸ P) = ringKrullDim A := by
  classical
  let B := A ⧸ P
  -- Lift a Noether normalization of the prime quotient to the ambient ring.
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k B
  let S := MvPolynomial (Fin n) k
  let g : S →ₐ[k] A := MvPolynomial.aeval fun i =>
    (Ideal.Quotient.mk_surjective (I := P) (f (MvPolynomial.X i))).choose
  have hfg : (Ideal.Quotient.mkₐ k P).comp g = f := by
    ext i
    simp [g, (Ideal.Quotient.mk_surjective (I := P) (f (MvPolynomial.X i))).choose_spec]
  have hg : Function.Injective g := by
    intro x y h
    apply hf
    rw [← hfg, AlgHom.comp_apply, AlgHom.comp_apply, h]
  let : Algebra S A := g.toRingHom.toAlgebra
  let : IsScalarTower k S A := IsScalarTower.of_algHom g
  have hAB (s : S) : Ideal.Quotient.mk P (algebraMap S A s) = algebraMap S B s := rfl
  have hB : (algebraMap S B) = f.toRingHom := by
    apply RingHom.ext
    intro s
    exact DFunLike.congr_fun hfg s
  have hf' : Function.Injective (algebraMap S B) := hB.symm ▸ hf
  let : IsScalarTower k S B := IsScalarTower.of_algebraMap_eq (fun s => by
    rw [hB]
    exact (f.commutes s).symm)
  let : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).mpr hg
  let : FaithfulSMul S B := (faithfulSMul_iff_algebraMap_injective S B).mpr hf'
  let : Algebra.IsIntegral S B := ⟨(show (algebraMap S B).IsIntegral from hB.symm ▸ hi)⟩
  -- Invert the nonzero elements of the normalization ring in both rings.
  let M := nonZeroDivisors S
  let F := FractionRing S
  let T := Localization (Algebra.algebraMapSubmonoid A M)
  let U := Localization (Algebra.algebraMapSubmonoid B M)
  have hM : Disjoint (Algebra.algebraMapSubmonoid A M : Set A) (P : Set A) := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨s, hs, rfl⟩ hp
    have hz : algebraMap S B s = 0 := (hAB s).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hs)
      ((injective_iff_map_eq_zero (algebraMap S B)).mp hf' s hz)
  have hAT : Algebra.algebraMapSubmonoid A M ≤ nonZeroDivisors A :=
    map_le_nonZeroDivisors_of_injective _ hg le_rfl
  have hBU : Algebra.algebraMapSubmonoid B M ≤ nonZeroDivisors B :=
    map_le_nonZeroDivisors_of_injective _ hf' le_rfl
  let : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hAT
  let : IsDomain U := IsLocalization.isDomain_of_le_nonZeroDivisors U hBU
  let : Algebra.FiniteType S A := .of_restrictScalars_finiteType k S A
  let : Algebra.IsPushout S F A T := (Algebra.isPushout_of_isLocalization M F A T).symm
  let : Algebra.FiniteType F T := .equiv inferInstance (Algebra.IsPushout.equiv S F A T)
  let q := P.map (algebraMap A T)
  have hq_height : q.height = P.height := IsLocalization.height_map_of_disjoint _ _ hM
  let π : T →ₐ[F] U := IsLocalization.mapₐ M F T U (Ideal.Quotient.mkₐ S P)
  have hπ : Function.Surjective π :=
    IsLocalization.mapₐ_surjective_of_surjective M F T U (Ideal.Quotient.mkₐ S P)
      Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π.toRingHom = q := by
    rw [show π.toRingHom = IsLocalization.map U (Ideal.Quotient.mk P)
        (Algebra.algebraMapSubmonoid_le_comap M (Ideal.Quotient.mkₐ S P)) from rfl,
      IsLocalization.ker_map U (Ideal.Quotient.mk P)
        (Algebra.algebraMapSubmonoid_map_eq M (Ideal.Quotient.mkₐ S P)),
      Ideal.mk_ker]
  let : Algebra.IsIntegral F U := ⟨isIntegral_localization⟩
  let : Field U := (isField_of_isIntegral_of_isField' (R := F) (S := U)
    (Field.toIsField F)).toField
  let : q.IsMaximal := hker ▸ RingHom.ker_isMaximal_of_surjective π.toRingHom hπ
  have hq := FullDimensionSpecialFiberIncidence.affine_domain_maximal_height F T q
  -- Compute the drop in dimension using the transcendence-degree towers.
  obtain ⟨a, ha, hat⟩ := AffineDomainLocalizationDimension.dimension_and_trdeg k A
  obtain ⟨b, hb, hbt⟩ := AffineDomainLocalizationDimension.dimension_and_trdeg k B
  obtain ⟨c, hc, hct⟩ := AffineDomainLocalizationDimension.dimension_and_trdeg F T
  have hs : Algebra.trdeg k S = n := by simp [S, MvPolynomial.trdeg_of_isDomain]
  have hnb := lift_trdeg_add_eq k S B
  rw [trdeg_eq_zero (R := S) (A := B), Cardinal.lift_zero, add_zero, hs, hbt] at hnb
  have hsa := lift_trdeg_add_eq k S A
  rw [hs, hat] at hsa
  let : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr
    (IsLocalization.injective T hAT)
  have hst := trdeg_add_eq S A (A := T)
  let : Algebra.IsAlgebraic A T := IsLocalization.isAlgebraic T (Algebra.algebraMapSubmonoid A M)
  rw [trdeg_eq_zero (R := A) (A := T), add_zero] at hst
  have hft := lift_trdeg_add_eq S F T
  let : Algebra.IsAlgebraic S F := IsLocalization.isAlgebraic F M
  rw [trdeg_eq_zero (R := S) (A := F), Cardinal.lift_zero, zero_add, hct] at hft
  have hsum : n + c = a := by
    rw [hst, ← hft] at hsa
    simp only [Cardinal.lift_natCast, ← Nat.cast_add, Nat.cast_inj] at hsa
    exact hsa
  have hbn : b = n := by
    simpa only [Cardinal.lift_natCast, Nat.cast_inj] using hnb.symm
  have hsum' : c + b = a := by rw [hbn, add_comm, hsum]
  rw [← hq_height, hq, ha, hb, hc, ← hsum']
  norm_cast

/-- The dimension of a minimal component is the ambient dimension minus
the common height of the associated primes. -/
private theorem minimal_component_dimension_of_associated_height (k : Type u) (A : Type v)
    [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (I : Ideal A) (h : ℕ∞)
    (hunmixed : ∀ P : Ideal A, IsAssociatedPrime P (A ⧸ I) → P.height = h)
    (a : ℕ) (ha : ringKrullDim A = a) (P : Ideal A) (hP : P ∈ I.minimalPrimes) :
    ringKrullDim (A ⧸ P) = ((a - h.toNat : ℕ) : WithBot ℕ∞) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : P.IsPrime := hP.isPrime
  have hPa : IsAssociatedPrime P (A ⧸ I) :=
    Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A (A ⧸ I)
      (by rwa [Ideal.annihilator_quotient])
  obtain ⟨d, hd, _⟩ := AffineDomainLocalizationDimension.dimension_and_trdeg k (A ⧸ P)
  have hformula := affine_height_add_quotient_dim k A P
  have hheight : P.height = (P.height.toNat : ℕ) :=
    (ENat.natCast_toNat Ideal.height_ne_top_of_isPrime).symm
  rw [ha, hd, hheight] at hformula
  have hsum : P.height.toNat + d = a := by exact_mod_cast hformula
  have hdim : d = a - h.toNat := by rw [← hunmixed P hPa, ← hsum, Nat.add_sub_cancel_left]
  rw [hd, hdim]

/-- Equal heights of the associated primes of an affine-domain quotient
give a common finite dimension of its minimal components. -/
theorem common_component_dimension_of_associated_height (k : Type u) (A : Type v)
    [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (I : Ideal A) (h : ℕ∞)
    (hunmixed : ∀ P : Ideal A, IsAssociatedPrime P (A ⧸ I) → P.height = h) :
    ∃ r : ℕ, ∀ b ∈ minimalPrimes (A ⧸ I), ringKrullDim ((A ⧸ I) ⧸ b) = r := by
  obtain ⟨a, ha, _⟩ := AffineDomainLocalizationDimension.dimension_and_trdeg k A
  refine ⟨a - h.toNat, ?_⟩
  intro b hb
  let P := b.comap (Ideal.Quotient.mk I)
  have hP : P ∈ I.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨b, hb, rfl⟩
  have hmap : P.map (Ideal.Quotient.mk I) = b :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective b
  let e : ((A ⧸ I) ⧸ b) ≃+* (A ⧸ P) :=
    (Ideal.quotEquivOfEq hmap.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE hP.le)
  rw [ringKrullDim_eq_of_ringEquiv e]
  exact minimal_component_dimension_of_associated_height k A I h hunmixed a ha P hP


end CummingsDaSilva
