/- GID: D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/DegreeReesTransfer
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/DegreeReesTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer of self-injectivity at minimal primes through the degree Rees degeneration. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.GeometricVertexDecomposition.InitialBranches
public import D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalInjectiveDescent
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents
public import D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.LocalProperties.Injective
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! Transfer of self-injectivity at minimal primes through the degree Rees degeneration. -/

public section

namespace LaurentLocalDescent

set_option autoImplicit false
set_option warningAsError true

open LaurentPolynomial

private theorem map_eq_ker {R : Type*} [CommRing R] (b : Ideal R) :
    b.map C = RingHom.ker (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk b)) := by
  let f := AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk b)
  change b.map C = RingHom.ker f
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    change f (C r) = 0
    rw [← single_eq_C, AddMonoidAlgebra.mapRingHom_single,
      Ideal.Quotient.eq_zero_iff_mem.mpr hr, AddMonoidAlgebra.single_zero]
  · intro p hp
    have hcoeff (n : ℤ) : p.coeff n ∈ b := by
      have heq : (f p).coeff n = (0 : LaurentPolynomial (R ⧸ b)).coeff n :=
        congrArg (fun q : LaurentPolynomial (R ⧸ b) => q.coeff n) hp
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [f] using heq)
    rw [← p.sum_coeff_single, Finsupp.sum]
    exact Ideal.sum_mem _ fun n _ => by
      rw [single_eq_C_mul_T, mul_comm]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem C (hcoeff n))

private theorem minimalPrime_map_C {R : Type*} [CommRing R] {b : Ideal R}
    (hb : b ∈ minimalPrimes R) :
    b.map C ∈ minimalPrimes (LaurentPolynomial R) ∧ (b.map C).comap C = b := by
  let : b.IsPrime := hb.isPrime
  have hcomap : (b.map C).comap C = b := by
    have hC : (AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk b)).comp C =
        C.comp (Ideal.Quotient.mk b) := by
      ext r : 1
      simp only [RingHom.comp_apply, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single]
    have hinj : Function.Injective (C : R ⧸ b →+* LaurentPolynomial (R ⧸ b)) := by
      intro x y hxy
      simpa using congrArg (fun p : LaurentPolynomial (R ⧸ b) => p.coeff 0) hxy
    rw [map_eq_ker, RingHom.comap_ker, hC, RingHom.ker_comp_of_injective _ hinj, Ideal.mk_ker]
  have hprime : (b.map C).IsPrime := by
    rw [map_eq_ker]
    exact RingHom.ker_isPrime _
  refine ⟨⟨⟨hprime, bot_le⟩, ?_⟩, hcomap⟩
  intro Q hQ hle
  apply Ideal.map_le_iff_le_comap.mpr
  exact hb.2 ⟨hQ.1.comap C, bot_le⟩ ((Ideal.comap_mono hle).trans_eq hcomap)

private theorem localRingHom_flat_and_maximalIdeal {R : Type*} [CommRing R] (b : Ideal R)
    [b.IsPrime] [(b.map C).IsPrime] (h : b = (b.map C).comap C) :
    let g := Localization.localRingHom b (b.map C) C h
    g.Flat ∧ IsLocalHom g ∧
      (IsLocalRing.maximalIdeal (Localization.AtPrime b)).map g =
        IsLocalRing.maximalIdeal (Localization.AtPrime (b.map C)) := by
  dsimp only
  have hC : (C : R →+* LaurentPolynomial R).Flat :=
    RingHom.flat_algebraMap_iff.mpr (show Module.Flat R (AddMonoidAlgebra R ℤ) from inferInstance)
  refine ⟨hC.localRingHom _ _ h, Localization.isLocalHom_localRingHom _ _ _ _, ?_⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := b),
    ← Localization.AtPrime.map_eq_maximalIdeal (I := b.map C), Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext (Localization.localRingHom_to_map b (b.map C) C h)

private theorem injective_of_laurent {R : Type*} [CommRing R] [IsNoetherianRing R]
    (b : Ideal R) (hb : b ∈ minimalPrimes R) :
    letI : b.IsPrime := hb.isPrime
    letI : (b.map C).IsPrime := (minimalPrime_map_C hb).1.isPrime
    Module.Injective (Localization.AtPrime (b.map C)) (Localization.AtPrime (b.map C)) →
      Module.Injective (Localization.AtPrime b) (Localization.AtPrime b) := by
  let : b.IsPrime := hb.isPrime
  let J := b.map C
  have hJ : J ∈ minimalPrimes (LaurentPolynomial R) := (minimalPrime_map_C hb).1
  let : J.IsPrime := hJ.isPrime
  let A := Localization.AtPrime b
  let B := Localization.AtPrime J
  intro hinj
  have h : b = J.comap C := (minimalPrime_map_C hb).2.symm
  let g := Localization.localRingHom b J C h
  let : Algebra A B := g.toAlgebra
  obtain ⟨hflat, hlocal, hmax⟩ := localRingHom_flat_and_maximalIdeal b h
  let : Module.Flat A B := (RingHom.flat_algebraMap_iff (R := A) (S := B)).mp hflat
  let : IsLocalHom (algebraMap A B) := hlocal
  let : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : IsNoetherianRing (LaurentPolynomial R) := IsLocalization.isNoetherianRing
    (Submonoid.powers (Polynomial.X : Polynomial R)) _ inferInstance
  let : IsArtinianRing B := InitialBranches.artinian_at_minimal J hJ
  exact D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalInjectiveDescent.injective_of_faithfullyFlat
    hmax hinj

end LaurentLocalDescent

namespace ReesTransfer

open Polynomial D5.S3.Algebra.CommutativeAlgebra
open PolynomialDegreeInitialSocle PolynomialDegreeReesSpecialFiber
open PolynomialDegreeReesGenericFiber PolynomialDegreeReesMinimalPrimes
open PolynomialDegreeReesComponents

set_option autoImplicit false
set_option warningAsError true

private theorem localizeAtContractedPrime {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (p : Ideal B) [p.IsPrime]
    (h : Module.Injective (Localization.AtPrime (p.comap (algebraMap A B)))
      (Localization.AtPrime (p.comap (algebraMap A B)))) :
    Module.Injective (Localization.AtPrime p) (Localization.AtPrime p) := by
  let : IsScalarTower A B (Localization.AtPrime p) := inferInstance
  let : IsLocalization.AtPrime (Localization.AtPrime p) (p.comap (algebraMap A B)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ p
  let e : Localization.AtPrime (p.comap (algebraMap A B)) ≃ₐ[A] Localization.AtPrime p :=
    IsLocalization.algEquiv (p.comap (algebraMap A B)).primeCompl _ _
  exact InitialBranches.transport_injective (A := Localization.AtPrime (p.comap (algebraMap A B)))
    (B := Localization.AtPrime p) e.toRingEquiv h

private theorem descendFromLaurentContraction {D R : Type*} [CommRing D] [CommRing R]
    [IsNoetherianRing R] [Algebra D (LaurentPolynomial R)]
    (M : Submonoid D) [IsLocalization M (LaurentPolynomial R)]
    (b : Ideal R) (hb : b ∈ minimalPrimes R) (P : Ideal D) [P.IsPrime]
    (hP : P = (b.map LaurentPolynomial.C).comap (algebraMap D (LaurentPolynomial R)))
    (hinj : Module.Injective (Localization.AtPrime P) (Localization.AtPrime P)) :
    let : b.IsPrime := hb.1.1
    Module.Injective (Localization.AtPrime b) (Localization.AtPrime b) := by
  let J : Ideal (LaurentPolynomial R) := b.map LaurentPolynomial.C
  let : J.IsPrime := (LaurentLocalDescent.minimalPrime_map_C hb).1.1.1
  subst P
  have hJ : Module.Injective
      (Localization.AtPrime (R := LaurentPolynomial R) J)
      (Localization.AtPrime (R := LaurentPolynomial R) J) :=
    localizeAtContractedPrime (A := D) (B := LaurentPolynomial R) M J hinj
  exact LaurentLocalDescent.injective_of_laurent (R := R) b hb hJ

private theorem injective_away_atPrime {D : Type*} [CommRing D] [IsNoetherianRing D]
    (t : D) (htreg : t ∈ nonZeroDivisors D) (Q : Ideal D)
    (hQ : Q ∈ (Ideal.span ({t} : Set D)).minimalPrimes)
    (hinj : ∀ q (hq : q ∈ minimalPrimes (D ⧸ Ideal.span ({t} : Set D))),
      let : q.IsPrime := hq.1.1
      Module.Injective (Localization.AtPrime q) (Localization.AtPrime q)) :
    let : Q.IsPrime := hQ.1.1
    let U := Localization.AtPrime Q
    let W := Localization.Away (algebraMap D U t)
    Module.Injective W W := by
  let : Q.IsPrime := hQ.1.1
  let F : Ideal D := Ideal.span {t}
  have hQ' := hQ
  rw [Ideal.minimalPrimes_eq_comap] at hQ'
  obtain ⟨q, hq, hqQ⟩ := hQ'
  let : q.IsPrime := hq.1.1
  let U := Localization.AtPrime Q
  let u : U := algebraMap D U t
  let A := U ⧸ F.map (algebraMap D U)
  have hcompl : Algebra.algebraMapSubmonoid (D ⧸ F) Q.primeCompl = q.primeCompl := by
    rw [← InitialBranches.primeCompl_eq hqQ]
    exact Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk F)
      Ideal.Quotient.mk_surjective q
  have : IsLocalization.AtPrime A q := by
    rw [IsLocalization.AtPrime, ← hcompl]
    dsimp only [A, U]
    infer_instance
  let eA : Localization.AtPrime q ≃ₐ[D ⧸ F] A := IsLocalization.algEquiv q.primeCompl _ _
  let : Ring.KrullDimLE 0 A := Ring.KrullDimLE.of_isLocalization q hq A
  have hAartin : IsArtinianRing (U ⧸ F.map (algebraMap D U)) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hAinj : Module.Injective (U ⧸ F.map (algebraMap D U)) (U ⧸ F.map (algebraMap D U)) :=
    InitialBranches.transport_injective (A := Localization.AtPrime q) (B := A)
      eA.toRingEquiv (hinj q hq)
  have hspan : F.map (algebraMap D U) = Ideal.span ({u} : Set U) := by
    change (Ideal.span ({t} : Set D)).map (algebraMap D U) = _
    rw [Ideal.map_span, Set.image_singleton]
  rw [hspan] at hAartin hAinj
  let := hAartin
  have htreg' : IsSMulRegular D t :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors htreg
  have hureg : IsSMulRegular U u :=
    IsSMulRegular.of_isLocalization U Q.primeCompl htreg'
  have hu : u ∈ IsLocalRing.maximalIdeal U := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q U]
    exact Ideal.mem_map_of_mem _ (hQ.le (Ideal.subset_span (Set.mem_singleton t)))
  exact RegularParameterLocalization.injective_away hu hureg hAinj

private theorem injective_atPrime_of_away {D : Type*} [CommRing D] [IsNoetherianRing D]
    (t : D) (P Q : Ideal D) [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) (htP : t ∉ P)
    (hinj : let U := Localization.AtPrime Q
      let W := Localization.Away (algebraMap D U t)
      Module.Injective W W) :
    Module.Injective (Localization.AtPrime P) (Localization.AtPrime P) := by
  let U := Localization.AtPrime Q
  let u : U := algebraMap D U t
  let W := Localization.Away u
  let : Module.Injective W W := hinj
  let P_U : Ideal U := P.map (algebraMap D U)
  let : P_U.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime Q hPQ
  have hPU : P_U.comap (algebraMap D U) = P :=
    Ideal.under_map_of_isLocalizationAtPrime Q hPQ
  have huPU : u ∉ P_U := by
    intro hu'
    exact htP (hPU ▸ (show t ∈ P_U.comap (algebraMap D U) from hu'))
  have hdisj : Disjoint (Submonoid.powers u : Set U) (P_U : Set U) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime u).mpr huPU
  let P_W : Ideal W := P_U.map (algebraMap U W)
  let : P_W.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers u) W P_U inferInstance hdisj
  have hPW : P_W.comap (algebraMap U W) = P_U :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers u) W inferInstance hdisj
  have hWinj : Module.Injective (Localization.AtPrime P_W) (Localization.AtPrime P_W) :=
    Module.injective_of_isLocalizedModule (Rₛ := Localization.AtPrime P_W)
      P_W.primeCompl (Algebra.linearMap W (Localization.AtPrime P_W))
  have : IsLocalization.AtPrime (Localization.AtPrime P_W) P_U := by
    rw [IsLocalization.AtPrime, ← InitialBranches.primeCompl_eq hPW]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers u) _ P_W
  let eW : Localization.AtPrime P_W ≃ₐ[U] Localization.AtPrime P_U :=
    IsLocalization.algEquiv P_U.primeCompl _ _
  have : IsLocalization.AtPrime (Localization.AtPrime P_U) P := by
    rw [IsLocalization.AtPrime, ← InitialBranches.primeCompl_eq hPU]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      Q.primeCompl _ P_U
  let eU : Localization.AtPrime P_U ≃ₐ[D] Localization.AtPrime P :=
    IsLocalization.algEquiv P.primeCompl _ _
  exact InitialBranches.transport_injective
    (A := Localization.AtPrime P_W) (B := Localization.AtPrime P)
    (eW.toRingEquiv.trans eU.toRingEquiv) hWinj

set_option maxHeartbeats 1000000 in
-- The iterated localizations of the Rees algebra require substantial typeclass search.
/-- Self-injectivity at every minimal prime of the degree initial quotient
implies self-injectivity at every minimal prime of the original quotient
when the original components have a common finite dimension. -/
theorem injective_at_minimalPrime {k S : Type*} [Field k] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] (I : Ideal S[X]) (r : ℕ)
    (hr : ∀ b ∈ minimalPrimes (S[X] ⧸ I), ringKrullDim ((S[X] ⧸ I) ⧸ b) = r)
    (h₀ : ∀ q (hq : q ∈ minimalPrimes (S[X] ⧸ degreeInitialIdeal I)),
      let : q.IsPrime := hq.1.1
      Module.Injective (Localization.AtPrime q) (Localization.AtPrime q))
    (b : Ideal (S[X] ⧸ I)) (hb : b ∈ minimalPrimes (S[X] ⧸ I)) :
    let : b.IsPrime := hb.1.1
    Module.Injective (Localization.AtPrime b) (Localization.AtPrime b) := by
  let T := S[X] ⧸ I
  let L := LaurentPolynomial T
  let D := degreeRees I
  let t : D := parameter I
  let J : Ideal L := b.map LaurentPolynomial.C
  let P : Ideal D := J.comap (algebraMap D L)
  have hJ : J ∈ minimalPrimes L := (LaurentLocalDescent.minimalPrime_map_C hb).1
  let : J.IsPrime := hJ.1.1
  have hP : P ∈ minimalPrimes D := by
    rw [minimalPrimes_degreeRees]
    exact ⟨b, hb, rfl⟩
  let : P.IsPrime := hP.1.1
  obtain ⟨Q, hQ, hPQ⟩ := (minimalPrime_degreeRees_fullDimension_incidence k S I r hr P hP).2.2
  let : Q.IsPrime := hQ.1.1
  let : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  let : IsNoetherianRing D := isNoetherianRing_of_surjective (MvPolynomial (Fin 2) S) D
    (presentation I).rangeRestrict (presentation I).rangeRestrict_surjective
  have htreg : t ∈ nonZeroDivisors D := by
    apply mem_nonZeroDivisors_of_injective (f := (degreeRees I).subtype) Subtype.val_injective
    rw [show (degreeRees I).subtype t = X from coe_parameter I]
    exact X_mem_nonZeroDivisors
  have htP : t ∉ P := by
    intro ht
    exact hJ.1.1.ne_top (J.eq_top_of_isUnit_mem ht
      (IsLocalization.map_units L (⟨t, Submonoid.mem_powers t⟩ : Submonoid.powers t)))
  have hWinj : Module.Injective
      (Localization.Away (algebraMap D (Localization.AtPrime Q) t))
      (Localization.Away (algebraMap D (Localization.AtPrime Q) t)) :=
    injective_away_atPrime t htreg Q hQ
      (InitialBranches.injective_atMinimalPrimes_of_equiv (specialFiberEquiv I) h₀)
  have hDinj : Module.Injective (Localization.AtPrime P) (Localization.AtPrime P) :=
    injective_atPrime_of_away t P Q hPQ htP hWinj
  exact descendFromLaurentContraction (D := D) (R := T) (Submonoid.powers t) b hb P rfl hDinj


end ReesTransfer
