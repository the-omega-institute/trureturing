/- GID: D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesMinimalPrimes
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesMinimalPrimes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Minimal primes of the degree Rees ring come from its Laurent generic fiber. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesGenericFiber
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Polynomial.Basic

/-! Identification of the minimal components of the degree Rees presentation. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes

open Polynomial PolynomialDegreeReesSpecialFiber PolynomialDegreeReesGenericFiber

set_option autoImplicit false

private theorem polynomial_minimalPrimes (R : Type*) [CommRing R] :
    minimalPrimes R[X] = Ideal.map (C : R →+* R[X]) '' minimalPrimes R := by
  ext P
  constructor
  · intro hP
    let : (P.comap C).IsPrime := hP.isPrime.comap C
    obtain ⟨b, hb, hbP⟩ := Ideal.exists_minimalPrimes_le (J := P.comap C) bot_le
    have hbPrime := (Ideal.isPrime_map_C_iff_isPrime b).mpr hb.isPrime
    have hle := Ideal.map_le_iff_le_comap.mpr hbP
    exact ⟨b, hb, le_antisymm hle (hP.2 ⟨hbPrime, bot_le⟩ hle)⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨⟨(Ideal.isPrime_map_C_iff_isPrime b).mpr hb.isPrime, bot_le⟩, ?_⟩
    intro Q hQ hQle
    apply Ideal.map_le_iff_le_comap.mpr
    apply hb.2 ⟨hQ.1.comap C, bot_le⟩
    intro r hr
    have hCr : C r ∈ b.map C := hQle hr
    simpa only [coeff_C_zero] using (Ideal.mem_map_C_iff.mp hCr) 0

private theorem laurent_minimalPrimes (R : Type*) [CommRing R] :
    minimalPrimes (LaurentPolynomial R) =
      Ideal.map (LaurentPolynomial.C : R →+* LaurentPolynomial R) '' minimalPrimes R := by
  let M := Submonoid.powers (X : R[X])
  have hdisjoint {b : Ideal R} (hb : b ∈ minimalPrimes R) :
      Disjoint (M : Set R[X]) ↑(b.map C) := by
    let : (b.map C).IsPrime := (Ideal.isPrime_map_C_iff_isPrime b).mpr hb.isPrime
    apply (Ideal.disjoint_powers_iff_notMem_of_isPrime X).mpr
    intro hx
    apply hb.isPrime.ne_top
    exact Ideal.eq_top_of_isUnit_mem _ (by simpa using (Ideal.mem_map_C_iff.mp hx) 1) isUnit_one
  have hC : toLaurent.comp (C : R →+* R[X]) = LaurentPolynomial.C :=
    RingHom.ext toLaurent_C
  have hmap (b : Ideal R) :
      (b.map C).map (algebraMap R[X] (LaurentPolynomial R)) = b.map LaurentPolynomial.C := by
    rw [Ideal.map_map, show algebraMap R[X] (LaurentPolynomial R) = toLaurent from rfl, hC]
  change (⊥ : Ideal (LaurentPolynomial R)).minimalPrimes = _
  rw [← Ideal.map_bot (f := algebraMap R[X] (LaurentPolynomial R)),
    IsLocalization.minimalPrimes_map M]
  change Ideal.under R[X] ⁻¹' minimalPrimes R[X] = _
  rw [polynomial_minimalPrimes]
  ext P
  constructor
  · rintro ⟨b, hb, hbP⟩
    refine ⟨b, hb, ?_⟩
    rw [← hmap, hbP, IsLocalization.map_under M]
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b, hb, ?_⟩
    rw [← hmap]
    exact (IsLocalization.under_map_of_isPrime_disjoint M (LaurentPolynomial R)
      ((Ideal.isPrime_map_C_iff_isPrime b).mpr hb.isPrime) (hdisjoint hb)).symm

/-- The minimal primes of the degree Rees ring are the contractions of the Laurent
extensions of the minimal primes of the original quotient. -/
theorem minimalPrimes_degreeRees {S : Type*} [CommRing S] (I : Ideal S[X]) :
    minimalPrimes (degreeRees I) =
      (fun b : Ideal (S[X] ⧸ I) => (b.map LaurentPolynomial.C).comap
        (algebraMap (degreeRees I) (LaurentPolynomial (S[X] ⧸ I)))) ''
        minimalPrimes (S[X] ⧸ I) := by
  let f := algebraMap (degreeRees I) (LaurentPolynomial (S[X] ⧸ I))
  have hinj : Function.Injective f :=
    toLaurent_injective.comp Subtype.val_injective
  have h := IsLocalization.minimalPrimes_comap (Submonoid.powers (parameter I))
    (LaurentPolynomial (S[X] ⧸ I)) ⊥
  rw [Ideal.comap_bot_of_injective (f := f) hinj] at h
  change minimalPrimes (degreeRees I) = Ideal.comap f ''
    minimalPrimes (LaurentPolynomial (S[X] ⧸ I)) at h
  rw [laurent_minimalPrimes, Set.image_image] at h
  exact h

end D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes
