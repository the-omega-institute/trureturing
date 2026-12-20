/- GID: D5/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesComponents
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/PolynomialDegreeReesComponents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full dimension and special-fiber incidence for equidimensional degree Rees components. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesMinimalPrimes
public import D5.S3.Algebra.CommutativeAlgebra.FullDimensionSpecialFiberIncidence
import D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Dimension and special-fiber incidence for the minimal components of the degree Rees ring. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents

open Polynomial PolynomialDegreeReesSpecialFiber PolynomialDegreeReesGenericFiber
open PolynomialDegreeReesMinimalPrimes AffineDomainLocalizationDimension
open FullDimensionSpecialFiberIncidence

set_option autoImplicit false

private theorem ringKrullDim_quotient_map_of_away (k A B : Type*) [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing B] [Algebra A B] (t : A) [IsLocalization.Away t B]
    (P : Ideal A) [P.IsPrime] (ht : Ideal.Quotient.mk P t ≠ 0) :
    ringKrullDim (B ⧸ P.map (algebraMap A B)) = ringKrullDim (A ⧸ P) := by
  let C := B ⧸ P.map (algebraMap A B)
  let u := Ideal.Quotient.mk P t
  have : IsLocalization.Away u C := by
    change IsLocalization (Submonoid.powers (algebraMap A (A ⧸ P) t)) C
    rw [← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  exact (ringKrullDim_eq_of_ringEquiv
    (Localization.algEquiv (Submonoid.powers u) C).symm.toRingEquiv).trans
      (ringKrullDim_away_eq k (A ⧸ P) u ht)

private theorem component_dimension_and_nonunit (k : Type*) [Field k]
    {S : Type*} [CommRing S] [Algebra k S] [Algebra.FiniteType k S] (I : Ideal S[X])
    [Algebra k (degreeRees I)] [Algebra.FiniteType k (degreeRees I)]
    (P : Ideal (degreeRees I)) (hP : P ∈ minimalPrimes (degreeRees I)) :
    ∃ b ∈ minimalPrimes (S[X] ⧸ I),
      ringKrullDim (degreeRees I ⧸ P) = ringKrullDim ((S[X] ⧸ I) ⧸ b) + 1 ∧
        ¬ IsUnit (Ideal.Quotient.mk P (parameter I)) := by
  let T := S[X] ⧸ I
  let D := degreeRees I
  let L := LaurentPolynomial T
  let f := algebraMap D L
  have hPprime : P.IsPrime := hP.isPrime
  obtain ⟨b, hb, hcontraction⟩ := minimalPrimes_degreeRees I ▸ hP
  let J : Ideal L := b.map LaurentPolynomial.C
  let K : Ideal T[X] := b.map C
  have hPdef : J.under D = P := hcontraction
  have hbprime : b.IsPrime := hb.isPrime
  have hKprime : K.IsPrime := (Ideal.isPrime_map_C_iff_isPrime b).mpr hbprime
  have hmapP : P.map f = J := by
    rw [← hPdef]
    exact IsLocalization.map_under (Submonoid.powers (parameter I)) L J
  have hmapK : K.map (algebraMap T[X] L) = J := by
    change (b.map C).map toLaurent = b.map LaurentPolynomial.C
    rw [Ideal.map_map, show toLaurent.comp (C : T →+* T[X]) = LaurentPolynomial.C from
      RingHom.ext toLaurent_C]
  have hX : (X : T[X]) ∉ K := by
    intro hx
    exact hbprime.ne_top (b.eq_top_of_isUnit_mem
      (by simpa using (Ideal.mem_map_C_iff.mp hx) 1) isUnit_one)
  have ht : Ideal.Quotient.mk P (parameter I) ≠ 0 := by
    intro hz
    have hmem : f (parameter I) ∈ J := Ideal.mem_comap.mp
      (show parameter I ∈ J.under D from hPdef ▸ Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hu : IsUnit (f (parameter I)) :=
      IsLocalization.map_units L ⟨parameter I, Submonoid.mem_powers _⟩
    have hJ : J = ⊤ := J.eq_top_of_isUnit_mem hmem hu
    exact hPprime.ne_top (by rw [← hPdef, hJ, Ideal.under, Ideal.comap_top])
  have hReesDim : ringKrullDim (L ⧸ J) = ringKrullDim (D ⧸ P) :=
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hmapP).symm).trans
      (ringKrullDim_quotient_map_of_away k D L (parameter I) P ht)
  have hPolyDim : ringKrullDim (L ⧸ J) = ringKrullDim (T[X] ⧸ K) :=
    (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hmapK).symm).trans
      (ringKrullDim_quotient_map_of_away k T[X] L X K
        (Ideal.Quotient.eq_zero_iff_mem.not.mpr hX))
  let : IsNoetherianRing (T ⧸ b) := Algebra.FiniteType.isNoetherianRing k (T ⧸ b)
  refine ⟨b, hb, ?_, ?_⟩
  · calc
      ringKrullDim (D ⧸ P) = ringKrullDim (L ⧸ J) := hReesDim.symm
      _ = ringKrullDim (T[X] ⧸ K) := hPolyDim
      _ = ringKrullDim ((T ⧸ b)[X]) :=
        ringKrullDim_eq_of_ringEquiv b.polynomialQuotientEquivQuotientPolynomial.symm
      _ = ringKrullDim (T ⧸ b) + 1 := Polynomial.ringKrullDim_of_isNoetherianRing
  · let g : D →+* T ⧸ b :=
      (Ideal.Quotient.mk b).comp (constantCoeff.comp (degreeRees I).subtype)
    have hunder : J.under T[X] = K := by
      rw [← hmapK]
      exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (X : T[X])) L
        hKprime ((Ideal.disjoint_powers_iff_notMem_of_isPrime X).mpr hX)
    have hker : P ≤ RingHom.ker g := by
      intro d hd
      have hdJ : toLaurent (d : T[X]) ∈ J :=
        Ideal.mem_comap.mp (show d ∈ J.under D from hPdef ▸ hd)
      have hdK : (d : T[X]) ∈ K := hunder ▸ Ideal.mem_comap.mpr hdJ
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_C_iff.mp hdK 0)
    intro hu
    have hzero : g (parameter I) = 0 := by
      change Ideal.Quotient.mk b ((↑(parameter I) : T[X]).coeff 0) = 0
      simp
    exact not_isUnit_zero (show IsUnit (0 : T ⧸ b) from
      hzero ▸ hu.map (Ideal.Quotient.lift P g hker))

private theorem ringKrullDim_le_of_minimalPrimes (A : Type*) [CommRing A]
    (d : WithBot ℕ∞) (h : ∀ P ∈ minimalPrimes A, ringKrullDim (A ⧸ P) ≤ d) :
    ringKrullDim A ≤ d := by
  change Order.krullDim (PrimeSpectrum A) ≤ d
  rw [Order.krullDim]
  refine iSup_le fun l => ?_
  let : l.head.asIdeal.IsPrime := l.head.isPrime
  obtain ⟨P, hP, hhead⟩ := Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
  let e := P.primeSpectrumQuotientOrderIsoZeroLocus.symm
  have hle (i : Fin (l.length + 1)) : P ≤ (l i).asIdeal := hhead.trans (l.head_le i)
  let chain : LTSeries (PrimeSpectrum (A ⧸ P)) :=
    ⟨l.length, fun i => e ⟨l i, hle i⟩, fun i => e.strictMono (l.step i)⟩
  exact (Order.LTSeries.length_le_krullDim chain).trans (h P hP)

/-- If the minimal components of the original quotient have common dimension r,
each minimal Rees component has dimension r + 1, is full-dimensional, and lies
under a minimal prime of the actual parameter ideal. -/
theorem minimalPrime_degreeRees_fullDimension_incidence (k S : Type*) [Field k] [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] (I : Ideal S[X]) (r : ℕ)
    (hr : ∀ b ∈ minimalPrimes (S[X] ⧸ I), ringKrullDim ((S[X] ⧸ I) ⧸ b) = r)
    (P : Ideal (degreeRees I)) (hP : P ∈ minimalPrimes (degreeRees I)) :
    ringKrullDim (degreeRees I ⧸ P) = (r : WithBot ℕ∞) + 1 ∧
      ringKrullDim (degreeRees I ⧸ P) = ringKrullDim (degreeRees I) ∧
      ∃ Q : Ideal (degreeRees I), Q ∈ (fiberIdeal I).minimalPrimes ∧ P ≤ Q := by
  let f := (presentation I).rangeRestrict
  let : Algebra k (degreeRees I) := (f.comp (algebraMap k (MvPolynomial (Fin 2) S))).toAlgebra
  let g : MvPolynomial (Fin 2) S →ₐ[k] degreeRees I := ⟨f, fun _ => rfl⟩
  let : Algebra.FiniteType k (degreeRees I) :=
    Algebra.FiniteType.of_surjective g (presentation I).rangeRestrict_surjective
  have hdim (Q : Ideal (degreeRees I)) (hQ : Q ∈ minimalPrimes (degreeRees I)) :
      ringKrullDim (degreeRees I ⧸ Q) = (r : WithBot ℕ∞) + 1 ∧
        ¬ IsUnit (Ideal.Quotient.mk Q (parameter I)) := by
    obtain ⟨b, hb, h, hnonunit⟩ := component_dimension_and_nonunit k I Q hQ
    exact ⟨h.trans (congrArg (· + 1) (hr b hb)), hnonunit⟩
  have hfull : ringKrullDim (degreeRees I ⧸ P) = ringKrullDim (degreeRees I) :=
    le_antisymm (ringKrullDim_quotient_le P)
      ((ringKrullDim_le_of_minimalPrimes _ _ fun Q hQ => (hdim Q hQ).1.le).trans
        (hdim P hP).1.ge)
  have hregular : parameter I ∈ nonZeroDivisors (degreeRees I) := by
    apply mem_nonZeroDivisors_of_injective (f := (degreeRees I).subtype) Subtype.val_injective
    rw [show (degreeRees I).subtype (parameter I) = X from coe_parameter I]
    exact X_mem_nonZeroDivisors
  exact ⟨(hdim P hP).1, hfull,
    exists_minimalPrime_span_singleton_le_of_full_dimension k (degreeRees I)
      (parameter I) hregular P hP hfull (hdim P hP).2⟩

end D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeReesComponents
