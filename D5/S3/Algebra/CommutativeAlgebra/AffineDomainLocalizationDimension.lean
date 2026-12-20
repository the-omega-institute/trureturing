/- GID: D5/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/AffineDomainLocalizationDimension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nonzero principal localizations preserve the dimension of affine domains. -/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! The dimension of a finite-type domain over a field is the number of
variables in a Noether normalization, which is also its transcendence degree.
Localization at a nonzero element preserves that degree. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension

set_option autoImplicit false

universe u v

theorem dimension_and_trdeg (k : Type u) (A : Type v) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg k A = n := by
  obtain ⟨n, f, hf, hi⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin n) k
  let : Algebra P A := f.toRingHom.toAlgebra
  let : IsScalarTower k P A := IsScalarTower.of_algHom f
  let : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hf
  let : Algebra.IsIntegral P A := ⟨hi⟩
  have hdim : ringKrullDim A = ringKrullDim P := by
    apply le_antisymm
    · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap P A))
        (fun a b hab => Ideal.IsIntegral.under_lt_under hab)
    · change Order.krullDim (PrimeSpectrum P) ≤ Order.krullDim (PrimeSpectrum A)
      rw [Order.krullDim]
      refine iSup_le fun l => ?_
      obtain ⟨q, hq⟩ := Algebra.IsIntegral.comap_surjective P A l.head
      have : q.asIdeal.LiesOver l.head.asIdeal :=
        ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
      obtain ⟨L, hL, _, _⟩ := Ideal.exists_ltSeries_of_hasGoingUp l q.asIdeal
      rw [← hL]
      exact Order.LTSeries.length_le_krullDim L
  have htrdeg := lift_trdeg_add_eq k P A
  rw [trdeg_eq_zero (R := P) (A := A), Cardinal.lift_zero, add_zero] at htrdeg
  refine ⟨n, ?_, ?_⟩
  · rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field]
    simp
  · simpa [P, MvPolynomial.trdeg_of_isDomain] using htrdeg.symm

/-- A nonzero principal localization of an affine domain over any field has
the same Krull dimension as the domain. -/
theorem ringKrullDim_away_eq (k : Type u) (A : Type v) [Field k] [CommRing A]
    [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] (t : A) (ht : t ≠ 0) :
    ringKrullDim (Localization.Away t) = ringKrullDim A := by
  let B := Localization.Away t
  have hp := powers_le_nonZeroDivisors_of_noZeroDivisors ht
  let : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hp
  let : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr (IsLocalization.injective B hp)
  let : Algebra.IsAlgebraic A B := IsLocalization.isAlgebraic B (Submonoid.powers t)
  have htrdeg := trdeg_add_eq k A (A := B)
  rw [trdeg_eq_zero (R := A) (A := B), add_zero] at htrdeg
  obtain ⟨n, hn, hna⟩ := dimension_and_trdeg k A
  obtain ⟨m, hm, hmb⟩ := dimension_and_trdeg k B
  have hnm : n = m := by
    exact_mod_cast hna.symm.trans (htrdeg.trans hmb)
  rw [hm, hn, hnm]

end D5.S3.Algebra.CommutativeAlgebra.AffineDomainLocalizationDimension
