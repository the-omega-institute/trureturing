/- GID: D5/S3/Algebra/CommutativeAlgebra/RegularParameterPowers
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/RegularParameterPowers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Artinian self-injectivity passes to positive powers of a regular local parameter. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! Self-injectivity of the quotients by powers of a regular parameter. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers

open Ideal IsLocalRing
open ArtinianLocalSocle

set_option autoImplicit false

variable {R : Type*} [CommRing R] [IsLocalRing R]

private theorem quotientSocle_mk_iff (I : Ideal R) [IsLocalRing (R ⧸ I)] (x : R) :
    (∀ a ∈ maximalIdeal (R ⧸ I), a * Ideal.Quotient.mk I x = 0) ↔
      ∀ a ∈ maximalIdeal R, a * x ∈ I := by
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hcomap := maximalIdeal_comap (Ideal.Quotient.mk I)
  constructor
  · intro hx a ha
    have ha' : Ideal.Quotient.mk I a ∈ maximalIdeal (R ⧸ I) :=
      show a ∈ (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) from hcomap.symm ▸ ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_mul] using hx _ ha')
  · intro hx a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    have ha' : a ∈ maximalIdeal R := hcomap ▸
      (show a ∈ (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) from ha)
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hx a ha'

/-- If the quotient by a regular parameter in a Noetherian local ring is Artinian and
self-injective, then the quotient by each positive power of the parameter is self-injective. -/
theorem injective_quotient_span_pow [IsNoetherianRing R] {t : R}
    (ht : t ∈ maximalIdeal R) (hreg : Function.Injective (fun x : R => t * x))
    [IsArtinianRing (R ⧸ Ideal.span ({t} : Set R))]
    (hinj : Module.Injective (R ⧸ Ideal.span ({t} : Set R)) (R ⧸ Ideal.span ({t} : Set R)))
    (d : ℕ) :
    Module.Injective (R ⧸ Ideal.span ({t ^ (d + 1)} : Set R))
      (R ⧸ Ideal.span ({t ^ (d + 1)} : Set R)) := by
  let I : Ideal R := span {t}
  let J : Ideal R := span {t ^ (d + 1)}
  have hI : I ≤ maximalIdeal R := (span_singleton_le_iff_mem (maximalIdeal R)).mpr ht
  have hJ : J ≤ maximalIdeal R :=
    (span_singleton_le_iff_mem (maximalIdeal R)).mpr ((maximalIdeal R).pow_mem_of_mem ht _ (Nat.succ_pos d))
  let : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal R).ne_top hI)
  let : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (maximalIdeal.isMaximal R).ne_top hJ)
  let : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  obtain ⟨k, hk⟩ := exists_maximalIdeal_pow_le_of_isArtinianRing_quotient I
  have hkJ : maximalIdeal R ^ (k * (d + 1)) ≤ J := by
    rw [pow_mul, show J = I ^ (d + 1) from (span_singleton_pow t _).symm]
    gcongr
  let : IsArtinianRing (R ⧸ J) :=
    (isArtinianRing_iff_isNilpotent_maximalIdeal (R ⧸ J)).mpr
      ⟨k * (d + 1), by
        rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
          ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
        exact hkJ⟩
  have cancelPow : Function.Injective (fun x : R => t ^ d * x) :=
    IsLeftRegular.pow d hreg
  have memPower (x : R) : t ^ d * x ∈ J ↔ x ∈ I := by
    simp only [I, J, mem_span_singleton, dvd_def]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, cancelPow ?_⟩
      simpa only [pow_succ, mul_assoc] using hy
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [pow_succ, mul_assoc]⟩
  have represent (z : R ⧸ J) (hz : ∀ a ∈ maximalIdeal (R ⧸ J), a * z = 0) :
      ∃ y : R, Ideal.Quotient.mk J (t ^ d * y) = z ∧
        ∀ a ∈ maximalIdeal (R ⧸ I), a * Ideal.Quotient.mk I y = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx := (quotientSocle_mk_iff J x).mp hz
    obtain ⟨y, hy⟩ := mem_span_singleton.mp (hx t ht)
    have hxy : x = t ^ d * y := hreg (by simpa only [pow_succ', mul_assoc] using hy)
    refine ⟨y, congrArg (Ideal.Quotient.mk J) hxy.symm, (quotientSocle_mk_iff I y).mpr ?_⟩
    intro a ha
    apply (memPower (a * y)).mp
    simpa only [hxy, mul_left_comm a] using hx a ha
  apply (injective_iff_socle_generated (R := R ⧸ J)).mpr
  intro h hh hhSocle z hz
  obtain ⟨x, hx, hxSocle⟩ := represent h hhSocle
  obtain ⟨y, hy, hySocle⟩ := represent z hz
  have hxNe : Ideal.Quotient.mk I x ≠ 0 := by
    intro hxZero
    exact hh (hx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((memPower x).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hxZero))))
  obtain ⟨b, hb⟩ := (injective_iff_socle_generated (R := R ⧸ I)).mp hinj
    (Ideal.Quotient.mk I x) hxNe hxSocle (Ideal.Quotient.mk I y) hySocle
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨Ideal.Quotient.mk J b, ?_⟩
  rw [← hx, ← hy, ← map_mul, mul_left_comm b]
  apply Ideal.Quotient.eq.mpr
  rw [← mul_sub]
  exact (memPower (b * x - y)).mpr (Ideal.Quotient.eq.mp (by rwa [map_mul]))

end D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers
