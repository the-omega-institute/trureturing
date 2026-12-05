/- GID: D5/S3/Factorization/DaoSubadditivity/Question416
   generality: G
   mirror-B: D5/B/S3/Factorization/DaoSubadditivity/Question416
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generator counts increase at each step of the full Dao tail in dimension two. -/

import D5.S3.Factorization.DaoSubadditivity.Question23
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.HopkinsLevitzki

/-! # Generator counts along the full Dao tail -/

namespace DaoSubadditivity

open Ideal IsLocalRing
open scoped Pointwise

section Local

variable {R : Type*} [CommRing R] [IsLocalRing R]
local notation "m" => maximalIdeal R

private theorem length_quotient_ne_top [IsNoetherianRing R] {H : Ideal R}
    (hH : H.radical = m) : Module.length R (R ⧸ H) ≠ ⊤ := by
  let q := Ideal.Quotient.mk H
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let : Nontrivial (R ⧸ H) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro hh
    exact (maximalIdeal.isMaximal R).ne_top (by simpa only [hh, Ideal.radical_top] using hH.symm))
  let := IsLocalRing.of_surjective' q hq
  have hmax : (maximalIdeal R).map q = maximalIdeal (R ⧸ H) := map_maximalIdeal_of_surjective q hq
  have hbot : H.map q = ⊥ := by rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  have hnil : IsNilpotent (maximalIdeal (R ⧸ H)) := by
    obtain ⟨n, hn⟩ := H.exists_radical_pow_le_of_fg H.radical.fg_of_isNoetherianRing
    refine ⟨n, le_bot_iff.mp ?_⟩
    rw [← hmax, ← Ideal.map_pow, ← hbot, ← hH]
    exact Ideal.map_mono hn
  let : IsArtinianRing (R ⧸ H) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr hnil
  rw [Module.length_eq_of_surjective (R := R ⧸ H) hq]
  exact Module.length_ne_top

/-- The minimal generator count, interpreted as the length of the reduction modulo the
maximal ideal. Nakayama's lemma identifies its residue-field dimension with the count. -/
private noncomputable def generatorLength (H : Ideal R) : ℕ∞ :=
  Module.length R (H ⧸ (m • ⊤ : Submodule R H))

private theorem generatorLength_eq_spanFinrank [IsNoetherianRing R] (H : Ideal R) :
    generatorLength H = H.spanFinrank := by
  classical
  let V := H ⧸ (m • ⊤ : Submodule R H)
  let q : H →ₗ[R] V := Submodule.mkQ _
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  let k := ResidueField R
  let : Module k V :=
    show Module (R ⧸ m) (H ⧸ (m • ⊤ : Submodule R H)) from inferInstance
  let : IsScalarTower R k V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hs : Function.Surjective (algebraMap R k) := residue_surjective
  have hrank : Module.rank k V = H.spanRank := by
    rw [Submodule.rank_eq_spanRank_of_free, ← Submodule.spanRank_top H]
    apply le_antisymm
    · obtain ⟨s, hs_card, hs_span⟩ :=
        (⊤ : Submodule R H).exists_span_set_card_eq_spanRank
      have himage : Submodule.span k (q '' s) = ⊤ := by
        rw [← Submodule.restrictScalars_eq_top_iff R,
          Submodule.restrictScalars_span R k hs, ← Submodule.map_span, hs_span,
          Submodule.map_top, LinearMap.range_eq_top.mpr hq]
      rw [← hs_card, ← himage]
      grw [Submodule.spanRank_span_le_card, Cardinal.mk_image_le]
    · obtain ⟨s, hs_card, hs_span⟩ :=
        (⊤ : Submodule k V).exists_span_set_card_eq_spanRank
      have hspan : Submodule.span R s = Submodule.map q ⊤ := by
        rw [Submodule.map_top, LinearMap.range_eq_top.mpr hq,
          ← Submodule.restrictScalars_span R k hs, hs_span, Submodule.restrictScalars_top]
      obtain ⟨t, ht_inj, ht_image, ht_span⟩ :=
        Submodule.exists_injOn_mkQ_image_span_eq_of_span_eq_map_mkQ_of_le_jacobson_bot s
          (Submodule.fg_top H |>.mpr H.fg_of_isNoetherianRing)
          (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge hspan
      rw [← hs_card, ← ht_span, ← ht_image]
      exact le_of_le_of_eq (Submodule.spanRank_span_le_card t)
        (Cardinal.mk_image_eq_of_injOn _ _ ht_inj).symm
  change Module.length R V = _
  rw [Module.length_eq_of_surjective hs, Module.length_eq_rank, hrank,
    Submodule.FG.spanRank_eq_spanFinrank (IsNoetherian.noetherian H)]
  simp

private theorem generatorLength_eq_parameter [IsNoetherianRing R] {H : Ideal R}
    (hH : H.radical = m) {x : R} (hx : x ∈ m)
    (hcolon : (H * m).colon ({x} : Set R) = H) :
    generatorLength H = Module.length R (R ⧸ (H * m ⊔ Ideal.span {x})) := by
  let K := H * m
  let X : Ideal R := Ideal.span {x}
  have hK : K ≤ H := Ideal.mul_le_left
  let f : R ⧸ H →ₗ[R] R ⧸ K :=
    H.mapQ K (LinearMap.mul R R x) (fun a ha => by
      change x * a ∈ K
      exact mul_comm a x ▸ Ideal.mul_mem_mul ha hx)
  have hfi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    have hcomap : Submodule.comap (LinearMap.mul R R x) K = H := by
      ext a
      rw [← hcolon]
      change x * a ∈ K ↔ a ∈ K.colon ({x} : Set R)
      rw [Submodule.mem_colon_singleton]
      simp only [smul_eq_mul, mul_comm]
    rw [hcomap, Submodule.mkQ_map_self]
  have hfr : LinearMap.range f = Submodule.map K.mkQ X := by
    rw [Submodule.range_mapQ]
    congr 1
    ext a
    simp [X, Ideal.mem_span_singleton', mul_comm]
  have hfirst := Module.length_eq_add_of_exact f (LinearMap.range f).mkQ hfi
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f)
  have hfirst' : Module.length R (R ⧸ K) =
      Module.length R (R ⧸ H) + Module.length R (R ⧸ (K ⊔ X)) := by
    rw [hfirst]
    congr 1
    rw [hfr]
    exact (Submodule.quotientQuotientEquivQuotientSup K X).length_eq
  let u : H →ₗ[R] R ⧸ K := K.mkQ.comp H.subtype
  have hur : LinearMap.range u = Submodule.map K.mkQ H := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have huk : LinearMap.ker u = (m • ⊤ : Submodule R H) := by
    apply Submodule.map_injective_of_injective (Submodule.subtype_injective H)
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_eq_right.mpr hK, Submodule.map_smul'',
      Submodule.map_subtype_top, Ideal.smul_eq_mul, mul_comm]
  have hsecond := Module.length_eq_add_of_exact (LinearMap.range u).subtype
    (LinearMap.range u).mkQ (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
  have hsecond' : Module.length R (R ⧸ K) =
      generatorLength H + Module.length R (R ⧸ H) := by
    rw [hsecond]
    congr 1
    · unfold generatorLength
      rw [← huk]
      exact u.quotKerEquivRange.length_eq.symm
    · rw [hur]
      exact (Submodule.quotientQuotientEquivQuotient K H hK).length_eq
  exact ENat.add_right_injective_of_ne_top (length_quotient_ne_top hH)
    (by
      change Module.length R (R ⧸ H) + generatorLength H =
        Module.length R (R ⧸ H) + Module.length R (R ⧸ (K ⊔ X))
      rw [← hfirst', add_comm (Module.length R (R ⧸ H)), ← hsecond'])

private theorem radical_shift (H : Ideal R) (hH : H.radical = m) (n : ℕ) :
    (H * m ^ n).radical = m := by
  cases n with
  | zero => simpa using hH
  | succ n => rw [Ideal.radical_mul, hH, Ideal.radical_pow m (Nat.succ_ne_zero n),
                  (maximalIdeal.isMaximal R).isPrime.radical, inf_idem]

private theorem parameter_length_growth [IsNoetherianRing R] {x y : R}
    (hprime : (Ideal.span {x} : Ideal R).IsPrime)
    (hpid : IsPrincipalIdealRing (R ⧸ (Ideal.span {x} : Ideal R)))
    (hy : y ∉ (Ideal.span {x} : Ideal R)) (hm : m = Ideal.span {x} + Ideal.span {y})
    {K : Ideal R} (hK : K.radical = m) :
    Module.length R (R ⧸ (K * m ⊔ Ideal.span {x})) =
      Module.length R (R ⧸ (K ⊔ Ideal.span {x})) + 1 := by
  let X : Ideal R := Ideal.span {x}
  let S := R ⧸ X
  let q : R →+* S := Ideal.Quotient.mk X
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  let : IsDomain S := (Ideal.Quotient.isDomain_iff_prime (I := X)).mpr hprime
  let : IsPrincipalIdealRing S := hpid
  let := IsLocalRing.of_surjective' q hq
  have hmax : (maximalIdeal R).map q = maximalIdeal S := map_maximalIdeal_of_surjective q hq
  have hym : y ∈ m := by
    rw [hm, Ideal.add_eq_sup]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  have hyq : q y ∈ maximalIdeal S := by
    rw [← hmax]
    exact Ideal.mem_map_of_mem q hym
  have hmne : maximalIdeal S ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hyq
    exact hy (Ideal.Quotient.eq_zero_iff_mem.mp hyq)
  let : IsDiscreteValuationRing S := ⟨hmne⟩
  have hKne : K.map q ≠ ⊥ := by
    intro h
    have hmle : m ≤ X := by
      rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h
      have hX : X.radical = X := hprime.radical
      simpa only [hK, hX] using Ideal.radical_mono h
    exact hy (hmle hym)
  have hexp : ∃ n : ℕ, K.map q = maximalIdeal S ^ n := by
    obtain ⟨v, hv⟩ := (IsDiscreteValuationRing.idealOrderIsoENat S).symm.surjective (K.map q)
    obtain ⟨v, rfl⟩ := OrderDual.toDual.surjective v
    induction v using ENat.recTopCoe with
    | top => exact (hKne (hv.symm.trans rfl)).elim
    | coe n =>
      exact ⟨n, hv.symm.trans (IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe S n)⟩
  obtain ⟨n, hn⟩ := hexp
  have hcompare (J : Ideal R) :
      Module.length R (R ⧸ (J ⊔ X)) = Module.length S (S ⧸ J.map q) := by
    rw [sup_comm J X]
    have hscalar : IsScalarTower R (R ⧸ X) ((R ⧸ X) ⧸ J.map q) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have hlength : Module.length R ((R ⧸ X) ⧸ J.map q) =
        Module.length (R ⧸ X) ((R ⧸ X) ⧸ J.map q) :=
      @Module.length_eq_of_surjective _ _ _ _ _ _ _ _ _ hscalar hq
    exact (DoubleQuot.quotQuotEquivQuotSupₐ R X J).toLinearEquiv.length_eq.symm.trans hlength
  rw [hcompare, hcompare, Ideal.map_mul, hn, hmax, ← pow_succ,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, Nat.cast_succ]

end Local

variable {R : Type*} [CommRing R]
local notation "m" => maximalIdeal R
variable [IsRegularLocalRing R] [Infinite (ResidueField R)]

/-- Along the full Dao tail the minimal generator count increases by one at every step. -/
private theorem generatorLength_succ_of_daoNumber_le (hdim : ringKrullDim R = 2)
    (I : Ideal R) (hI : I.radical = m) (n : ℕ)
    (hn : daoNumber hdim .full I hI ≤ n) :
    generatorLength (I * m ^ (n + 1)) = generatorLength (I * m ^ n) + 1 := by
  classical
  let e := cotangentCoordinates hdim
  let := isDomain_of_regularLocal hdim
  have hparam := parameterQuotients_of_regularLocal hdim
  have htail : Tail m (property e .full) I (daoNumber hdim .full I hI) := by
    unfold daoNumber
    exact Nat.find_spec _
  have hmTail : Tail m (MFull e) I (daoNumber hdim .full I hI) :=
    (tail_iff_kind e hparam I _ (by
      refine ⟨daoNumber hdim .mFull I hI, ?_⟩
      unfold daoNumber
      exact Nat.find_spec _) .full).mpr htail
  let J := I * m ^ n
  have hf : MFull e J := hmTail n hn
  have hfm : MFull e (J * m) := by
    simpa only [J, pow_succ, mul_assoc] using hmTail (n + 1) (Nat.le_succ_of_le hn)
  obtain ⟨x, hxm, hx, hJ, hJm⟩ := ((forGeneral_parameter e).and (hf.and hfm)).exists_member
  obtain ⟨hprime, hpid, y, hy, hm⟩ := hparam x hxm hx
  have hrad : J.radical = m := radical_shift I hI n
  have hr : (J * m).radical = m := by
    rw [Ideal.radical_mul, hrad, (maximalIdeal.isMaximal R).isPrime.radical, inf_idem]
  rw [pow_succ, ← mul_assoc]
  change generatorLength (J * m) = generatorLength J + 1
  rw [generatorLength_eq_parameter hr hxm hJm, generatorLength_eq_parameter hrad hxm hJ]
  exact parameter_length_growth hprime hpid hy hm hr

/-- The minimum number of generators increases by one at each step starting
at the full Dao number of a maximal-ideal-primary ideal. -/
theorem spanFinrank_succ_of_daoNumber_le (hdim : ringKrullDim R = 2)
    (I : Ideal R) (hI : I.radical = m) (n : ℕ)
    (hn : daoNumber hdim .full I hI ≤ n) :
    (I * m ^ (n + 1)).spanFinrank = (I * m ^ n).spanFinrank + 1 := by
  have h := generatorLength_succ_of_daoNumber_le hdim I hI n hn
  rw [generatorLength_eq_spanFinrank, generatorLength_eq_spanFinrank, ← Nat.cast_succ] at h
  exact ENat.natCast_inj.mp h

end DaoSubadditivity
