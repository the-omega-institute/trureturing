/- GID: D5/S3/Algebra/CommutativeAlgebra/RegularParameterLocalization
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/RegularParameterLocalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Self-injectivity after localization at a regular parameter. -/

module

public import D5.S3.Algebra.CommutativeAlgebra.RegularParameterPowers
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Submodule

/-! Self-injectivity after inverting a regular parameter. -/

public section

namespace D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization

open Ideal IsLocalRing IsLocalizedModule
open scoped Pointwise

set_option autoImplicit false

/-- If the quotient by a regular parameter in a Noetherian local ring is Artinian and
self-injective, then the localization obtained by inverting that parameter is self-injective. -/
theorem injective_away {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {t : R}
    (ht : t ∈ maximalIdeal R) (hreg : Function.Injective (fun x : R => t * x))
    [IsArtinianRing (R ⧸ Ideal.span ({t} : Set R))]
    (hinj : Module.Injective (R ⧸ Ideal.span ({t} : Set R)) (R ⧸ Ideal.span ({t} : Set R))) :
    Module.Injective (Localization.Away t) (Localization.Away t) := by
  let T : Ideal R := Ideal.span {t}
  have hT : T ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    ((span_singleton_le_iff_mem (maximalIdeal R)).mpr ht)
  have hTpow (n : ℕ) : T ^ n = Ideal.span ({t ^ n} : Set R) := Ideal.span_singleton_pow t n
  have hpower (n : ℕ) (N : Submodule R R) : T ^ n • N = t ^ n • N := by
    rw [hTpow, Submodule.ideal_span_singleton_smul]
  let S := Localization.Away t
  let P := Submonoid.powers t
  let ℓ := Algebra.linearMap R S
  apply Module.Baer.injective
  intro J
  obtain ⟨I, rfl⟩ : ∃ I : Ideal R, I.localized' S P ℓ = J :=
    ⟨J.comap (algebraMap R S), by
      rw [Ideal.localized'_eq_map]
      exact IsLocalization.map_under P S J⟩
  intro f
  let i := I.toLocalized' S P ℓ
  let _ : Module.FinitePresentation R I := Module.finitePresentation_of_finite R I
  -- Finite presentation clears a single denominator for the entire ideal map.
  obtain ⟨⟨g, a⟩, ha : a.1 • f = mapExtendScalars P i ℓ S g⟩ :=
    IsLocalizedModule.surj P (mapExtendScalars P i ℓ S) f
  obtain ⟨k, hk⟩ := T.exists_pow_inf_eq_pow_smul (I : Submodule R R)
  let w : I →ₗ[R] R := t ^ k • g
  let restriction := LinearMap.lcomp R R I.subtype
  let Q := (I →ₗ[R] R) ⧸ LinearMap.range restriction
  let π : (I →ₗ[R] R) →ₗ[R] Q := (LinearMap.range restriction).mkQ
  -- Artin–Rees makes the fixed multiple w descend modulo every power above k.
  have approximate (n : ℕ) : ∃ b : R, ∀ x : I,
      w x - b * (x : R) ∈ Ideal.span ({t ^ (k + n + 1)} : Set R) := by
    let K : Ideal R := Ideal.span {t ^ (k + n + 1)}
    let q := Algebra.linearMap R (R ⧸ K)
    let Jq := I.map (Ideal.Quotient.mk K)
    let qi : I →ₗ[R] Jq := (q.comp I.subtype).codRestrict (Jq.restrictScalars R) (fun x =>
      Ideal.mem_map_of_mem (Ideal.Quotient.mk K) x.property)
    have hqi : Function.Surjective qi := by
      intro y
      obtain ⟨x, hx, heq⟩ :=
        (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective).mp
          y.property
      exact ⟨⟨x, hx⟩, Subtype.ext heq⟩
    have hker : LinearMap.ker qi ≤ LinearMap.ker (q.comp w) := by
      intro x hx
      have hxK : (x : R) ∈ K := Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg Subtype.val (LinearMap.mem_ker.mp hx))
      have hxInf : (x : R) ∈ T ^ (k + n + 1) • (⊤ : Submodule R R) ⊓ I := by
        refine ⟨?_, x.property⟩
        rwa [smul_eq_mul, ← Ideal.one_eq_top, mul_one, hTpow]
      rw [hk _ (by omega), show k + n + 1 - k = n + 1 by omega, hpower] at hxInf
      obtain ⟨y, hy, hyx⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hxInf
      have heq : t ^ (n + 1) • (⟨y, hy.2⟩ : I) = x := Subtype.ext hyx
      apply LinearMap.mem_ker.mpr
      change Ideal.Quotient.mk K (w x) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [← heq, LinearMap.map_smul]
      refine Ideal.mem_span_singleton.mpr ⟨g ⟨y, hy.2⟩, ?_⟩
      change t ^ (n + 1) * (t ^ k * g ⟨y, hy.2⟩) = _
      rw [← mul_assoc, ← pow_add, show n + 1 + k = k + n + 1 by omega]
    let fq : Jq →ₗ[R ⧸ K] (R ⧸ K) :=
      (qi.liftOfSurjective hqi ⟨q.comp w, hker⟩).extendScalarsOfSurjective
        (show Function.Surjective (algebraMap R (R ⧸ K)) from Ideal.Quotient.mk_surjective)
    have hfq (x : I) : fq (qi x) = q (w x) := LinearMap.equivOfSurjective_apply hqi hker
    have injK : Module.Injective (R ⧸ K) (R ⧸ K) :=
      RegularParameterPowers.injective_quotient_span_pow ht hreg hinj (k + n)
    obtain ⟨F, hF⟩ := Module.Baer.of_injective injK Jq fq
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (F 1)
    refine ⟨b, fun x => Ideal.Quotient.eq.mp ?_⟩
    have hFx : F (q x) = q (w x) := (hF _ (qi x).property).trans (hfq x)
    have hmul : F (q x) = q x * F 1 := by
      simpa only [smul_eq_mul, mul_one] using F.map_smul (q x) 1
    rw [map_mul, hb, mul_comm]
    exact hFx.symm.trans hmul
  -- The class of w in the cokernel of restriction lies in all powers of (t).
  have hwAll : π w ∈ (⨅ n : ℕ, T ^ n • ⊤ : Submodule R Q) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨b, hb⟩ := approximate n
    let m := k + n + 1
    let B := LinearMap.lsmul R R b
    let e := w - restriction B
    let L := LinearMap.lsmul R R (t ^ m)
    have hL : Function.Injective L := IsLeftRegular.pow m hreg
    have he (x : I) : e x ∈ LinearMap.range L := by
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hb x)
      exact ⟨y, hy.symm⟩
    let v := (LinearEquiv.ofInjective L hL).symm.toLinearMap.comp
      (e.codRestrict (LinearMap.range L) he)
    have hv : t ^ m • v = e := by
      ext x
      exact LinearEquiv.ofInjective_symm_apply L (h := hL) ⟨e x, he x⟩
    have hπ : π e = π w := by
      have hB : π (restriction B) = 0 := Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨B, rfl⟩
      rw [show e = w - restriction B from rfl, map_sub, hB, sub_zero]
    rw [← hπ, ← hv, map_smul]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [hTpow]
    exact Ideal.mem_span_singleton.mpr ⟨t ^ (k + 1), by rw [← pow_add]; congr 1 <;> omega⟩
  rw [T.iInf_pow_smul_eq_bot_of_isLocalRing hT, Submodule.mem_bot] at hwAll
  obtain ⟨F, hF⟩ := (Submodule.Quotient.mk_eq_zero _).mp hwAll
  have hw (x : I) : F x = t ^ k * g x :=
    LinearMap.congr_fun hF x
  -- The two factors used to clear denominators and descend are units in S.
  obtain ⟨u, hu⟩ := IsLocalization.map_units S a
  obtain ⟨v, hv⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := S) t k
  let c : S := (↑(u * v)⁻¹ : S)
  let G := LinearMap.lsmul S S (c * ℓ (F 1))
  have hG (x : I.localized' S P ℓ) : G x = f x := by
    have hscaled (x : I) : (↑(u * v) : S) * f (i x) = ℓ (F x) := by
      have hax := LinearMap.congr_fun ha (i x)
      simp only [mapExtendScalars_apply_apply, IsLocalizedModule.map_apply, LinearMap.smul_apply,
        Algebra.smul_def] at hax
      change (↑u : S) * ↑v * f (i x) = algebraMap R S (F x)
      rw [mul_assoc, mul_left_comm (↑u : S), hu, hax, hw, map_mul, hv, map_pow]
      rfl
    suffices (G.comp (I.localized' S P ℓ).subtype).restrictScalars R =
        f.restrictScalars R by exact LinearMap.congr_fun this x
    apply IsLocalizedModule.linearMap_ext P i ℓ
    ext y
    change (c * ℓ (F 1)) * ℓ y = f (i y)
    have hFy : F (y : R) = (y : R) * F 1 := by
      simpa only [smul_eq_mul, mul_one] using F.map_smul (y : R) 1
    change c * algebraMap R S (F 1) * algebraMap R S (y : R) = f (i y)
    rw [mul_assoc, mul_comm (algebraMap R S (F 1)), ← map_mul, ← hFy]
    change c * ℓ (F y) = f (i y)
    rw [← hscaled, ← mul_assoc]
    change ((↑((u * v)⁻¹) : S) * ↑(u * v)) * f (i y) = f (i y)
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  exact ⟨G, fun x hx => hG ⟨x, hx⟩⟩

end D5.S3.Algebra.CommutativeAlgebra.RegularParameterLocalization
