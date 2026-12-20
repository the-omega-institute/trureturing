/- GID: D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/InitialBranches
   generality: G
   mirror-B: D5/B/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/InitialBranches
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Minimal-prime self-injectivity for polynomial and truncated polynomial branches. -/

module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import D5.S3.Algebra.CommutativeAlgebra.ArtinianLocalSocle
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Submodule
public import D5.S3.Algebra.CommutativeAlgebra.TruncatedPolynomialSocle
public import Mathlib.RingTheory.Nilpotent.Basic

/-! Minimal-prime self-injectivity for polynomial and truncated polynomial branches. -/

public section

namespace InitialBranches

open Polynomial

set_option autoImplicit false
set_option warningAsError true

variable {A : Type*} [CommRing A]

noncomputable abbrev polynomialBranch (C₀ : Ideal A) : Ideal A[X] := C₀.map C

noncomputable abbrev truncationBranch (N : Ideal A) (d : ℕ) : Ideal A[X] :=
  N.map C ⊔ Ideal.span ({X ^ d} : Set A[X])

noncomputable abbrev initialIdeal (C₀ N : Ideal A) (d : ℕ) : Ideal A[X] :=
  polynomialBranch C₀ ⊓ truncationBranch N d

private theorem exclusive_branch (C₀ N : Ideal A) {d : ℕ} (hd : 0 < d)
    (P : Ideal A[X]) (hP : P ∈ (initialIdeal C₀ N d).minimalPrimes) :
    (P ∈ (polynomialBranch C₀).minimalPrimes ∧ ¬ truncationBranch N d ≤ P) ∨
    (P ∈ (truncationBranch N d).minimalPrimes ∧ ¬ polynomialBranch C₀ ≤ P) := by
  have hprime := hP.isPrime
  have hnot (hC : polynomialBranch C₀ ≤ P) (hN : truncationBranch N d ≤ P) : False := by
    have hX : (X : A[X]) ∈ P :=
      (hprime.pow_mem_iff_mem d hd).mp
        ((le_sup_right.trans hN) (Ideal.subset_span (Set.mem_singleton _)))
    let K : Ideal A[X] := (P.comap C).map C
    have hK : K.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr (hprime.comap C)
    have hKP : K ≤ P := Ideal.map_comap_le
    have hCK : polynomialBranch C₀ ≤ K :=
      Ideal.map_mono (Ideal.map_le_iff_le_comap.mp hC)
    have hPK : P ≤ K := hP.2 ⟨hK, inf_le_left.trans hCK⟩ hKP
    have hOne : (1 : A) ∈ P.comap C := by
      simpa using (Ideal.mem_map_C_iff.mp (hPK hX)) 1
    exact (hprime.comap C).ne_top ((Ideal.eq_top_iff_one _).mpr hOne)
  rcases hprime.inf_le.mp hP.le with hC | hN
  · exact Or.inl ⟨⟨⟨hprime, hC⟩, fun Q hQ hQP =>
      hP.2 ⟨hQ.1, inf_le_left.trans hQ.2⟩ hQP⟩, hnot hC⟩
  · exact Or.inr ⟨⟨⟨hprime, hN⟩, fun Q hQ hQP =>
      hP.2 ⟨hQ.1, inf_le_right.trans hQ.2⟩ hQP⟩, fun hC => hnot hC hN⟩

theorem primeCompl_eq {R : Type*} [CommRing R] {p q : Ideal R}
    [p.IsPrime] [q.IsPrime] (h : p = q) : p.primeCompl = q.primeCompl := by
  subst q
  rfl

private noncomputable def atPrime_quotient_equiv {R : Type*} [CommRing R]
    (I P : Ideal R) [P.IsPrime] (q : Ideal (R ⧸ I)) [q.IsPrime]
    (hq : q.comap (Ideal.Quotient.mk I) = P) :
    Localization.AtPrime q ≃+*
      (Localization.AtPrime P ⧸ I.map (algebraMap R (Localization.AtPrime P))) := by
  let U := Localization.AtPrime P
  let V := U ⧸ I.map (algebraMap R U)
  have hc : Algebra.algebraMapSubmonoid (R ⧸ I) P.primeCompl = q.primeCompl := by
    rw [← primeCompl_eq hq]
    exact Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective q
  let : IsLocalization q.primeCompl V := by
    rw [← hc]
    dsimp only [V, U]
    infer_instance
  exact (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) V).toRingEquiv

/-- At each minimal prime the initial quotient has the same local ring as its surviving branch. -/
private theorem localize_surviving_branch (C₀ N : Ideal A) {d : ℕ} (hd : 0 < d)
    (q : Ideal (A[X] ⧸ initialIdeal C₀ N d))
    (hq : q ∈ minimalPrimes (A[X] ⧸ initialIdeal C₀ N d)) :
    letI : q.IsPrime := hq.isPrime
    (∃ (r : Ideal (A[X] ⧸ polynomialBranch C₀))
        (hr : r ∈ minimalPrimes (A[X] ⧸ polynomialBranch C₀)),
      letI : r.IsPrime := hr.isPrime
      r.comap (Ideal.Quotient.mk _) = q.comap (Ideal.Quotient.mk _) ∧
      Nonempty (Localization.AtPrime q ≃+* Localization.AtPrime r)) ∨
    (∃ (r : Ideal (A[X] ⧸ truncationBranch N d))
        (hr : r ∈ minimalPrimes (A[X] ⧸ truncationBranch N d)),
      letI : r.IsPrime := hr.isPrime
      r.comap (Ideal.Quotient.mk _) = q.comap (Ideal.Quotient.mk _) ∧
      Nonempty (Localization.AtPrime q ≃+* Localization.AtPrime r)) := by
  let : q.IsPrime := hq.isPrime
  let P := q.comap (Ideal.Quotient.mk (initialIdeal C₀ N d))
  have hP : P ∈ (initialIdeal C₀ N d).minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨q, hq, rfl⟩
  let : P.IsPrime := hP.isPrime
  let U := Localization.AtPrime P
  let f : A[X] →+* U := algebraMap _ _
  let e := atPrime_quotient_equiv (initialIdeal C₀ N d) P q rfl
  have liftBranch (K : Ideal A[X]) (hK : P ∈ K.minimalPrimes)
      (heq : (initialIdeal C₀ N d).map f = K.map f) :
      ∃ (r : Ideal (A[X] ⧸ K)) (hr : r ∈ minimalPrimes (A[X] ⧸ K)),
        letI : r.IsPrime := hr.isPrime
        r.comap (Ideal.Quotient.mk _) = P ∧
        Nonempty (Localization.AtPrime q ≃+* Localization.AtPrime r) := by
    rw [Ideal.minimalPrimes_eq_comap] at hK
    obtain ⟨r, hr, hrP⟩ := hK
    let : r.IsPrime := hr.isPrime
    exact ⟨r, hr, hrP, ⟨e.trans ((Ideal.quotEquivOfEq heq).trans
      (atPrime_quotient_equiv K P r hrP).symm)⟩⟩
  rcases exclusive_branch C₀ N hd P hP with hC | hN
  · left
    apply liftBranch _ hC.1
    change ((polynomialBranch C₀) ⊓ (truncationBranch N d)).map f = _
    rw [IsLocalization.map_inf P.primeCompl,
      IsLocalization.AtPrime.map_eq_top_of_not_le (S := U) hC.2, inf_top_eq]
  · right
    apply liftBranch _ hN.1
    change ((polynomialBranch C₀) ⊓ (truncationBranch N d)).map f = _
    rw [IsLocalization.map_inf P.primeCompl,
      IsLocalization.AtPrime.map_eq_top_of_not_le (S := U) hN.2, top_inf_eq]


end InitialBranches

namespace InitialBranches

open Polynomial D5.S3.Algebra.CommutativeAlgebra

set_option autoImplicit false
set_option warningAsError true

variable {R : Type*} [CommRing R]

theorem comap_map_C (p : Ideal R) : (p.map C).comap C = p := by
  ext x
  change C x ∈ p.map C ↔ x ∈ p
  exact ⟨fun hx => by simpa using (Ideal.mem_map_C_iff.mp hx) 0,
    Ideal.mem_map_of_mem C⟩

private theorem polynomial_minimal_prime (P : Ideal R[X]) (hP : P ∈ minimalPrimes R[X]) :
    P = (P.comap C).map C ∧ P.comap C ∈ minimalPrimes R := by
  let p := P.comap C
  have hp := hP.isPrime.comap C
  have hPp : P = p.map C :=
    le_antisymm (hP.2 ⟨(Ideal.isPrime_map_C_iff_isPrime _).mpr hp, bot_le⟩
      Ideal.map_comap_le) Ideal.map_comap_le
  refine ⟨hPp, ⟨⟨hp, bot_le⟩, ?_⟩⟩
  intro q hq hqp
  have h := hP.2 ⟨(Ideal.isPrime_map_C_iff_isPrime _).mpr hq.1, bot_le⟩
    ((Ideal.map_mono hqp).trans_eq hPp.symm)
  have hle : p.map C ≤ q.map C := hPp ▸ h
  exact (comap_map_C q) ▸ (Ideal.map_le_iff_le_comap.mp hle)

attribute [local instance] Polynomial.algebra

theorem polynomial_coeff_localization (p : Ideal R) [p.IsPrime] :
    let B := Localization.AtPrime p
    let M := (IsLocalRing.maximalIdeal B).map (C : B →+* B[X])
    letI : M.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
    letI : (p.map C).IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
    Nonempty (Localization.AtPrime (p.map C) ≃+* Localization.AtPrime M) := by
  let B := Localization.AtPrime p
  let M := (IsLocalRing.maximalIdeal B).map (C : B →+* B[X])
  let : M.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let : (p.map C).IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let L := Localization.AtPrime M
  let : IsLocalization (p.primeCompl.map (C : R →+* R[X])) B[X] :=
    Polynomial.isLocalization p.primeCompl B
  let : IsScalarTower R[X] B[X] L := inferInstance
  have heq : M.comap (algebraMap R[X] B[X]) = p.map C := by
    ext f
    change f.map (algebraMap R B) ∈ M ↔ f ∈ p.map C
    have hc : (IsLocalRing.maximalIdeal B).comap (algebraMap R B) = p := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p B]
      exact Ideal.under_map_of_isLocalizationAtPrime (S := B) p le_rfl
    constructor
    · intro hf
      apply Ideal.mem_map_C_iff.mpr
      intro i
      rw [← hc]
      change algebraMap R B (f.coeff i) ∈ IsLocalRing.maximalIdeal B
      rw [← coeff_map]
      exact Ideal.mem_map_C_iff.mp hf i
    · intro hf
      apply Ideal.mem_map_C_iff.mpr
      intro i
      rw [coeff_map]
      change f.coeff i ∈ (IsLocalRing.maximalIdeal B).comap (algebraMap R B)
      rw [hc]
      exact Ideal.mem_map_C_iff.mp hf i
  have hloc : IsLocalization (M.comap (algebraMap R[X] B[X])).primeCompl L :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (p.primeCompl.map (C : R →+* R[X])) L M
  let : IsLocalization (p.map C).primeCompl L := primeCompl_eq heq ▸ hloc
  exact ⟨(IsLocalization.algEquiv (p.map C).primeCompl
    (Localization.AtPrime (p.map C)) L).toRingEquiv⟩

private abbrev SimpleSocle (B : Type*) [CommRing B] [IsLocalRing B] : Prop :=
  ∀ h : B, h ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal B, a * h = 0) →
    ∀ z : B, (∀ a ∈ IsLocalRing.maximalIdeal B, a * z = 0) → ∃ b : B, b * h = z

private theorem polynomial_localization_simpleSocle {B : Type*} [CommRing B] [IsLocalRing B]
    (hsimple : SimpleSocle B) :
    let M := (IsLocalRing.maximalIdeal B).map (C : B →+* B[X])
    letI : M.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
    SimpleSocle (Localization.AtPrime M) := by
  classical
  let m := IsLocalRing.maximalIdeal B
  let M := m.map (C : B →+* B[X])
  let : M.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let L := Localization.AtPrime M
  let f : B[X] →+* L := algebraMap _ _
  have reg : M.primeCompl ≤ nonZeroDivisors B[X] := by
    intro g hg
    have hx : ∃ i, g.coeff i ∉ m := by
      by_contra! h
      exact hg (Ideal.mem_map_C_iff.mpr h)
    obtain ⟨i, hi⟩ := hx
    exact Polynomial.mem_nonZeroDivisors_of_coeff_mem i
      ((IsLocalRing.notMem_maximalIdeal.mp hi).mem_nonZeroDivisors)
  have hinj : Function.Injective f := IsLocalization.injective L reg
  have coeffSocle (x : L) (hx : ∀ a ∈ IsLocalRing.maximalIdeal L, a * x = 0)
      (g : B[X]) (s : M.primeCompl) (he : IsLocalization.mk' L g s = x)
      (i : ℕ) (a : B) (ha : a ∈ m) : a * g.coeff i = 0 := by
    have hm : f (C a) ∈ IsLocalRing.maximalIdeal L := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal M L]
      exact Ideal.mem_map_of_mem f (Ideal.mem_map_of_mem C ha)
    have hz : f (C a * g) = 0 := by
      rw [map_mul, ← IsLocalization.mk'_spec L g s, he, ← mul_assoc, hx _ hm, zero_mul]
    have hp : C a * g = 0 := hinj (by simpa only [map_zero] using hz)
    simpa using congrArg (fun q : B[X] => q.coeff i) hp
  have factor (g : B[X]) (s : M.primeCompl) (c : B) (hc : c ≠ 0)
      (hca : ∀ a ∈ m, a * c = 0) (hg : ∀ i, ∀ a ∈ m, a * g.coeff i = 0) :
      ∃ b : B[X], b * C c = g ∧ IsLocalization.mk' L b s * f (C c) =
        IsLocalization.mk' L g s := by
    have hg' : g ∈ (Ideal.span ({c} : Set B)).map C := Ideal.mem_map_C_iff.mpr fun i => by
      obtain ⟨v, hv⟩ := hsimple c hc hca _ (hg i)
      exact Ideal.mem_span_singleton.mpr ⟨v, by simpa only [mul_comm] using hv.symm⟩
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hg'
    obtain ⟨b, hb⟩ := hg'
    have hb' : b * C c = g := by simpa only [mul_comm] using hb.symm
    refine ⟨b, hb', ?_⟩
    rw [← IsLocalization.mk'_one (M := M.primeCompl) (S := L) (C c),
      ← IsLocalization.mk'_mul, mul_one, hb']
  change SimpleSocle L
  intro h hh hAnn z zAnn
  obtain ⟨g, s, hgs⟩ := IsLocalization.exists_mk'_eq M.primeCompl (h : L)
  obtain ⟨k, t, hkt⟩ := IsLocalization.exists_mk'_eq M.primeCompl (z : L)
  have hg : g ≠ 0 := by
    intro he
    exact hh (by simpa [he] using hgs.symm)
  obtain ⟨i, hi⟩ : ∃ i, g.coeff i ≠ 0 := by
    by_contra! hz
    exact hg (Polynomial.ext fun j => by simp [hz j])
  obtain ⟨u, hu, hu'⟩ :=
    factor g s (g.coeff i) hi (coeffSocle h hAnn g s hgs i) (coeffSocle h hAnn g s hgs)
  obtain ⟨v, _, hv'⟩ :=
    factor k t (g.coeff i) hi (coeffSocle h hAnn g s hgs i) (coeffSocle z zAnn k t hkt)
  have huM : u ∉ M := by
    intro hum
    have he : u.coeff i * g.coeff i = g.coeff i := by
      simpa only [coeff_mul_C] using congrArg (fun q : B[X] => q.coeff i) hu
    exact hi (he ▸ coeffSocle h hAnn g s hgs i _ (Ideal.mem_map_C_iff.mp hum i))
  have hunit : IsUnit (IsLocalization.mk' L u s) := by
    have hm : IsUnit (IsLocalization.mk' L u s * f s) := by
      rw [show IsLocalization.mk' L u s * f s = f u from IsLocalization.mk'_spec L u s]
      exact IsLocalization.map_units L (⟨u, huM⟩ : M.primeCompl)
    exact (IsUnit.mul_iff.mp hm).1
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  refine ⟨IsLocalization.mk' L v t * w, ?_⟩
  rw [← hgs, ← hu', mul_assoc, ← mul_assoc w, hw, one_mul, hv', hkt]

theorem transport_injective {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (h : Module.Injective A A) : Module.Injective B B :=
  let := h
  Module.Injective.of_ringEquiv e e.toSemilinearEquiv

theorem artinian_at_minimal [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    IsArtinianRing (Localization.AtPrime p) := by
  let : Ring.KrullDimLE 0 (Localization.AtPrime p) :=
    Ring.KrullDimLE.of_isLocalization p hp _
  let : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

theorem polynomial_injective [IsNoetherianRing R]
    (h : ∀ p (hp : p ∈ minimalPrimes R),
      letI : p.IsPrime := hp.isPrime
      Module.Injective (Localization.AtPrime p) (Localization.AtPrime p))
    (P : Ideal R[X]) (hP : P ∈ minimalPrimes R[X]) :
    letI : P.IsPrime := hP.isPrime
    Module.Injective (Localization.AtPrime P) (Localization.AtPrime P) := by
  let : P.IsPrime := hP.isPrime
  let p := P.comap C
  obtain ⟨hPp, hp⟩ := polynomial_minimal_prime P hP
  let : p.IsPrime := hp.isPrime
  let : (p.map C).IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let B := Localization.AtPrime p
  let M := (IsLocalRing.maximalIdeal B).map (C : B →+* B[X])
  let : M.IsPrime := (Ideal.isPrime_map_C_iff_isPrime _).mpr inferInstance
  let L := Localization.AtPrime M
  let : IsArtinianRing B := artinian_at_minimal p hp
  let : IsArtinianRing (Localization.AtPrime P) := artinian_at_minimal P hP
  obtain ⟨e⟩ := polynomial_coeff_localization p
  let e' : Localization.AtPrime P ≃+* L :=
    (Localization.localRingEquiv P (p.map C) (RingEquiv.refl R[X])
      (by change P = p.map C; exact hPp)).trans e
  let : IsArtinianRing L :=
    e'.isArtinianRing
  exact transport_injective e'.symm
    (ArtinianLocalSocle.injective_iff_socle_generated.mpr
      (polynomial_localization_simpleSocle
        (ArtinianLocalSocle.injective_iff_socle_generated.mp (h p hp))))


end InitialBranches

namespace InitialBranches

open Polynomial D5.S3.Algebra.CommutativeAlgebra TruncatedPolynomialSocle

set_option autoImplicit false
set_option warningAsError true

variable {R : Type*} [CommRing R]

private noncomputable def truncConstant (d : ℕ) (hd : 0 < d) : Truncated R d →+* R :=
  Ideal.Quotient.lift (powerIdeal R d) constantCoeff fun _ hp =>
    X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hp) 0 hd

private theorem truncConstant_surjective {d : ℕ} (hd : 0 < d) :
    Function.Surjective (truncConstant (R := R) d hd) :=
  fun r => ⟨mk d (C r), coeff_C_zero⟩

private theorem trunc_sub_constant_nilpotent (d : ℕ) (f : R[X]) :
    IsNilpotent (mk d f - mk d (C f.constantCoeff)) := by
  obtain ⟨g, hg⟩ := Polynomial.X_dvd_sub_C (p := f)
  have hX : IsNilpotent (mk d (X : R[X])) := by
    refine ⟨d, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [← map_sub, constantCoeff_apply, hg, map_mul]
  exact (Commute.all _ _).isNilpotent_mul_right hX

private theorem truncation_minimal_prime {d : ℕ} (hd : 0 < d)
    (P : Ideal (Truncated R d)) (hP : P ∈ minimalPrimes (Truncated R d)) :
    ∃ p ∈ minimalPrimes R, P = p.comap (truncConstant d hd) := by
  let f := truncConstant (R := R) d hd
  have hsurj := truncConstant_surjective (R := R) hd
  have hker : RingHom.ker f ≤ P := by
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    change g.constantCoeff = 0 at hx
    have hn := trunc_sub_constant_nilpotent d g
    rw [hx, map_zero, map_zero, sub_zero] at hn
    obtain ⟨n, hn⟩ := hn
    exact hP.isPrime.mem_of_pow_mem n (hn ▸ P.zero_mem)
  have hm : P ∈ (RingHom.ker f).minimalPrimes := ⟨⟨hP.isPrime, hker⟩,
    fun Q hQ hQP => hP.2 ⟨hQ.1, bot_le⟩ hQP⟩
  have hcomap := Ideal.comap_minimalPrimes_eq_of_surjective (f := f) hsurj (⊥ : Ideal R)
  rw [RingHom.ker_eq_comap_bot, hcomap] at hm
  obtain ⟨p, hp, hpP⟩ := hm
  exact ⟨p, hp, hpP.symm⟩

attribute [local instance] Polynomial.algebra

private theorem map_powerIdeal {B : Type*} [CommRing B] (f : R →+* B) (d : ℕ) :
    (powerIdeal R d).map (mapRingHom f) = powerIdeal B d := by
  rw [powerIdeal, Ideal.map_span, Set.image_singleton]
  change Ideal.span ({(X ^ d : R[X]).map f} : Set B[X]) = _
  rw [Polynomial.map_pow, Polynomial.map_X]

private theorem truncation_coeff_localization {d : ℕ} (hd : 0 < d) (p : Ideal R) [p.IsPrime]
    (P : Ideal (Truncated R d)) [P.IsPrime] (hP : P = p.comap (truncConstant d hd)) :
    Nonempty (Localization.AtPrime P ≃+* Truncated (Localization.AtPrime p) d) := by
  let B := Localization.AtPrime p
  let f : R[X] →+* B[X] := algebraMap _ _
  let S := p.primeCompl.map (C : R →+* R[X])
  let K := powerIdeal R d
  let J := powerIdeal B d
  let T := Truncated B d
  let U := Truncated R d
  let : IsLocalization S B[X] := Polynomial.isLocalization p.primeCompl B
  have hK : K.map f = J := map_powerIdeal (algebraMap R B) d
  let g : U →+* T := Ideal.quotientMap J f (hK ▸ Ideal.le_comap_map)
  let : Algebra U T := g.toAlgebra
  have hST : IsLocalization (S.map (mk d : R[X] →+* U)) T := by
    refine IsLocalization.of_surjective S B[X] (mk d : R[X] →+* U)
      Ideal.Quotient.mk_surjective (mk d : B[X] →+* T) Ideal.Quotient.mk_surjective ?_ ?_
    · exact (Ideal.quotientMap_comp_mk _).symm
    · rw [Ideal.mk_ker, Ideal.mk_ker, hK]
  let : IsLocalization (S.map (mk d : R[X] →+* U)) T := hST
  have hsub : S.map (mk d : R[X] →+* U) ≤ P.primeCompl := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [Ideal.mem_primeCompl_iff, hP, Ideal.mem_comap]
    change (C a).constantCoeff ∉ p
    simpa using ha
  have hunits (x : U) (hx : x ∈ P.primeCompl) : IsUnit (algebraMap U T x) := by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_primeCompl_iff, hP, Ideal.mem_comap] at hx
    change v.constantCoeff ∉ p at hx
    have hc : IsUnit (algebraMap R B v.constantCoeff) :=
      IsLocalization.map_units B (⟨v.constantCoeff, hx⟩ : p.primeCompl)
    have hu : IsUnit (mk d (C (algebraMap R B v.constantCoeff))) :=
      hc.map ((mk d).comp C)
    have hn := trunc_sub_constant_nilpotent d (v.map (algebraMap R B))
    rw [constantCoeff_apply, coeff_map, ← constantCoeff_apply] at hn
    change IsUnit (mk d (v.map (algebraMap R B)))
    simpa only [add_sub_cancel] using hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  let : IsLocalization P.primeCompl T :=
    IsLocalization.of_le (S.map (mk d : R[X] →+* U)) P.primeCompl hsub hunits
  exact ⟨(IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) T).toRingEquiv⟩

theorem truncation_injective [IsNoetherianRing R] {d : ℕ} (hd : 0 < d)
    (h : ∀ p (hp : p ∈ minimalPrimes R),
      letI : p.IsPrime := hp.isPrime
      Module.Injective (Localization.AtPrime p) (Localization.AtPrime p))
    (P : Ideal (Truncated R d)) (hP : P ∈ minimalPrimes (Truncated R d)) :
    letI : P.IsPrime := hP.isPrime
    Module.Injective (Localization.AtPrime P) (Localization.AtPrime P) := by
  let : P.IsPrime := hP.isPrime
  obtain ⟨p, hp, heq⟩ := truncation_minimal_prime hd P hP
  let : p.IsPrime := hp.isPrime
  let B := Localization.AtPrime p
  obtain ⟨e⟩ := truncation_coeff_localization hd p P heq
  let : IsArtinianRing B := artinian_at_minimal p hp
  let : IsArtinianRing (Localization.AtPrime P) := artinian_at_minimal P hP
  let : IsArtinianRing (Truncated B d) := e.isArtinianRing
  let : IsLocalRing (Truncated B d) := TruncatedPolynomialSocle.isLocalRing hd
  have ht : Module.Injective (Truncated B d) (Truncated B d) :=
    ArtinianLocalSocle.injective_iff_socle_generated.mpr
      (TruncatedPolynomialSocle.simpleSocle hd
        (ArtinianLocalSocle.injective_iff_socle_generated.mp (h p hp)))
  exact transport_injective (A := Truncated B d) (B := Localization.AtPrime P) e.symm ht


end InitialBranches

namespace InitialBranches

open Polynomial D5.S3.Algebra.CommutativeAlgebra TruncatedPolynomialSocle

set_option autoImplicit false
set_option warningAsError true

abbrev InjectiveAtMinimalPrimes (R : Type*) [CommRing R] : Prop :=
  ∀ p (hp : p ∈ minimalPrimes R), letI : p.IsPrime := hp.isPrime
    Module.Injective (Localization.AtPrime p) (Localization.AtPrime p)

theorem injective_atMinimalPrimes_of_equiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (h : InjectiveAtMinimalPrimes B) : InjectiveAtMinimalPrimes A := by
  intro q hq
  let : q.IsPrime := hq.isPrime
  let p := q.comap e.symm
  have hpp : p.IsPrime := hq.isPrime.comap e.symm
  let : p.IsPrime := hpp
  have heq : q = p.comap e := by
    ext x
    change x ∈ q ↔ e.symm (e x) ∈ q
    rw [e.symm_apply_apply]
  have hp : p ∈ minimalPrimes B := by
    refine ⟨⟨hpp, bot_le⟩, ?_⟩
    intro r hr hrp
    apply (Ideal.comap_le_comap_iff_of_surjective e e.surjective p r).mp
    rw [← heq]
    exact hq.2 ⟨hr.1.comap e, bot_le⟩ (heq ▸ Ideal.comap_mono hrp)
  exact transport_injective (Localization.localRingEquiv q p e heq).symm (h p hp)

variable {A : Type*} [CommRing A]

noncomputable def polynomial_quotient_equiv (C₀ : Ideal A) :
    (A[X] ⧸ polynomialBranch C₀) ≃+* (A ⧸ C₀)[X] := by
  let f := mapRingHom (Ideal.Quotient.mk C₀)
  have hk : RingHom.ker f = polynomialBranch C₀ := by
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker]
  have hs : Function.Surjective f :=
    Polynomial.map_surjective (Ideal.Quotient.mk C₀) Ideal.Quotient.mk_surjective
  exact (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)

noncomputable def truncation_quotient_equiv (N : Ideal A) (d : ℕ) :
    (A[X] ⧸ truncationBranch N d) ≃+* Truncated (A ⧸ N) d := by
  let K := polynomialBranch N
  let J := powerIdeal A d
  let e := polynomial_quotient_equiv N
  have he : (e : (A[X] ⧸ K) →+* (A ⧸ N)[X]).comp (Ideal.Quotient.mk K) =
      mapRingHom (Ideal.Quotient.mk N) := rfl
  have hmap : (J.map (Ideal.Quotient.mk K)).map (e : (A[X] ⧸ K) →+* (A ⧸ N)[X]) =
      powerIdeal (A ⧸ N) d := by
    rw [Ideal.map_map, he]
    exact map_powerIdeal (Ideal.Quotient.mk N) d
  exact (DoubleQuot.quotQuotEquivQuotSup K J).symm.trans
    (Ideal.quotientEquiv _ _ e hmap.symm)

/-- The minimal-prime localizations of the two-branch initial quotient are self-injective
when the corresponding localizations of both coefficient quotients are self-injective. -/
theorem initial_quotient_injective [IsNoetherianRing A]
    (C₀ N : Ideal A) {d : ℕ} (hd : 0 < d)
    (hC : InjectiveAtMinimalPrimes (A ⧸ C₀))
    (hN : InjectiveAtMinimalPrimes (A ⧸ N)) :
    InjectiveAtMinimalPrimes (A[X] ⧸ initialIdeal C₀ N d) := by
  intro q hq
  let : q.IsPrime := hq.isPrime
  rcases localize_surviving_branch C₀ N hd q hq with h | h
  · obtain ⟨r, hr, _, ⟨e⟩⟩ := h
    let : r.IsPrime := hr.isPrime
    exact transport_injective e.symm
      (injective_atMinimalPrimes_of_equiv (polynomial_quotient_equiv C₀)
        (polynomial_injective hC) r hr)
  · obtain ⟨r, hr, _, ⟨e⟩⟩ := h
    let : r.IsPrime := hr.isPrime
    exact transport_injective e.symm
      (injective_atMinimalPrimes_of_equiv (truncation_quotient_equiv N d)
        (truncation_injective hd hN) r hr)


end InitialBranches
