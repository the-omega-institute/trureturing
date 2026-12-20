import D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Ring.ULift
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.FinCases

/-! Observation of the degree-initial ideal in the generic socle theorem. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle

open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

universe u

private abbrev RingParameters := Σ A : Type u, CommRing A

private abbrev PolynomialIdeal (p : RingParameters.{u}) : Type u :=
  letI := p.2
  Ideal p.1[X]

private abbrev initialSignature :=
  signature RingParameters.{u} PolynomialIdeal PolynomialIdeal

private def observedInitial (p : RingParameters.{u}) (I : PolynomialIdeal p) :
    PolynomialIdeal p :=
  letI := p.2
  degreeInitialIdeal I

private def actual : Realization initialSignature.{u} :=
  realize initialSignature (fun _ p I => observedInitial p I) (fun e => nomatch e)

private def rejected : Realization initialSignature.{u} :=
  realize initialSignature (fun _ p _ => letI := p.2
    (Ideal.span ({2} : Set p.1)).map C ⊓ Ideal.span ({X ^ 1} : Set p.1[X]))
    (fun e => nomatch e)

private abbrev initialArena : Arena where
  signature := initialSignature.{u}
  Law R := ∀ {A : Type u} [inst : CommRing A] [IsNoetherianRing A]
    {I : Ideal A[X]} {N H : Ideal A} {d : ℕ}
    (_hd : 0 < d) (_hNH : N ≤ H) (_hHN : H ≤ N.radical)
    (_hini : R.readout () ⟨A, inst⟩ I =
      H.map C ⊓ (N.map C ⊔ Ideal.span ({X ^ d} : Set A[X])))
    (_hI : ∀ P Q : Ideal A[X], IsAssociatedPrime P (A[X] ⧸ I) →
      IsAssociatedPrime Q (A[X] ⧸ I) → P.height = Q.height)
    (_hN : ∀ P Q : Ideal A, IsAssociatedPrime P (A ⧸ N) →
      IsAssociatedPrime Q (A ⧸ N) → P.height = Q.height)
    (_hsocle : ∀ (P : Ideal (A ⧸ N)) [P.IsPrime], P ∈ minimalPrimes (A ⧸ N) →
      ∀ h : Localization.AtPrime P, h ≠ 0 →
        (∀ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P), a * h = 0) →
        ∀ z : Localization.AtPrime P,
          (∀ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P), a * z = 0) →
          ∃ b : Localization.AtPrime P, b * h = z),
    H = N

private abbrev TestRing := ULift.{u} (ZMod 4)

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private instance : IsLocalRing TestRing.{u} :=
  have : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  ULift.ringEquiv.symm.isLocalRing

private theorem uniquePrime (P Q : Ideal TestRing.{u}) [P.IsPrime] [Q.IsPrime] : P = Q := by
  let : IsArtinianRing TestRing.{u} := isArtinian_of_finite
  exact (IsLocalRing.eq_maximalIdeal (inferInstance : P.IsMaximal)).trans
    (IsLocalRing.eq_maximalIdeal (inferInstance : Q.IsMaximal)).symm

private theorem zmod_socle (h z : ZMod 4) (hne : h ≠ 0)
    (hh : 2 * h = 0) (hz : 2 * z = 0) : ∃ b : ZMod 4, b * h = z := by
  fin_cases h <;> fin_cases z <;> first | contradiction | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩

private theorem localized_socle (p : Ideal (TestRing.{u} ⧸ (⊥ : Ideal TestRing.{u})))
    [p.IsPrime] (h : Localization.AtPrime p) (hne : h ≠ 0)
    (hh : ∀ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p), a * h = 0)
    (z : Localization.AtPrime p)
    (hz : ∀ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p), a * z = 0) :
    ∃ b : Localization.AtPrime p, b * h = z := by
  let quotientEquiv := RingEquiv.quotientBot TestRing.{u}
  let : IsLocalRing (TestRing.{u} ⧸ (⊥ : Ideal TestRing.{u})) := quotientEquiv.symm.isLocalRing
  let : IsArtinianRing (TestRing.{u} ⧸ (⊥ : Ideal TestRing.{u})) := inferInstance
  have hp : p = IsLocalRing.maximalIdeal _ := IsLocalRing.eq_maximalIdeal
    (inferInstance : p.IsMaximal)
  let e := (IsLocalization.atUnits _ p.primeCompl (S := Localization.AtPrime p)
    (fun a ha => IsLocalRing.notMem_maximalIdeal.mp (hp ▸ ha))).toRingEquiv.symm.trans
    (quotientEquiv.trans ULift.ringEquiv)
  let m := IsLocalRing.maximalIdeal (Localization.AtPrime p)
  have h2 : e.symm 2 ∈ m := (inferInstance : m.IsPrime).mem_of_pow_mem 2 (by
    rw [← map_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, map_zero]
    exact m.zero_mem)
  have hann (v : Localization.AtPrime p)
      (hv : ∀ a ∈ m, a * v = 0) : 2 * e v = 0 := by
    simpa only [map_mul, RingEquiv.apply_symm_apply, map_zero] using congrArg e (hv _ h2)
  obtain ⟨b, hb⟩ := zmod_socle (e h) (e z) (fun he => hne (e.map_eq_zero_iff.mp he))
    (hann h hh) (hann z hz)
  exact ⟨e.symm b, e.injective (by simpa only [map_mul, RingEquiv.apply_symm_apply] using hb)⟩

private theorem rejected_fails : ¬ initialArena.{u}.Law rejected := by
  intro law
  let A := TestRing.{u}
  let H : Ideal A := Ideal.span ({2} : Set A)
  have hHN : H ≤ (⊥ : Ideal A).radical := by
    apply Ideal.span_le.mpr
    rintro _ rfl
    exact Ideal.mem_radical_iff.mpr ⟨2, show (2 : A) ^ 2 = 0 by decide⟩
  have heq : H = ⊥ := by
    refine law (A := A) (I := ⊤) (N := ⊥) (H := H) (d := 1)
      Nat.one_pos bot_le hHN ?_ ?_ ?_ ?_
    · change H.map C ⊓ Ideal.span ({X ^ 1} : Set A[X]) =
        H.map C ⊓ ((⊥ : Ideal A).map C ⊔ Ideal.span ({X ^ 1} : Set A[X]))
      rw [Ideal.map_bot, bot_sup_eq]
    · intro P _ hP _
      obtain ⟨hp, x, hx⟩ := isAssociatedPrime_iff.mp hP
      exfalso
      apply hp.ne_top
      rw [hx]
      ext a
      simp [Submodule.mem_colon_singleton, Subsingleton.elim (a • x) 0]
    · intro P Q hP hQ
      let : P.IsPrime := hP.isPrime
      let : Q.IsPrime := hQ.isPrime
      rw [uniquePrime P Q]
    · intro p _ _ h hne hh z hz
      exact localized_socle p h hne hh z hz
  have h2 : (2 : A) ∈ (⊥ : Ideal A) := heq ▸ Ideal.subset_span (Set.mem_singleton 2)
  exact (by decide : (2 : A) ≠ 0) h2

private theorem dependence : ObservationalDependence initialSignature.{u} actual := by
  intro _
  let A := TestRing.{u}
  refine ⟨⟨A, inferInstance⟩, ⊥, ⊤, ?_⟩
  change degreeInitialIdeal (⊥ : Ideal A[X]) ≠ degreeInitialIdeal (⊤ : Ideal A[X])
  have hbot : degreeInitialIdeal (⊥ : Ideal A[X]) = ⊥ := by
    apply le_antisymm (Ideal.span_le.mpr ?_) bot_le
    rintro _ ⟨f, hf, rfl⟩
    have hf' : f = 0 := hf
    simp [hf']
  intro heq
  have htop : (1 : A[X]) ∈ degreeInitialIdeal (⊤ : Ideal A[X]) :=
    Ideal.subset_span ⟨1, trivial, by simp⟩
  rw [← heq, hbot] at htop
  exact one_ne_zero htop

def initialSource :
    Registration initialArena.{u}
      (type_of% @coefficientIdeal_eq_of_simple_socle_at_minimalPrimes.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coefficientIdeal_eq_of_simple_socle_at_minimalPrimes, rejected, rejected_fails⟩
  sensitivity := sensitivity initialArena.Law actual rejected rejected_fails
  dependence := dependence

def coefficientEqualityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coefficientIdeal_eq_of_simple_socle_at_minimalPrimes.{u})
    (Realization initialSignature.{u}) Unit Unit where
  unitName := .str ``coefficientIdeal_eq_of_simple_socle_at_minimalPrimes "audit"
  realizationName := ``initialSource
  realizationSource := none
  generated := false
  arena := .source ⟨initialArena⟩
  objectArena := .source ⟨initialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source initialArena ⟨initialSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize initialSignature (fun _ p I => observedInitial p I) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialDegreeInitialSocle
