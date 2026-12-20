import D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Algebra.Field.ULift

/-! Observations of polynomial coefficients and elements sent to localizations. -/

namespace Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction

open _root_.D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Polynomial

noncomputable section

universe u

private abbrev TestField := ULift.{u} ℚ

private theorem associated_bot_quotient {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (P : Ideal R) (hp : IsAssociatedPrime P (R ⧸ (⊥ : Ideal R))) :
    P = ⊥ := by
  obtain ⟨hprime, x, hP⟩ := isAssociatedPrime_iff.mp hp
  have hx : x ≠ 0 := by
    intro hzero
    apply hprime.ne_top
    apply P.eq_top_iff_one.mpr
    simp [hP, Submodule.mem_colon_singleton, hzero]
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ≠ 0 := by
    intro hzero
    exact hx (by simp [hzero])
  refine le_antisymm (fun r hr => ?_) bot_le
  rw [hP, Submodule.mem_colon_singleton, Submodule.mem_bot] at hr
  change Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ a = 0 at hr
  rw [← map_mul] at hr
  have hmul : r * a ∈ (⊥ : Ideal R) := Ideal.Quotient.eq_zero_iff_mem.mp hr
  exact (mul_eq_zero.mp hmul).resolve_right ha

private theorem radical_bot_polynomial :
    (⊥ : Ideal TestField.{u}[X]).radical = (IsLocalRing.maximalIdeal TestField.{u}).map C := by
  rw [Ideal.radical_bot_of_isReduced, IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot]

private theorem no_low_degree_bot (d : ℕ) :
    ∀ g ∈ (⊥ : Ideal TestField.{u}[X]), g.natDegree < d → g = 0 := by
  intro g hg _
  exact hg

private abbrev CoeffParameters := Σ B : Type u, Σ _ : CommRing B, ℕ

private abbrev CoeffState (p : CoeffParameters.{u}) : Type u :=
  letI := p.2.1
  p.1[X]

private abbrev coeffSignature :=
  signature CoeffParameters.{u} CoeffState (fun p => p.1)

private abbrev observedCoeff (p : CoeffParameters.{u}) (f : CoeffState p) : p.1 :=
  letI := p.2.1
  f.coeff p.2.2

private def coeffActual : Realization coeffSignature.{u} :=
  realize coeffSignature (fun _ p f => observedCoeff p f) (fun e => nomatch e)

private def coeffRejected : Realization coeffSignature.{u} :=
  realize coeffSignature (fun _ p _ => letI := p.2.1; (1 : p.1)) (fun e => nomatch e)

private abbrev coeffArena : Arena where
  signature := coeffSignature.{u}
  Law R := ∀ {B : Type u} [inst : CommRing B] [IsNoetherianRing B]
    {J : Ideal B[X]} {m : Ideal B} [m.IsMaximal] (_hrad : J.radical = m.map C)
    {d : ℕ} (_hd : 0 < d) (_hmin : ∀ g ∈ J, g.natDegree < d → g = 0)
    {f : B[X]} (_hf : f ∈ J) (_hdeg : f.natDegree ≤ d)
    {h : B} (_hne : h ≠ 0) (_hcoeff : R.readout () ⟨B, inst, d⟩ f = h)
    (_hann : ∀ a ∈ m, a * h = 0)
    (_hspan : ∀ z : B, (∀ a ∈ m, a * z = 0) → ∃ b : B, b * h = z),
    ∃ P : Ideal B[X], IsAssociatedPrime P (B[X] ⧸ J) ∧ J.radical < P

private theorem coeff_rejected : ¬ coeffArena.{u}.Law coeffRejected := by
  intro law
  obtain ⟨P, hP, hlt⟩ := law (B := TestField.{u}) (J := ⊥)
    (m := IsLocalRing.maximalIdeal TestField.{u}) radical_bot_polynomial
    (d := 1) Nat.one_pos (no_low_degree_bot 1)
    (f := 0) (by simp) (by simp) (h := 1) one_ne_zero rfl
    (by simp [IsLocalRing.maximalIdeal_eq_bot])
    (fun z _ => ⟨z, mul_one z⟩)
  rw [associated_bot_quotient P hP] at hlt
  exact hlt.not_ge bot_le

private theorem coeff_dependence : ObservationalDependence coeffSignature.{u} coeffActual := by
  intro _
  refine ⟨⟨TestField.{u}, inferInstance, 1⟩, 0, X, ?_⟩
  change (0 : TestField.{u}[X]).coeff 1 ≠ (X : TestField.{u}[X]).coeff 1
  simp

def coeffSource : Registration coeffArena.{u} (type_of% @exists_embedded_associatedPrime.{u}) where
  actual := coeffActual
  bridge := Iff.rfl
  variation := ⟨exists_embedded_associatedPrime, coeffRejected, coeff_rejected⟩
  sensitivity := sensitivity coeffArena.Law coeffActual coeffRejected coeff_rejected
  dependence := coeff_dependence

def embeddedAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_embedded_associatedPrime.{u}) (Realization coeffSignature.{u}) Unit Unit where
  unitName := `D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction.exists_embedded_associatedPrime.audit
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction.coeffSource
  realizationSource := none
  generated := false
  arena := .source ⟨coeffArena⟩
  objectArena := .source ⟨coeffArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coeffArena ⟨coeffSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize coeffSignature (fun _ p f => observedCoeff p f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction
    definition := none
    coordinates := #[0, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev LiftParameters := Σ B : Type u, Σ _ : CommRing B, Σ _ : ℕ, B

private abbrev LiftState (p : LiftParameters.{u}) : Type u :=
  letI := p.2.1
  p.1[X]

private abbrev liftSignature :=
  signature LiftParameters.{u} LiftState (fun p => p.1)

private abbrev liftCoeff (p : LiftParameters.{u}) (f : LiftState p) : p.1 :=
  letI := p.2.1
  f.coeff p.2.2.1

private def liftActual : Realization liftSignature.{u} :=
  realize liftSignature (fun _ p f => liftCoeff p f) (fun e => nomatch e)

private def liftRejected : Realization liftSignature.{u} :=
  realize liftSignature (fun _ p _ => p.2.2.2) (fun e => nomatch e)

private abbrev liftArena : Arena where
  signature := liftSignature.{u}
  Law R := ∀ {B : Type u} [inst : CommRing B] [IsArtinianRing B] [IsLocalRing B]
    {J : Ideal B[X]} {H : Ideal B}
    (_hrad : J.radical = (IsLocalRing.maximalIdeal B).map C)
    (_hunmixed : ∀ P : Ideal B[X], IsAssociatedPrime P (B[X] ⧸ J) → J.IsMinimalPrime P)
    {d : ℕ} (_hd : 0 < d) (_hmin : ∀ g ∈ J, g.natDegree < d → g = 0)
    (_hlift : ∀ h ∈ H, ∃ f ∈ J, f.natDegree ≤ d ∧ R.readout () ⟨B, inst, d, h⟩ f = h)
    (_hsimple : ∀ h : B, h ≠ 0 → (∀ a ∈ IsLocalRing.maximalIdeal B, a * h = 0) →
      ∀ z : B, (∀ a ∈ IsLocalRing.maximalIdeal B, a * z = 0) → ∃ b : B, b * h = z),
    H = ⊥

private theorem lift_rejected : ¬ liftArena.{u}.Law liftRejected := by
  intro law
  apply (top_ne_bot : (⊤ : Ideal TestField.{u}) ≠ ⊥)
  refine law (B := TestField.{u}) (J := ⊥) (H := ⊤) radical_bot_polynomial ?_
    (d := 1) Nat.one_pos (no_low_degree_bot 1) ?_ ?_
  · intro P hP
    rw [associated_bot_quotient P hP]
    exact ⟨⟨inferInstance, le_rfl⟩, fun _ _ _ => bot_le⟩
  · intro h _
    exact ⟨0, by simp, by simp, rfl⟩
  · intro h hne _ z _
    exact ⟨z / h, div_mul_cancel₀ _ hne⟩

private theorem lift_dependence : ObservationalDependence liftSignature.{u} liftActual := by
  intro _
  refine ⟨⟨TestField.{u}, inferInstance, 1, 0⟩, 0, X, ?_⟩
  change (0 : TestField.{u}[X]).coeff 1 ≠ (X : TestField.{u}[X]).coeff 1
  simp

def liftSource : Registration liftArena.{u} (type_of% @coefficientIdeal_eq_bot_of_unmixed.{u}) where
  actual := liftActual
  bridge := Iff.rfl
  variation := ⟨coefficientIdeal_eq_bot_of_unmixed, liftRejected, lift_rejected⟩
  sensitivity := sensitivity liftArena.Law liftActual liftRejected lift_rejected
  dependence := lift_dependence

def localVanishingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coefficientIdeal_eq_bot_of_unmixed.{u}) (Realization liftSignature.{u}) Unit Unit where
  unitName := `D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction.coefficientIdeal_eq_bot_of_unmixed.audit
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction.liftSource
  realizationSource := none
  generated := false
  arena := .source ⟨liftArena⟩
  objectArena := .source ⟨liftArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source liftArena ⟨liftSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize liftSignature (fun _ p f => liftCoeff p f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction
    definition := none
    coordinates := #[0, 8, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "domain", "body", "body", "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev localizationSignature := signature (Type u) id id

private def localizationActual : Realization localizationSignature.{u} :=
  realize localizationSignature (fun _ _ z => z) (fun e => nomatch e)

private def localizationRejected : Realization localizationSignature.{u} := by
  classical
  exact realize localizationSignature (fun _ B z =>
    if h : B = TestField.{u} then h.symm ▸ (0 : TestField.{u}) else z) (fun e => nomatch e)

private abbrev localizationArena : Arena where
  signature := localizationSignature.{u}
  Law R := ∀ {B : Type u} [CommRing B] [IsNoetherianRing B] {H : Ideal B}
    (_hunmixed : ∀ P : Ideal B, IsAssociatedPrime P B → IsMinimalPrime P)
    (_hlocal : ∀ (P : Ideal B) [P.IsPrime], IsMinimalPrime P →
      ∀ z ∈ H, algebraMap B (Localization.AtPrime P) (R.readout () B z) = 0),
    H = ⊥

private theorem localization_rejected : ¬ localizationArena.{u}.Law localizationRejected := by
  intro law
  apply (top_ne_bot : (⊤ : Ideal TestField.{u}) ≠ ⊥)
  refine law (B := TestField.{u}) (H := ⊤) ?_ ?_
  · intro P hP
    have hbot := (IsLocalRing.le_maximalIdeal hP.isPrime.ne_top).trans
      (IsLocalRing.maximalIdeal_eq_bot (R := TestField.{u})).le
    have heq := le_antisymm hbot bot_le
    subst P
    exact ⟨⟨hP.isPrime, le_rfl⟩, fun _ _ _ => bot_le⟩
  · intro P _ _ z _
    simp [localizationRejected, realize]

private theorem localization_dependence :
    ObservationalDependence localizationSignature.{u} localizationActual := by
  intro _
  refine ⟨TestField.{u}, (0 : TestField.{u}), (1 : TestField.{u}), ?_⟩
  change (0 : TestField.{u}) ≠ 1
  exact zero_ne_one

def localizationSource :
    Registration localizationArena.{u} (type_of% @ideal_eq_bot_of_vanishes_at_minimalPrimes.{u}) where
  actual := localizationActual
  bridge := Iff.rfl
  variation := ⟨ideal_eq_bot_of_vanishes_at_minimalPrimes, localizationRejected,
    localization_rejected⟩
  sensitivity := sensitivity localizationArena.Law localizationActual localizationRejected
    localization_rejected
  dependence := localization_dependence

def globalVanishingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ideal_eq_bot_of_vanishes_at_minimalPrimes.{u})
    (Realization localizationSignature.{u}) Unit Unit where
  unitName := `D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction.ideal_eq_bot_of_vanishes_at_minimalPrimes.audit
  realizationName := `Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction.localizationSource
  realizationSource := none
  generated := false
  arena := .source ⟨localizationArena⟩
  objectArena := .source ⟨localizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source localizationArena ⟨localizationSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize localizationSignature (fun _ _ z => z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body", "body",
        "body", "body", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.CommutativeAlgebra.PolynomialSocleObstruction
