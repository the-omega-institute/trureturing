import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Factorization.RomanivClear.Extensions
import Reg.Support.DependentFamily
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Rat.Defs

/-! Observe the polynomial expression and the scalar images used in the obstruction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Factorization.RomanivClear.Extensions

open _root_.D5.S3.Factorization.RomanivClear
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Polynomial

universe u

noncomputable section

abbrev polynomialSignature : Signature where
  Params := Σ A : Type u, CommRing A
  State p := let _ := p.2; p.1[X]
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := let _ := p.2; p.1[X]
  Anchor := Empty
  finiteAnchor := inferInstance

abbrev polynomialArena : Arena where
  signature := polynomialSignature.{u}
  Law r := ∀ (A : Type u) [ring : CommRing A] [IsDomain A],
    Obstruction (X : A[X]) (r.readout () ⟨A, ring⟩ X)

def polynomialActual : Realization polynomialSignature.{u} :=
  realize polynomialSignature (fun _ p x => let _ := p.2; x ^ 2 + 1) (fun e => nomatch e)

def polynomialConstant : Realization polynomialSignature.{u} :=
  realize polynomialSignature (fun _ p _ => let _ := p.2; 1) (fun e => nomatch e)

private theorem polynomialConstant_rejected : ¬ polynomialArena.{u}.Law polynomialConstant := by
  intro h
  exact (h (ULift.{u} ℚ)).right_nonunit isUnit_one

def polynomialSource :
    Registration polynomialArena.{u} (type_of% @polynomial_obstruction.{u}) where
  actual := polynomialActual
  bridge := Iff.rfl
  variation := ⟨polynomial_obstruction, polynomialConstant, polynomialConstant_rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨polynomialConstant, fun j h => (h (Subsingleton.elim j i)).elim,
        rfl, polynomialConstant_rejected⟩
    · intro e
      exact nomatch e
  dependence := by
    intro i
    let A := ULift.{u} ℚ
    refine ⟨⟨A, inferInstance⟩, 0, X, ?_⟩
    change (0 : A[X]) ^ 2 + 1 ≠ X ^ 2 + 1
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, ← C_1]
    exact (X_pow_add_C_ne_one (by decide) (1 : A)).symm

abbrev awaySignature : Signature where
  Params := Σ (R : Type u), Σ ring : CommRing R, let _ := ring; R[X]
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := let _ := p.2.1; Localization.Away p.2.2
  Anchor := Empty
  finiteAnchor := inferInstance

def awayActual : Realization awaySignature.{u} :=
  realize awaySignature (fun _ p x => let _ := p.2.1; intoAway p.2.2 x) (fun e => nomatch e)

def awayConstant : Realization awaySignature.{u} :=
  realize awaySignature (fun _ p _ => let _ := p.2.1; 1) (fun e => nomatch e)

abbrev injectiveArena : Arena where
  signature := awaySignature.{u}
  Law r := ∀ {R : Type u} [ring : CommRing R] [IsDomain R] {P : R[X]}, P ≠ 0 →
    ∀ ⦃x y : R⦄, r.readout () ⟨R, ring, P⟩ x = intoAway P y → x = y

abbrev primeArena : Arena where
  signature := awaySignature.{u}
  Law r := ∀ {R : Type u} [ring : CommRing R] [IsDomain R] {a b : R},
    Obstruction a b → ∀ {P : R[X]}, Prime P → 0 < P.natDegree →
      Obstruction (r.readout () ⟨R, ring, P⟩ a) (intoAway P b)

abbrev monicArena : Arena where
  signature := awaySignature.{u}
  Law r := ∀ {R : Type u} [ring : CommRing R] [IsDomain R] {a b : R},
    Obstruction a b → ∀ {P : R[X]}, P.Monic →
      Obstruction (r.readout () ⟨R, ring, P⟩ a) (intoAway P b)

private theorem injectiveConstant_rejected : ¬ injectiveArena.{u}.Law awayConstant := by
  intro h
  let R := ULift.{u} ℚ
  have hinj := h (P := (X : R[X])) X_ne_zero
  exact zero_ne_one (hinj (x := 0) (y := 1) ((intoAway (X : R[X])).map_one.symm))

private theorem primeConstant_rejected : ¬ primeArena.{u}.Law awayConstant := by
  intro h
  let A := ULift.{u} ℚ
  have hbad := h (polynomial_obstruction A) (P := (X : A[X][X])) prime_X
    (by simp only [natDegree_X, Nat.zero_lt_one])
  exact hbad.left_nonunit isUnit_one

private theorem monicConstant_rejected : ¬ monicArena.{u}.Law awayConstant := by
  intro h
  let A := ULift.{u} ℚ
  have hbad := h (polynomial_obstruction A) (P := (X : A[X][X])) monic_X
  exact hbad.left_nonunit isUnit_one

private theorem away_dependence : ObservationalDependence awaySignature.{u} awayActual := by
  intro i
  let R := ULift.{u} ℚ
  refine ⟨⟨R, inferInstance, X⟩, 0, 1, ?_⟩
  exact fun h => zero_ne_one (intoAway_injective (P := (X : R[X])) X_ne_zero h)

private theorem away_sensitivity (law : Realization awaySignature.{u} → Prop)
    (hrejected : ¬ law awayConstant) :
    Sensitivity { signature := awaySignature.{u}, Law := law } awayActual := by
  constructor
  · intro i
    exact ⟨awayConstant, fun j h => (h (Subsingleton.elim j i)).elim,
      funext (fun e => nomatch e), hrejected⟩
  · intro e
    exact nomatch e

def polynomialRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@polynomial_obstruction.{u}) (Realization polynomialSignature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.polynomialUnit
  realizationName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.polynomialSource
  realizationSource := none
  generated := false
  arena := .source ⟨polynomialArena.{u}⟩
  objectArena := .source ⟨polynomialArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source polynomialArena.{u} ⟨polynomialSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize polynomialSignature.{u} polynomialActual.readout polynomialActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.RomanivClear.Extensions
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def injectiveSource : Registration injectiveArena.{u} (type_of% @intoAway_injective.{u}) where
  actual := awayActual
  bridge := Iff.rfl
  variation := ⟨by intro R ring domain P hP; exact intoAway_injective hP, awayConstant, injectiveConstant_rejected⟩
  sensitivity := away_sensitivity injectiveArena.Law injectiveConstant_rejected
  dependence := away_dependence

def injectiveRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@intoAway_injective.{u}) (Realization awaySignature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.injectiveUnit
  realizationName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.injectiveSource
  realizationSource := none
  generated := false
  arena := .source ⟨injectiveArena.{u}⟩
  objectArena := .source ⟨injectiveArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source injectiveArena.{u} ⟨injectiveSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize awaySignature.{u} awayActual.readout awayActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.RomanivClear.Extensions
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def primeSource : Registration primeArena.{u} (type_of% @Obstruction.primeAway.{u}) where
  actual := awayActual
  bridge := Iff.rfl
  variation := ⟨by intro R ring domain a b h P hp hd; exact h.primeAway hp hd, awayConstant,
    primeConstant_rejected⟩
  sensitivity := away_sensitivity primeArena.Law primeConstant_rejected
  dependence := away_dependence

def primeRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Obstruction.primeAway.{u}) (Realization awaySignature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.primeUnit
  realizationName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.primeSource
  realizationSource := none
  generated := false
  arena := .source ⟨primeArena.{u}⟩
  objectArena := .source ⟨primeArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source primeArena.{u} ⟨primeSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize awaySignature.{u} awayActual.readout awayActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.RomanivClear.Extensions
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

def monicSource : Registration monicArena.{u} (type_of% @Obstruction.monicAway.{u}) where
  actual := awayActual
  bridge := Iff.rfl
  variation := ⟨by intro R ring domain a b h P hp; exact h.monicAway hp, awayConstant, monicConstant_rejected⟩
  sensitivity := away_sensitivity monicArena.Law monicConstant_rejected
  dependence := away_dependence

def monicRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Obstruction.monicAway.{u}) (Realization awaySignature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.monicUnit
  realizationName := `Reg.D5.S3.Factorization.RomanivClear.Extensions.monicSource
  realizationSource := none
  generated := false
  arena := .source ⟨monicArena.{u}⟩
  objectArena := .source ⟨monicArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source monicArena.{u} ⟨monicSource.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize awaySignature.{u} awayActual.readout awayActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Factorization.RomanivClear.Extensions
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end
end Reg.D5.S3.Factorization.RomanivClear.Extensions
