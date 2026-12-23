import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
import Reg.Support.SingleDependentReadout
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Coeff

/-! Source registrations for the oriented minor and its interval continuant. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling

open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

open scoped BigOperators Polynomial

open _root_.Reg.Support

open private suffixIndices from D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling

private def rejected {P : Type} {State : P → Type}
    : Realization (SingleDependentReadout.signature P State (fun _ => ℝ[X])) :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev continuantSignature :=
  SingleDependentReadout.signature (Σ _ : ℕ → ℝ, ℕ) (fun _ => ℕ) (fun _ => ℝ[X])

private abbrev minorSignature :=
  SingleDependentReadout.signature (Σ _ : ℕ → ℝ, Σ k : ℕ, Fin k ↪o ℕ)
    (fun p => Fin p.2.1 ↪o ℕ) (fun _ => ℝ[X])

private abbrev successorMinorSignature :=
  SingleDependentReadout.signature (Σ _ : ℕ → ℝ, Σ k : ℕ, Fin (k + 1) ↪o ℕ)
    (fun p => Fin (p.2.1 + 1) ↪o ℕ) (fun _ => ℝ[X])

private theorem continuantDependence :
    ObservationalDependence continuantSignature
      (realize continuantSignature (fun _ p n => jacobiContinuant p.1 p.2 n)
        (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨fun _ => 0, 0⟩, 0, 1, ?_⟩
  intro h
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) h
  norm_num [realize, jacobiContinuant, coeff_add, coeff_X] at hcoeff

private theorem minorDependence :
    ObservationalDependence minorSignature
      (realize minorSignature (fun _ p rows => jacobiMinor p.1 rows p.2.2)
        (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨fun _ => 0, 1, intervalIndices 0 1⟩, intervalIndices 0 1,
    intervalIndices 2 1, ?_⟩
  intro h
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by
    simpa [realize, jacobiMinor, jacobiEntry, intervalIndices, coeff_add] using
      congrArg (fun p : ℝ[X] => p.coeff 0) h)

private theorem successorMinorDependence :
    ObservationalDependence successorMinorSignature
      (realize successorMinorSignature (fun _ p rows => jacobiMinor p.1 rows p.2.2)
        (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨fun _ => 0, 0, intervalIndices 0 1⟩, intervalIndices 0 1,
    intervalIndices 2 1, ?_⟩
  change jacobiMinor (fun _ => 0) (intervalIndices 0 1) (intervalIndices 0 1) ≠
    jacobiMinor (fun _ => 0) (intervalIndices 2 1) (intervalIndices 0 1)
  intro h
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by
    simpa [jacobiMinor, jacobiEntry, intervalIndices, coeff_add] using
      congrArg (fun p : ℝ[X] => p.coeff 0) h)

namespace jacobiMinor_interval

def arena : Arena where
  signature := continuantSignature
  Law V := ∀ (b : ℕ → ℝ) (s n : ℕ),
    jacobiMinor b (intervalIndices s n) (intervalIndices s n) = V.readout () ⟨b, s⟩ n

private theorem rejects : ¬ arena.Law (rejected : Realization continuantSignature) := by
  intro h
  have hz := h (fun _ => 0) 0 0
  simp [rejected, realize, jacobiMinor] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_interval) where
  actual := realize continuantSignature
    (fun _ p n => jacobiContinuant p.1 p.2 n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_interval,
    (rejected : Realization continuantSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := continuantDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_interval)
    (Realization continuantSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_interval.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling.jacobiMinor_interval.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize continuantSignature
    (fun _ p n => jacobiContinuant p.1 p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end jacobiMinor_interval

namespace jacobiMinor_peel_upper

def arena : Arena where
  signature := successorMinorSignature
  Law V := ∀ (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin (k + 1) ↪o ℕ)
    (_ : rows 0 < cols 0),
    V.readout () ⟨b, k, cols⟩ rows =
      if cols 0 = rows 0 + 1 then
        jacobiMinor b ((Fin.succOrderEmb k).trans rows) ((Fin.succOrderEmb k).trans cols)
      else 0

private theorem rejects : ¬ arena.Law (rejected : Realization successorMinorSignature) := by
  intro h
  have hz := h (fun _ => 1) (k := 0) (intervalIndices 0 1) (intervalIndices 1 1)
    (by decide)
  norm_num [rejected, realize, jacobiMinor, intervalIndices] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_upper) where
  actual := realize successorMinorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_upper,
    (rejected : Realization successorMinorSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := successorMinorDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_upper)
    (Realization successorMinorSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_upper.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling.jacobiMinor_peel_upper.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize successorMinorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end jacobiMinor_peel_upper

namespace jacobiMinor_peel_lower

def arena : Arena where
  signature := successorMinorSignature
  Law V := ∀ (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin (k + 1) ↪o ℕ)
    (_ : cols 0 < rows 0),
    V.readout () ⟨b, k, cols⟩ rows =
      if rows 0 = cols 0 + 1 then
        X * C (b (rows 0)) *
          jacobiMinor b ((Fin.succOrderEmb k).trans rows) ((Fin.succOrderEmb k).trans cols)
      else 0

private theorem rejects : ¬ arena.Law (rejected : Realization successorMinorSignature) := by
  intro h
  have hz := h (fun _ => 1) (k := 0) (intervalIndices 1 1) (intervalIndices 0 1)
    (by decide)
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff 1) hz
  norm_num [rejected, realize, jacobiMinor, intervalIndices] at hcoeff

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_lower) where
  actual := realize successorMinorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_lower,
    (rejected : Realization successorMinorSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := successorMinorDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_lower)
    (Realization successorMinorSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_lower.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling.jacobiMinor_peel_lower.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize successorMinorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end jacobiMinor_peel_lower

namespace jacobiMinor_peel_interval

def arena : Arena where
  signature := minorSignature
  Law V := ∀ (b : ℕ → ℝ) {k q m : ℕ} (h : q + m = k)
    (rows cols : Fin k ↪o ℕ) (s : ℕ)
    (_ : ∀ i : Fin q,
      rows ⟨i.val, by omega⟩ = s + i.val ∧ cols ⟨i.val, by omega⟩ = s + i.val)
    (_ : (∀ j : Fin m, s + q < rows ⟨q + j.val, by omega⟩) ∨
      (∀ j : Fin m, s + q < cols ⟨q + j.val, by omega⟩)),
    V.readout () ⟨b, k, cols⟩ rows = jacobiContinuant b s q *
      jacobiMinor b (suffixIndices h.le rows) (suffixIndices h.le cols)

private theorem rejects : ¬ arena.Law (rejected : Realization minorSignature) := by
  intro h
  have hz := h (fun _ => 0) (k := 0) (q := 0) (m := 0) rfl
    (intervalIndices 0 0) (intervalIndices 0 0) 0 (fun i => i.elim0)
    (.inl fun j => j.elim0)
  norm_num [rejected, realize, jacobiContinuant, jacobiMinor] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_interval) where
  actual := realize minorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_interval,
    (rejected : Realization minorSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := minorDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_interval)
    (Realization minorSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_peel_interval.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling.jacobiMinor_peel_interval.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
    definition := none
    coordinates := #[0, 1, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end jacobiMinor_peel_interval

namespace jacobiMinor_eq_peel

def arena : Arena where
  signature := minorSignature
  Law V := ∀ (b : ℕ → ℝ) {k : ℕ} (rows cols : Fin k ↪o ℕ),
    V.readout () ⟨b, k, cols⟩ rows = jacobiPeel b rows cols

private theorem rejects : ¬ arena.Law (rejected : Realization minorSignature) := by
  intro h
  have hz := h (fun _ => 0) (k := 0) (intervalIndices 0 0) (intervalIndices 0 0)
  norm_num [rejected, realize, jacobiPeel] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_eq_peel) where
  actual := realize minorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_eq_peel,
    (rejected : Realization minorSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := minorDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_eq_peel)
    (Realization minorSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.jacobiMinor_eq_peel.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling.jacobiMinor_eq_peel.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize minorSignature
    (fun _ p rows => jacobiMinor p.1 rows p.2.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
    definition := none
    coordinates := #[0, 1, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end jacobiMinor_eq_peel

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.MinorPeeling
