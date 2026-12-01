import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
import Reg.Support.SingleDependentReadout

/-! Source registrations for interval continuant recurrences and telescoping. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects

open _root_.D5.S3.Combinatorics.Hankel.ContinuousNarayana
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

open scoped BigOperators Polynomial


open _root_.Reg.Support
open Finset

private def rejectedPolynomial {P : Type} {State : P → Type} :
    Realization (SingleDependentReadout.signature P State (fun _ => ℝ[X])) :=
  realize _ (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev intervalSignature :=
  SingleDependentReadout.signature (Σ _ : ℕ → ℝ, ℕ) (fun _ => ℕ) (fun _ => ℝ[X])

private abbrev referenceSignature :=
  SingleDependentReadout.signature (ℕ → ℝ) (fun _ => ℕ) (fun _ => ℝ[X])

private theorem intervalDependence :
    ObservationalDependence intervalSignature
      (realize intervalSignature (fun _ p n => intervalContinuant p.1 p.2 n)
        (fun e => nomatch e)) := by
  intro _
  refine ⟨⟨fun _ => 0, 0⟩, 0, 1, ?_⟩
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
  simp [realize, intervalContinuant] at hc

private theorem referenceDependence :
    ObservationalDependence referenceSignature
      (realize referenceSignature (fun _ a n => leadingReference a n)
        (fun e => nomatch e)) := by
  intro _
  refine ⟨fun _ => 0, 0, 1, ?_⟩
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff 1) h
  simp [realize, leadingReference, intervalContinuant] at hc

namespace intervalContinuant_step_left

def arena : Arena where
  signature := intervalSignature
  Law V := ∀ (b : ℕ → ℝ) (s n : ℕ),
    V.readout () ⟨b, s⟩ (n + 2) = (1 + X) * intervalContinuant b (s + 1) (n + 1) -
      X * C (b (s + 1)) * intervalContinuant b (s + 2) n

private theorem rejects : ¬ arena.Law (rejectedPolynomial : Realization intervalSignature) := by
  intro h
  have hz := h (fun _ => 0) 0 0
  have hc := congrArg (fun p : ℝ[X] => p.coeff 0) hz
  norm_num [rejectedPolynomial, realize, intervalContinuant, coeff_mul, coeff_add] at hc

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_step_left) where
  actual := realize intervalSignature
    (fun _ p n => intervalContinuant p.1 p.2 n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_step_left,
    (rejectedPolynomial : Realization intervalSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := intervalDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_step_left)
    (Realization intervalSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_step_left.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.intervalContinuant_step_left.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intervalSignature
    (fun _ p n => intervalContinuant p.1 p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end intervalContinuant_step_left

namespace leadingReference_step

def arena : Arena where
  signature := referenceSignature
  Law V := ∀ (a : ℕ → ℝ) (n : ℕ),
    V.readout () a (n + 2) = (1 + X) * leadingReference a (n + 1) -
      X * C (a (n + 1)) * leadingReference a n

private theorem rejects : ¬ arena.Law (rejectedPolynomial : Realization referenceSignature) := by
  intro h
  have hz := h (fun _ => 0) 0
  have hc := congrArg (fun p : ℝ[X] => p.coeff 0) hz
  norm_num [rejectedPolynomial, realize, leadingReference, intervalContinuant, coeff_mul, coeff_add] at hc

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.leadingReference_step) where
  actual := realize referenceSignature (fun _ a n => leadingReference a n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.leadingReference_step,
    (rejectedPolynomial : Realization referenceSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := referenceDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.leadingReference_step)
    (Realization referenceSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.leadingReference_step.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.leadingReference_step.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize referenceSignature
    (fun _ a n => leadingReference a n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end leadingReference_step

namespace intervalContinuant_telescope

def arena : Arena where
  signature := intervalSignature
  Law V := ∀ (a b : ℕ → ℝ) (s n : ℕ),
    V.readout () ⟨b, s⟩ (n + 1) = leadingReference a (n + 1) +
      ∑ i : Fin n, X * C (a (i.val + 1) - b (s + i.val + 1)) * leadingReference a i.val *
        intervalContinuant b (s + i.val + 2) (n - (i.val + 1))

private theorem rejects : ¬ arena.Law (rejectedPolynomial : Realization intervalSignature) := by
  intro h
  have hz := h (fun _ => 0) (fun _ => 0) 0 0
  have hc := congrArg (fun p : ℝ[X] => p.coeff 0) hz
  norm_num [rejectedPolynomial, realize, leadingReference, intervalContinuant, coeff_mul, coeff_add] at hc

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_telescope) where
  actual := realize intervalSignature
    (fun _ p n => intervalContinuant p.1 p.2 n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_telescope,
    (rejectedPolynomial : Realization intervalSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := intervalDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_telescope)
    (Realization intervalSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_telescope.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.intervalContinuant_telescope.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize intervalSignature
    (fun _ p n => intervalContinuant p.1 p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end intervalContinuant_telescope

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
