import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
import Reg.Support.SingleDependentReadout

/-! Source registrations for interval continuants and their reset-reference coefficients. -/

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

private def rejectedCoefficient {P : Type} {State : P → Type} :
    Realization (SingleDependentReadout.signature P State (fun _ => ℝ)) :=
  realize _ (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev intervalSignature :=
  SingleDependentReadout.signature (Σ _ : ℕ → ℝ, ℕ) (fun _ => ℕ) (fun _ => ℝ[X])

private abbrev referenceSignature :=
  SingleDependentReadout.signature (ℕ → ℝ) (fun _ => ℕ) (fun _ => ℝ[X])

-- The coefficient map varies on its polynomial input even at fixed degree zero.
private abbrev constantCoefficientSignature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ[X]) (fun _ => ℝ)

private abbrev coefficientSignature :=
  SingleDependentReadout.signature ℕ (fun _ => ℝ[X]) (fun _ => ℝ)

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

private theorem constantCoefficientDependence :
    ObservationalDependence constantCoefficientSignature
      (realize constantCoefficientSignature (fun _ _ p => p.coeff 0)
        (fun e => nomatch e)) := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  simp [realize]

private theorem coefficientDependence :
    ObservationalDependence coefficientSignature
      (realize coefficientSignature (fun _ d p => p.coeff d)
        (fun e => nomatch e)) := by
  intro _
  refine ⟨0, 0, 1, ?_⟩
  simp [realize]

private theorem successorCoefficientDependence :
    ObservationalDependence coefficientSignature
      (realize coefficientSignature (fun _ d p => p.coeff (d + 1))
        (fun e => nomatch e)) := by
  intro _
  refine ⟨0, 0, X, ?_⟩
  simp [realize]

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

namespace intervalContinuant_eq_resetReference

def arena : Arena where
  signature := intervalSignature
  Law V := ∀ (a b : ℕ → ℝ) (s n : ℕ),
    V.readout () ⟨b, s⟩ n = resetReference a b s n

private theorem rejects : ¬ arena.Law (rejectedPolynomial : Realization intervalSignature) := by
  intro h
  have hz := h (fun _ => 0) (fun _ => 0) 0 0
  norm_num [rejectedPolynomial, realize, resetReference] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_eq_resetReference) where
  actual := realize intervalSignature
    (fun _ p n => intervalContinuant p.1 p.2 n) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_eq_resetReference,
    (rejectedPolynomial : Realization intervalSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := intervalDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_eq_resetReference)
    (Realization intervalSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.intervalContinuant_eq_resetReference.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.intervalContinuant_eq_resetReference.family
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

end intervalContinuant_eq_resetReference

namespace coeff_resetReference_succ_zero

def arena : Arena where
  signature := constantCoefficientSignature
  Law V := ∀ (a b : ℕ → ℝ) (s n : ℕ),
    V.readout () () (resetReference a b s (n + 1)) = (leadingReference a (n + 1)).coeff 0

private theorem rejects : ¬ arena.Law (rejectedCoefficient : Realization constantCoefficientSignature) := by
  intro h
  have hz := h (fun _ => 0) (fun _ => 0) 0 0
  norm_num [rejectedCoefficient, realize, leadingReference, intervalContinuant, coeff_one] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_zero) where
  actual := realize constantCoefficientSignature (fun _ _ p => p.coeff 0) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_zero,
    (rejectedCoefficient : Realization constantCoefficientSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := constantCoefficientDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_zero)
    (Realization constantCoefficientSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_zero.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.coeff_resetReference_succ_zero.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize constantCoefficientSignature
    (fun _ _ p => p.coeff 0) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_resetReference_succ_zero

namespace coeff_resetReference_succ_succ

def arena : Arena where
  signature := coefficientSignature
  Law V := ∀ (a b : ℕ → ℝ) (s n d : ℕ),
    V.readout () d (resetReference a b s (n + 1)) =
      (leadingReference a (n + 1)).coeff (d + 1) +
        ∑ i : Fin n, (a (i.val + 1) - b (s + i.val + 1)) *
          ∑ pq ∈ antidiagonal d, (leadingReference a i.val).coeff pq.1 *
            (resetReference a b (s + i.val + 2) (n - (i.val + 1))).coeff pq.2

private theorem rejects : ¬ arena.Law (rejectedCoefficient : Realization coefficientSignature) := by
  intro h
  have hz := h (fun _ => 0) (fun _ => 0) 0 0 0
  norm_num [rejectedCoefficient, realize, leadingReference, intervalContinuant, coeff_one] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_succ) where
  actual := realize coefficientSignature (fun _ d p => p.coeff (d + 1)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_succ,
    (rejectedCoefficient : Realization coefficientSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := successorCoefficientDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_succ)
    (Realization coefficientSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_succ_succ.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.coeff_resetReference_succ_succ.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature
    (fun _ d p => p.coeff (d + 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_resetReference_succ_succ

namespace coeff_intervalContinuant_eq_resetReferenceCoeff

def arena : Arena where
  signature := coefficientSignature
  Law V := ∀ (e : ℕ → ℕ → ℝ) (a b : ℕ → ℝ)
    (_ : ∀ m d, (leadingReference a m).coeff d = e m d) (s n d : ℕ),
    V.readout () d (intervalContinuant b s n) = resetReferenceCoeff e a b s n d

private theorem rejects : ¬ arena.Law (rejectedCoefficient : Realization coefficientSignature) := by
  intro h
  let a : ℕ → ℝ := fun _ => 0
  have hz := h (fun m d => (leadingReference a m).coeff d) a (fun _ => 0)
    (fun _ _ => rfl) 0 0 0
  norm_num [rejectedCoefficient, realize, resetReferenceCoeff] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_eq_resetReferenceCoeff) where
  actual := realize coefficientSignature (fun _ d p => p.coeff d) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_eq_resetReferenceCoeff,
    (rejectedCoefficient : Realization coefficientSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := coefficientDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_eq_resetReferenceCoeff)
    (Realization coefficientSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_eq_resetReferenceCoeff.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.coeff_intervalContinuant_eq_resetReferenceCoeff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature
    (fun _ d p => p.coeff d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_intervalContinuant_eq_resetReferenceCoeff

namespace coeff_resetReference_nonneg

def arena : Arena where
  signature := coefficientSignature
  Law V := ∀ (a b : ℕ → ℝ) (s n : ℕ)
    (_ : ∀ m ≤ n, ∀ d, 0 ≤ (leadingReference a m).coeff d)
    (_ : ∀ u e : ℕ, s ≤ u → u < e → e < s + n → b e ≤ a (e - u)) (d : ℕ),
    0 ≤ V.readout () d (resetReference a b s n)

private theorem rejects : ¬ arena.Law (rejectedCoefficient : Realization coefficientSignature) := by
  intro h
  have href : ∀ m ≤ 0, ∀ d, 0 ≤ (leadingReference (fun _ => 0) m).coeff d := by
    intro m hm d
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    by_cases hd : d = 0 <;> simp [leadingReference, intervalContinuant, coeff_one, hd]
  have hz := h (fun _ => 0) (fun _ => 0) 0 0 href (by omega) 0
  norm_num [rejectedCoefficient, realize] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_nonneg) where
  actual := realize coefficientSignature (fun _ d p => p.coeff d) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_nonneg,
    (rejectedCoefficient : Realization coefficientSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := coefficientDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_nonneg)
    (Realization coefficientSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_resetReference_nonneg.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.coeff_resetReference_nonneg.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature
    (fun _ d p => p.coeff d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_resetReference_nonneg

namespace coeff_intervalContinuant_nonneg

def arena : Arena where
  signature := coefficientSignature
  Law V := ∀ (a b : ℕ → ℝ) (s n : ℕ)
    (_ : ∀ m ≤ n, ∀ d, 0 ≤ (leadingReference a m).coeff d)
    (_ : ∀ u e : ℕ, s ≤ u → u < e → e < s + n → b e ≤ a (e - u)) (d : ℕ),
    0 ≤ V.readout () d (intervalContinuant b s n)

private theorem rejects : ¬ arena.Law (rejectedCoefficient : Realization coefficientSignature) := by
  intro h
  have href : ∀ m ≤ 0, ∀ d, 0 ≤ (leadingReference (fun _ => 0) m).coeff d := by
    intro m hm d
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    by_cases hd : d = 0 <;> simp [leadingReference, intervalContinuant, coeff_one, hd]
  have hz := h (fun _ => 0) (fun _ => 0) 0 0 href (by omega) 0
  norm_num [rejectedCoefficient, realize] at hz

def family : Registration arena
    (type_of% @D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_nonneg) where
  actual := realize coefficientSignature (fun _ d p => p.coeff d) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_nonneg,
    (rejectedCoefficient : Realization coefficientSignature), rejects⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law _ _ rejects
  dependence := coefficientDependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_nonneg)
    (Realization coefficientSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.coeff_intervalContinuant_nonneg.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects.coeff_intervalContinuant_nonneg.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature
    (fun _ d p => p.coeff d) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      booleanPredicate := false
      stateOperand := some #["fn", "arg", "arg"]
    }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end coeff_intervalContinuant_nonneg

end Reg.D5.S3.Combinatorics.Hankel.ContinuousNarayana.IntervalDefects
