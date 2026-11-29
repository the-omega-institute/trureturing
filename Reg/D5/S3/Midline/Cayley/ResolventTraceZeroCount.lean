import D5.S3.Midline.Cayley.ResolventTraceZeroCount
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Degree and sample-count readouts for finite resolvent recovery
-/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Midline.Cayley.ResolventTraceZeroCount
open _root_.D5.S3.Midline.Cayley.ResolventTraceZeroCount
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial

namespace Stationary

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ[X]) (fun _ => ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ H => H.natDegree) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (H P : ℝ[X]) (s : Finset ℝ), H ≠ 0 →
    (∀ k ≤ H.natDegree + 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) P).eval x) →
    (∀ x ∈ s, 0 < x) →
    (∀ x ∈ s, (H.derivative * P - H * P.derivative).eval x = 0) →
    s.card ≤ R.readout () () H

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let P : ℝ[X] := (X + 1)^2
  have hp : ∀ k ≤ (X : ℝ[X]).natDegree + 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) P).eval x := by
    intro k hk x hx
    have hk' : k ≤ 2 := by simpa using hk
    interval_cases k <;>
      norm_num [P, Function.iterate_succ_apply, derivative_pow, derivative_add] <;>
      positivity
  have hz : ∀ x ∈ ({1} : Finset ℝ),
      ((X : ℝ[X]).derivative * P - X * P.derivative).eval x = 0 := by
    intro x hx
    have : x = 1 := by simpa using hx
    subst x
    norm_num [P, derivative_pow, derivative_add]
  have hb := h X P {1} (by exact X_ne_zero) hp (by simp) hz
  change ({1} : Finset ℝ).card ≤ 0 at hb
  norm_num at hb

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, X, ?_⟩
  change (0 : ℝ[X]).natDegree ≠ (X : ℝ[X]).natDegree
  norm_num

def family : Registration arena (type_of% (@stationary_card_le)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stationary_card_le, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@stationary_card_le) (Realization signature) Unit Unit := {
  unitName := `D5.S3.Midline.Cayley.ResolventTraceZeroCount.stationary_card_le.__information_unit
  realizationName := `Reg.D5.S3.Midline.Cayley.ResolventTraceZeroCount.Stationary.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ H => H.natDegree) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Midline.Cayley.ResolventTraceZeroCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Stationary

namespace Recovery

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => Finset ℝ) (fun _ => ℕ)
def actual : Realization signature :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (P Q : ℝ[X]) (n : ℕ) (s : Finset ℝ),
    2 ≤ n → P.natDegree ≤ n → Q.natDegree ≤ n →
    P.coeff n = Q.coeff n → P.coeff (n - 1) = Q.coeff (n - 1) →
    (∀ k ≤ n - 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) P).eval x) →
    (∀ x ∈ s, 0 < x) → n - 1 ≤ R.readout () () s →
    (∀ x ∈ s, P.derivative.eval x / P.eval x = Q.derivative.eval x / Q.eval x) →
    P = Q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let P : ℝ[X] := X^2 + 2*X + 1
  let Q : ℝ[X] := X^2 + 2*X + 2
  have hpdeg : P.natDegree ≤ 2 := by dsimp [P]; compute_degree
  have hqdeg : Q.natDegree ≤ 2 := by dsimp [Q]; compute_degree
  have hp : ∀ k ≤ 2 - 1, ∀ x : ℝ, 0 < x →
      0 < ((Polynomial.derivative^[k]) P).eval x := by
    intro k hk x hx
    have hk' : k ≤ 1 := by omega
    interval_cases k <;>
      norm_num [P, Function.iterate_succ_apply, derivative_pow, derivative_mul, derivative_add] <;>
      positivity
  have he := h P Q 2 ∅ (by norm_num) hpdeg hqdeg
    (by norm_num [P, Q, coeff_add, coeff_mul, coeff_one])
    (by norm_num [P, Q, coeff_add, coeff_mul, coeff_one]) hp (by simp) (by norm_num [rejected,realize]) (by simp)
  have hc := congrArg (fun R : ℝ[X] => R.coeff 0) he
  norm_num [P,Q] at hc

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ∅, {0}, ?_⟩
  change (∅ : Finset ℝ).card ≠ ({0} : Finset ℝ).card
  norm_num

def family : Registration arena
    (type_of% (@eq_of_log_derivative_samples)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eq_of_log_derivative_samples, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@eq_of_log_derivative_samples) (Realization signature) Unit Unit := {
  unitName :=
    `D5.S3.Midline.Cayley.ResolventTraceZeroCount.eq_of_log_derivative_samples.__information_unit
  realizationName := `Reg.D5.S3.Midline.Cayley.ResolventTraceZeroCount.Recovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Midline.Cayley.ResolventTraceZeroCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","body",
        "body","body","body","body","body","domain","arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Recovery
end Reg.D5.S3.Midline.Cayley.ResolventTraceZeroCount
