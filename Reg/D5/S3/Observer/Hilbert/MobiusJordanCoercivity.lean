import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.MobiusJordanCoercivity

/-! A dependent-readout realization of the Jordan-weighted multiples estimate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.MobiusMultiplesCoercivity
open _root_.D5.S3.Observer.Hilbert.MobiusJordanCoercivity
open _root_.D5.S3.Factorization.JordanCototientRecordLimitInfinity
open LeanInformationAudit Finset
open scoped BigOperators

namespace Reg.D5.S3.Observer.Hilbert.MobiusJordanCoercivity

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ → ℂ) (fun _ => ℝ)

def energy (N : ℕ) (b : ℕ → ℂ) : ℝ :=
  ∑ d ∈ Ioc 0 N, J 2 d * ‖multipleTransform N b d‖ ^ 2

def actual : Realization signature :=
  realize signature (fun _ N b => energy N b) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (b : ℕ → ℂ),
    (∑ n ∈ Ioc 0 N, (n : ℝ) ^ 3 * ‖b n‖ ^ 2) ≤ (5 / 2 : ℝ) * N * R.readout () N b

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 1 (fun _ => 1)
  have hwindow : (Ioc 0 1 : Finset ℕ) = {1} := by decide
  norm_num [rejected, realize, hwindow] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, (fun _ => 0), (fun _ => 1), ?_⟩
  change energy 1 (fun _ => 0) ≠ energy 1 (fun _ => 1)
  have hwindow : (Ioc 0 1 : Finset ℕ) = {1} := by decide
  norm_num [energy, J, multipleTransform, hwindow]

def family : Registration arena (type_of% @weighted_jordan_coercivity) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨weighted_jordan_coercivity, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_jordan_coercivity) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.MobiusJordanCoercivity.weighted_jordan_coercivity.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.MobiusJordanCoercivity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N b => energy N b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.MobiusJordanCoercivity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

end Reg.D5.S3.Observer.Hilbert.MobiusJordanCoercivity
