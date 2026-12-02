import D5.S3.Zeros.Repulsion.SeparatedCauchyGram
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.FinCases

/-! Scalar readout for the separated-frequency Gram bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Zeros.Repulsion.SeparatedCauchyGram

open _root_.D5.S3.Zeros.Repulsion.SeparatedCauchyGram
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

private abbrev Inputs := (Σ _ : ℕ, ℝ)

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Inputs
    (fun p => Fin p.1 → ℂ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ p c => (2 * Real.pi / p.2) * ∑ j, ‖c j‖ ^ 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (x : Fin n → ℝ) (δ : ℝ) (_hδ : 0 < δ)
    (_hsep : ∀ i j, i ≠ j → δ ≤ |x i - x j|)
    (c : Fin n → ℂ) (a b : ℝ),
    |(∫ t in a..b, ‖∑ j, c j * Complex.exp ((x j : ℂ) * t * Complex.I)‖ ^ 2) -
      (b - a) * ∑ j, ‖c j‖ ^ 2| ≤ R.readout () ⟨n, δ⟩ c

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hz := h 2 (fun i => ((i : ℕ) : ℝ)) 1 zero_lt_one
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (fun _ => 1) 1 0
  have hz' : (0 : ℝ) ≤ -1 := (abs_nonneg _).trans hz
  norm_num at hz'

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 1⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  norm_num [actual, realize]
  exact Real.pi_ne_zero

def family : Registration arena (type_of% @exponential_gram_distortion_of_separated) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exponential_gram_distortion_of_separated, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exponential_gram_distortion_of_separated) (Realization signature) Unit Unit where
  unitName := `D5.S3.Zeros.Repulsion.SeparatedCauchyGram.exponential_gram_distortion_of_separated.__information_unit
  realizationName := `Reg.D5.S3.Zeros.Repulsion.SeparatedCauchyGram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p c => (2 * Real.pi / p.2) * ∑ j, ‖c j‖ ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.Repulsion.SeparatedCauchyGram
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Zeros.Repulsion.SeparatedCauchyGram
