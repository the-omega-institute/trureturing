import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.BalazardFiniteGram

/-! Dependent-readout registration for the finite Balazard quadratic form. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.BalazardFiniteGram
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.Observer.Hilbert.BalazardFiniteGram

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ → ℂ) (fun _ => ℝ)

def quadratic (M : ℕ) (z : ℕ → ℂ) : ℝ :=
  (∑ j ∈ Finset.range (M + 1), ‖z (j + 1) - z j‖ ^ 2) +
    ‖∑ j ∈ Finset.range M, (eta ((j : ℝ) + 1) : ℂ) * z (j + 1)‖ ^ 2

def actual : Realization signature :=
  realize signature (fun _ M z => quadratic M z) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (M : ℕ) (z : ℕ → ℂ), z 0 = 0 → z (M + 1) = 0 →
    R.readout () M z ≤ 5 * ∑ j ∈ Finset.range M, ‖z (j + 1)‖ ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := h 0 (fun _ => 0) rfl rfl
  norm_num [rejected, realize] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let peak : ℕ → ℂ := fun j => if j = 1 then 1 else 0
  refine ⟨1, (fun _ => 0), peak, ?_⟩
  change quadratic 1 (fun _ => 0) ≠ quadratic 1 peak
  have hzero : quadratic 1 (fun _ => 0) = 0 := by simp [quadratic]
  have hpeak : quadratic 1 peak = 2 + ‖(eta 1 : ℂ)‖ ^ 2 := by
    norm_num [quadratic, peak, Finset.sum_range_succ]
  rw [hzero, hpeak]
  exact ne_of_lt (by positivity)

def family : Registration arena (type_of% @balazard_gram_le_five) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨balazard_gram_le_five, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balazard_gram_le_five) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.BalazardFiniteGram.balazard_gram_le_five.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.BalazardFiniteGram.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ M z => quadratic M z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.BalazardFiniteGram
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

namespace FourMoments

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ) (fun _ => ℝ)
def actual : Realization signature :=
  realize signature (fun _ _ n => eta n) (fun e => nomatch e)
def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1000) (fun e => nomatch e)
def arena : Arena where
  signature := signature
  Law R := ∀ n : ℝ, 2 ≤ n →
    lowerFour n ≤ R.readout () () n ∧ R.readout () () n ≤ upperFour n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hh := (h 2 (by norm_num)).2
  norm_num [rejected, realize, lowerFour, upperFour] at hh

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 2, 3, ?_⟩
  change eta 2 ≠ eta 3
  intro he
  have hl := (eta_four_term_bounds 2 (by norm_num)).1
  have hu := (eta_four_term_bounds 3 (by norm_num)).2
  rw [he] at hl
  norm_num [upperFour, lowerFour] at hl hu
  linarith

def family : Registration arena (type_of% @eta_four_term_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨eta_four_term_bounds, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eta_four_term_bounds) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.BalazardFiniteGram.eta_four_term_bounds.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.BalazardFiniteGram.FourMoments.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => eta n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.BalazardFiniteGram
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family

end FourMoments

end Reg.D5.S3.Observer.Hilbert.BalazardFiniteGram
