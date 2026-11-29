import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements
import Mathlib.Tactic.NormNum

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements

open _root_.D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev Params := ℝ × ℝ × ℝ

private abbrev signature := Reg.Support.UniverseSingleReadout.signature
  Params (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ ⟨a, p, r⟩ x => a + r / (x - p)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ {clocks goodLeft goodRight : Finset ℝ} {reading : ℝ → ℝ} {errors : ℕ}
    {a b p q r s : ℝ}, goodLeft ⊆ clocks → goodRight ⊆ clocks →
    2 + 2 * errors < clocks.card →
    clocks.card ≤ goodLeft.card + errors → clocks.card ≤ goodRight.card + errors →
    (∀ x ∈ clocks, x ≠ p ∧ x ≠ q) →
    (∀ x ∈ goodLeft, a + r / (x - p) = reading x) →
    (∀ x ∈ goodRight, b + s / (x - q) = reading x) →
    ∀ x : ℝ, x ≠ p → x ≠ q → R.readout () (a, p, r) x = b + s / (x - q)

private abbrev arena : Arena := ⟨signature, law⟩

private theorem rejected_law : ¬ law rejected := by
  classical
  intro h
  let clocks : Finset ℝ := {1, 2, 3}
  have hcard : clocks.card = 3 := by
    have h13 : (1 : ℝ) ≠ 3 := by norm_num
    have h12 : (1 : ℝ) ≠ 2 := by norm_num
    have h23 : (2 : ℝ) ≠ 3 := by norm_num
    simp [clocks, h12, h13, h23]
  have hpoles : ∀ x ∈ clocks, x ≠ 0 ∧ x ≠ 0 := by
    intro x hx
    simp only [clocks, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  have hbad := h (clocks := clocks) (goodLeft := clocks) (goodRight := clocks)
    (reading := fun x => 1 + 1 / (x - 0)) (errors := 0) (a := 1) (b := 1)
    (p := 0) (q := 0) (r := 1) (s := 1)
    (by intro x hx; exact hx) (by intro x hx; exact hx) (by norm_num [hcard])
    (by simp) (by simp) hpoles (fun _ _ => rfl) (fun _ _ => rfl)
    1 (by norm_num) (by norm_num)
  norm_num [rejected, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(0, 0, 1), 1, 2, ?_⟩
  norm_num [actual, realize]

def family : Registration arena (type_of% @response_eq_of_few_replaced_clocks) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@response_eq_of_few_replaced_clocks, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@response_eq_of_few_replaced_clocks) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements.response_eq_of_few_replaced_clocks.__information_unit
  realizationName := `Reg.D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some actual
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements
    definition := none
    coordinates := #[5, 7, 9]
    readouts := #[{
      path := #[ "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
                 "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
                 "body", "body", "fn", "arg" ]
      stateBinder := 19
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.GoldenTomography.OnePoleClockReplacements
