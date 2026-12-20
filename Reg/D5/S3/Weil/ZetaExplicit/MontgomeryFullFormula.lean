import D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula

open LeanInformationAudit MeasureTheory Set Complex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
open _root_.Zeta23 (paperFT)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℂ) (fun _ => ℂ)

private def actual : Realization signature :=
  realize signature (fun _ _ f => paperFT f (I / 2)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ f => paperFT f (I / 2) + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (x t : ℝ), 1 ≤ x →
    let L := Real.log x
    let k := montgomeryTest x t
    Summable (fun ρ => ‖fullZeroTerm L t ρ‖) ∧
    Summable (fun j => ‖positivePrimeTerm x t j‖) ∧
    Summable (fun j => ‖negativePrimeTerm x t j‖) ∧
    Integrable (fun r : ℝ => paperFT k (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)) ∧
    (∑' ρ, fullZeroTerm L t ρ) =
      R.readout () () k + paperFT k (-I / 2) -
        (∑' j, positivePrimeTerm x t j) - (∑' j, negativePrimeTerm x t j) +
        (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ)

private theorem bridge : (type_of% full_montgomery_explicit_formula) ↔ arena.Law actual := Iff.rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have good := (full_montgomery_explicit_formula 1 0 le_rfl).2.2.2.2
  have bad := (h 1 0 le_rfl).2.2.2.2
  simp only [rejected, realize] at bad
  rw [good] at bad
  have h₁ : (1 : ℂ) = 0 := by linear_combination -bad
  exact one_ne_zero h₁

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  let g : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator
    (fun u => Complex.exp (-(I * (I / 2) * (u : ℂ))))
  refine ⟨(), fun _ => 0, g, ?_⟩
  change paperFT (fun _ => 0) (I / 2) ≠ paperFT g (I / 2)
  have hg : (fun u : ℝ => g u * Complex.exp (I * (I / 2) * (u : ℂ))) =
      (Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) := by
    funext u
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · simp only [g, indicator_of_mem hu, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    · simp [g, hu]
  simp [paperFT, hg, integral_indicator, measurableSet_Ioc]

def family : Registration arena (type_of% full_montgomery_explicit_formula) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp full_montgomery_explicit_formula, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    full_montgomery_explicit_formula (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula.full_montgomery_explicit_formula.__information_unit
  realizationName := `Reg.D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => paperFT f (I / 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "arg", "arg", "arg",
        "fn", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.ZetaExplicit.MontgomeryFullFormula
