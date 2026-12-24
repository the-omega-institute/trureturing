import D5.S3.Weil.Pick.ThreeHeightBackgroundBudget
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Tactic.NormNum

/-! Complete source-domain audit of the sharp measure-response budget. -/

set_option autoImplicit false
noncomputable section

namespace Reg.D5.S3.Weil.Pick.ThreeHeightBackgroundBudget

open _root_.D5.S3.Weil.Pick.ThreeHeightBackgroundBudget
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := Measure ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p μ => response p.1 p.2.1 p.2.2 μ) (fun e => nomatch e)

def zeroed : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hD : 0 < mirrorDenominator a b c),
    ∃ s : ℝ, 0 < s ∧
      a ^ 2 * b ^ 2 * c ^ 2 =
        s ^ 2 + mirrorDenominator a b c * (s / (s + 1)) ^ 2 ∧
      (∀ u : ℝ, 0 < u →
        a ^ 2 * b ^ 2 * c ^ 2 =
          u ^ 2 + mirrorDenominator a b c * (u / (u + 1)) ^ 2 → u = s) ∧
      0 < profile a b c s ∧
      (∀ x : ℝ, 0 ≤ x → profile a b c x ≤ profile a b c s ∧
        (profile a b c x = profile a b c s ↔ x = s)) ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        Integrable (fun t : ℝ => profile a b c (t ^ 2)) μ ∧
          R.readout () ⟨a, b, c⟩ μ ≤ μ.real univ * profile a b c s) ∧
      ∀ B : ℝ, 0 ≤ B →
        (balancedAtoms s B).real univ = B ∧
        R.readout () ⟨a, b, c⟩ (balancedAtoms s B) = B * profile a b c s ∧
        ((∀ (μ : Measure ℝ) [IsFiniteMeasure μ], μ.real univ ≤ B →
          R.readout () ⟨a, b, c⟩ μ < 2 / mirrorDenominator a b c) ↔
          B < 2 / (mirrorDenominator a b c * profile a b c s))

private theorem rejected_law : ¬ arena.Law zeroed := by
  intro h
  obtain ⟨s, _, _, _, hpositive, _, _, hat⟩ := h 2 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [mirrorDenominator])
  have he := (hat 1 (by norm_num)).2.1
  change (0 : ℝ) = 1 * profile 2 2 2 s at he
  nlinarith

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨2, 2, 2⟩, 0, Measure.dirac 1, ?_⟩
  intro h
  change response 2 2 2 0 = response 2 2 2 (Measure.dirac 1) at h
  norm_num [response, profile] at h

private theorem sensitive : Sensitivity arena actual := by
  constructor
  · intro i
    refine ⟨zeroed, ?_, ?_⟩
    · intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · constructor
      · funext e
        exact isEmptyElim e
      · exact rejected_law
  · intro e
    exact isEmptyElim e

def family : Registration arena (type_of% sharp_complete_background_budget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_complete_background_budget, zeroed, rejected_law⟩
  sensitivity := sensitive
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    sharp_complete_background_budget (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Pick.ThreeHeightBackgroundBudget.sharp_complete_background_budget.__information_unit
  realizationName := `Reg.D5.S3.Weil.Pick.ThreeHeightBackgroundBudget.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p μ => response p.1 p.2.1 p.2.2 μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Pick.ThreeHeightBackgroundBudget
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg",
        "body", "body", "arg", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Weil.Pick.ThreeHeightBackgroundBudget
