import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation (B)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial Set
open scoped NNReal

noncomputable section

namespace Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ (_ : ℕ) (_ : ℝ≥0) (_ : ℝ), ℝ)
    (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p x =>
    (B p.1 (fun t => (p.2.1 : ℝ) / 2 * t ^ 2 + p.2.2.1 * t + p.2.2.2)).eval x)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law F := ∀ (n : ℕ) (_hn : 0 < n) (M : ℝ≥0),
    (∀ (f f' : ℝ → ℝ), ConvexOn ℝ (Icc 0 1) f →
      (∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
      LipschitzOnWith M f' (Icc 0 1) →
      ∀ x ∈ Icc (0 : ℝ) 1,
        0 ≤ (B n f).eval x - f x ∧
        (B n f).eval x - f x ≤ (M : ℝ) / 2 * (x * (1 - x) / n) ∧
        ∀ c : ℝ, (M : ℝ) / 8 ≤ c →
          0 ≤ f x - ((B n f - C (c / n)).eval x) ∧
          f x - ((B n f - C (c / n)).eval x) ≤ c / n) ∧
    (∀ a b : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      let q := fun t : ℝ => (M : ℝ) / 2 * t ^ 2 + a * t + b
      F.readout () ⟨n, M, a, b⟩ x - q x = (M : ℝ) / 2 * (x * (1 - x) / n))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 1 (by norm_num) 0).2 1 0 1 (by norm_num)
  norm_num [rejected, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 0, 1, 0⟩, 0, 1, ?_⟩
  have h := (uniform_bounds 1 (by norm_num) 0).2 1 0
  have hzero := h 0 (by norm_num)
  have hone := h 1 (by norm_num)
  change (B 1 (fun t : ℝ => (↑(0 : ℝ≥0) : ℝ) / 2 * t ^ 2 + 1 * t + 0)).eval 0 ≠
    (B 1 (fun t : ℝ => (↑(0 : ℝ≥0) : ℝ) / 2 * t ^ 2 + 1 * t + 0)).eval 1
  intro he
  norm_num at he hzero hone
  linarith

def family : Registration arena (type_of% (@uniform_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@uniform_bounds, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@uniform_bounds) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x =>
    (B p.1 (fun t => (p.2.1 : ℝ) / 2 * t ^ 2 + p.2.2.1 * t + p.2.2.2)).eval x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
