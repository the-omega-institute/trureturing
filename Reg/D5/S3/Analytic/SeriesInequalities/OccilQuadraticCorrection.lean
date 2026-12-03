import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection
import Reg.Support.SingleDependentReadout

/-! Observation of the midpoint sampling error at each degree. -/

open _root_.D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection
open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
  (B admissible maxError midpointError realization)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Polynomial Filter

noncomputable section

namespace Reg.D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p n => midpointError (quadratic p.1 p.2) n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law F := ∀ (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) (_hab : b + a / 4 ≤ 1),
    admissible (quadratic a b) ∧
    (∀ x : ℝ, quadratic a b (1 - x) = quadratic a b x) ∧
    (∀ n : ℕ, 0 < n →
      maxError (quadratic a b) n (a / (4 * n)) ∧
      F.readout () ⟨a, b⟩ n = a / (4 * n) ∧
      (∀ M : ℝ, maxError (quadratic a b) n M → B n (quadratic a b) - C M = corrected a b n) ∧
      (∀ x : ℝ, (corrected a b n).eval x =
        b + a * (1 - 1 / (n : ℝ)) * (x - 1/2)^2) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ quadratic a b x - (corrected a b n).eval x ∧
        quadratic a b x - (corrected a b n).eval x ≤ a / (4 * n)) ∧
      (corrected a b (2 * n) - corrected a b n =
        C (a / (2 * (n : ℝ))) * (X - C (1/2))^2) ∧
      ∀ d : ℕ, 2 ≤ d →
        (∃ coeff, corrected a b (2 * n) - corrected a b n = realization d coeff) ∧
        ∀ coeff, corrected a b (2 * n) - corrected a b n = realization d coeff →
          ∃ j, coeff j < 0) ∧
    TendstoUniformlyOn (fun n x => (corrected a b n).eval x)
      (quadratic a b) atTop (Set.Icc 0 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := ((h 1 (1/4) (by norm_num) (by norm_num) (by norm_num)).2.2.1 1
    (by norm_num)).2.1
  change (0 : ℝ) = 1 / (4 * ((1 : ℕ) : ℝ)) at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨1, 1/4⟩, 1, 2, ?_⟩
  change midpointError (quadratic 1 (1/4)) 1 ≠ midpointError (quadratic 1 (1/4)) 2
  have h := (quadratic_corrections 1 (1/4) (by norm_num) (by norm_num) (by norm_num)).2.2.1
  rw [(h 1 (by norm_num)).2.1, (h 2 (by norm_num)).2.1]
  norm_num

def family : Registration arena (type_of% (@quadratic_corrections)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_corrections, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@quadratic_corrections) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p n => midpointError (quadratic p.1 p.2) n)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "arg", "fn", "arg",
        "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms registration

end Reg.D5.S3.Analytic.SeriesInequalities.OccilQuadraticCorrection
