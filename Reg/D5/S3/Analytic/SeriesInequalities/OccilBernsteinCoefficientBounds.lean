import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
import Reg.Support.SingleDependentReadout

open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
  (B realization nonnegativeCoefficients)
open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinDegreeElevation
  (elevate factorial_moments)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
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

namespace AuditRealization

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun _ => ℝ → ℝ) (fun _ => ℝ[X])

def actual : Realization signature :=
  realize signature (fun _ p f => realization (p.1 + p.2) (fun k =>
    elevate p.1 p.2 (fun i => f ((i : ℝ) / p.1)) k -
      f ((k.val : ℝ) / ((p.1 : ℝ) + p.2)))) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n d : ℕ) (f : ℝ → ℝ), B n f - B (n + d) f = R.readout () ⟨n, d⟩ f

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 0 0 (fun _ => 0)
  norm_num [rejected, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1⟩, fun _ => 0, fun t => t ^ 2, ?_⟩
  dsimp only [actual, realize]
  rw [← coefficient_defect_realization 1 1 (fun _ => 0),
    ← coefficient_defect_realization 1 1 (fun t => t ^ 2)]
  intro he
  have h := congrArg (Polynomial.eval (1 / 2 : ℝ)) he
  simp only [B, Finset.sum_range_succ, Finset.sum_range_zero, eval_sub, eval_add,
    eval_zero, eval_mul, eval_C] at h
  norm_num [bernsteinPolynomial] at h

def family : Registration arena (type_of% (@coefficient_defect_realization)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coefficient_defect_realization, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coefficient_defect_realization) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditRealization.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditRealization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p f => realization (p.1 + p.2) (fun k =>
    elevate p.1 p.2 (fun i => f ((i : ℝ) / p.1)) k -
      f ((k.val : ℝ) / ((p.1 : ℝ) + p.2)))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end AuditRealization

namespace AuditBounds

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ (_ : ℕ) (_ : ℕ), ℝ → ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p k => elevate p.1 p.2.1 (fun i => p.2.2 ((i : ℝ) / p.1)) k)
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n d k : ℕ) (_hn : 0 < n) (_hk : k ≤ n + d) (_hm : 2 ≤ n + d)
      {M : ℝ≥0} {f f' : ℝ → ℝ},
    ConvexOn ℝ (Icc 0 1) f →
    (∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
    LipschitzOnWith M f' (Icc 0 1) →
    let m := (n : ℝ) + d
    let A := R.readout () ⟨n, d, f⟩ k - f ((k : ℝ) / m)
    0 ≤ A ∧ A ≤ (M : ℝ) / 2 *
      ((1 / (n : ℝ) - 1 / m) * ((k : ℝ) * (m - k) / (m * (m - 1))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := (h 1 1 0 (by omega) (by omega) (by omega)
    (M := 0) (f := fun _ => 0) (f' := fun _ => 0)
    (convexOn_const 0 (convex_Icc 0 1))
    (fun x _ => hasDerivWithinAt_const x _ 0)
    (by simp)).1
  norm_num [rejected, realize] at hbad

theorem linear_samples_vary :
    elevate 1 1 (fun i => (i : ℝ)) 0 ≠ elevate 1 1 (fun i => (i : ℝ)) 2 := by
  rw [(factorial_moments 1 1 0 (by omega) (by omega)).2.1,
    (factorial_moments 1 1 2 (by omega) (by omega)).2.1]
  norm_num

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, fun x => x⟩, 0, 2, ?_⟩
  change elevate 1 1 (fun i => (i : ℝ) / (1 : ℕ)) 0 ≠
    elevate 1 1 (fun i => (i : ℝ) / (1 : ℕ)) 2
  simpa only [Nat.cast_one, div_one] using linear_samples_vary

def family : Registration arena (type_of% (@coefficient_defect_bounds)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@coefficient_defect_bounds, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@coefficient_defect_bounds) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditBounds.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditBounds.family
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
    (fun _ p k => elevate p.1 p.2.1 (fun i => p.2.2 ((i : ℝ) / p.1)) k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "value", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end AuditBounds

namespace AuditQuadratic

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ (_ : ℕ) (_ : ℕ) (_ : ℝ≥0) (_ : ℝ), ℝ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p k => elevate p.1 p.2.1 (fun i =>
    (p.2.2.1 : ℝ) / 2 * ((i : ℝ) / p.1) ^ 2 +
      p.2.2.2.1 * ((i : ℝ) / p.1) + p.2.2.2.2) k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n d k : ℕ) (_hn : 0 < n) (_hk : k ≤ n + d) (_hm : 2 ≤ n + d)
      (M : ℝ≥0) (a b : ℝ),
    let m := (n : ℝ) + d
    let q := fun t : ℝ => (M : ℝ) / 2 * t ^ 2 + a * t + b
    R.readout () ⟨n, d, M, a, b⟩ k - q ((k : ℝ) / m) =
      (M : ℝ) / 2 * ((1 / (n : ℝ) - 1 / m) * ((k : ℝ) * (m - k) / (m * (m - 1))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h 1 1 2 (by omega) (by omega) (by omega) 0 1 0
  norm_num [rejected, realize] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 1, 0, 1, 0⟩, 0, 2, ?_⟩
  simpa [actual, realize] using AuditBounds.linear_samples_vary

def family : Registration arena (type_of% (@quadratic_coefficient_defect)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨quadratic_coefficient_defect, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@quadratic_coefficient_defect) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditQuadratic.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditQuadratic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => elevate p.1 p.2.1 (fun i =>
    (p.2.2.1 : ℝ) / 2 * ((i : ℝ) / p.1) ^ 2 +
      p.2.2.2.1 * ((i : ℝ) / p.1) + p.2.2.2.2) k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
    definition := none
    coordinates := #[0, 1, 6, 7, 8]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end AuditQuadratic

namespace AuditSharpCorrection

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ≥0 (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ M m => sharpCorrectionConstant m M) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℕ) (_hn : 0 < n) (_hnm : n < m) (M : ℝ≥0) (c : ℝ),
    (∀ (f f' : ℝ → ℝ), ConvexOn ℝ (Icc 0 1) f →
      (∀ x ∈ Icc 0 1, HasDerivWithinAt f (f' x) (Icc 0 1) x) →
      LipschitzOnWith M f' (Icc 0 1) →
      nonnegativeCoefficients m ((B m f - C (c / m)) - (B n f - C (c / n)))) ↔
        R.readout () M m ≤ c

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hcoeff := (h 1 2 (by decide) (by decide) 1 0).mpr (by
    change (0 : ℝ) ≤ 0
    exact le_rfl)
  have hthreshold := (sharp_correction_iff 1 2 (by decide) (by decide) 1 0).mp hcoeff
  norm_num [sharpCorrectionConstant] at hthreshold

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 4, 6, ?_⟩
  change sharpCorrectionConstant 4 1 ≠ sharpCorrectionConstant 6 1
  norm_num [sharpCorrectionConstant]

def family : Registration arena (type_of% (@sharp_correction_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_correction_iff, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_correction_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditSharpCorrection.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditSharpCorrection.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ M m => sharpCorrectionConstant m M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end AuditSharpCorrection

namespace AuditDoubling

def rejected : Realization AuditSharpCorrection.signature :=
  realize AuditSharpCorrection.signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := AuditSharpCorrection.signature
  Law R := ∀ (n : ℕ) (_hn : 2 ≤ n) (M : ℝ≥0),
    R.readout () M (2 * n) ≤ (M : ℝ) / 6

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 2 (by decide) 0
  change (1 : ℝ) ≤ ((0 : ℝ≥0) : ℝ) / 6 at hzero
  norm_num at hzero

def family : Registration arena (type_of% (@doubling_sharpCorrectionConstant_le)) where
  actual := AuditSharpCorrection.actual
  bridge := Iff.rfl
  variation := ⟨doubling_sharpCorrectionConstant_le, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law AuditSharpCorrection.actual rejected rejected_law
  dependence := AuditSharpCorrection.dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@doubling_sharpCorrectionConstant_le) (Realization AuditSharpCorrection.signature) Unit Unit where
  unitName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditDoubling.unit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds.AuditDoubling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize AuditSharpCorrection.signature
    (fun _ M m => sharpCorrectionConstant m M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end AuditDoubling

end Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCoefficientBounds
