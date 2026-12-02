import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence
import Reg.Support.SingleDependentReadout

/-! Observations of Bernstein evaluation in the lower bounds and of the quartic in its symmetry. -/

namespace Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence

open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence
open _root_.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionRefutation
  (B admissible maxError midpointError)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit Filter Polynomial Set
open scoped Topology

noncomputable section

private abbrev Evaluation :=
  SingleDependentReadout.signature (Σ _ : ℝ → ℝ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

private def evaluation : Realization Evaluation :=
  realize Evaluation (fun _ p x => (B p.2 p.1).eval x) (fun e => nomatch e)

private def constantOne : Realization Evaluation :=
  realize Evaluation (fun _ _ _ => 1) (fun e => nomatch e)

private theorem evaluation_dependence : ObservationalDependence Evaluation evaluation := by
  intro _
  refine ⟨⟨id, 1⟩, 0, 1, ?_⟩
  norm_num [evaluation, realize, B, Finset.sum_range_succ, bernsteinPolynomial, Nat.choose,
    eval_finsetSum]

namespace Maximum

private def arena : Arena where
  signature := Evaluation
  Law R := ∀ (u : ℝ → ℝ) (_h : ContinuousOn u (Icc 0 1))
    (degree : ℕ → ℕ) (_hdegree : Tendsto degree atTop atTop),
    ∃ M : ℕ → ℝ, (∀ n, maxError u n (M n)) ∧ Tendsto M atTop (𝓝 0) ∧
      (∀ n x, x ∈ Icc (0 : ℝ) 1 →
        R.readout () ⟨u, n⟩ x - M n ≤ u x ∧ |(B n u).eval x - M n - u x| ≤ 2 * M n) ∧
      TendstoUniformlyOn (fun k x => (B (degree k) u).eval x - M (degree k))
        u atTop (Icc 0 1)

private theorem rejected_law : ¬ arena.Law constantOne := by
  intro h
  obtain ⟨M, hM, _, hbound, _⟩ := h (fun _ => 0) continuousOn_const id tendsto_id
  obtain ⟨y, _, hy⟩ := (hM 1).2
  have hzero : M 1 = 0 := by simpa [B] using hy.symm
  have hbad := (hbound 1 0 (by norm_num)).1
  norm_num [constantOne, realize, hzero] at hbad

def family : Registration arena (type_of% @maximum_corrected_uniform) where
  actual := realize Evaluation (fun _ p x => (B p.2 p.1).eval x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨maximum_corrected_uniform, constantOne, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law evaluation constantOne rejected_law
  dependence := evaluation_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@maximum_corrected_uniform) (Realization Evaluation) Unit Unit where
  unitName := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence.maximum_corrected_uniform.audit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence.Maximum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Evaluation (fun _ p x => (B p.2 p.1).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "fn", "arg",
        "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Maximum

namespace Midpoint

private def arena : Arena where
  signature := Evaluation
  Law R := ∀ (u : ℝ → ℝ) (_h : ConvexOn ℝ (Icc 0 1) u) (n : ℕ) (_hn : 0 < n),
    (∀ x ∈ Icc (0 : ℝ) 1, R.readout () ⟨u, n⟩ x - midpointError u n ≤ u x) ↔
      maxError u n (midpointError u n)

private theorem rejected_law : ¬ arena.Law constantOne := by
  intro h
  have hconvex : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun _ => (0 : ℝ)) :=
    convexOn_const _ (convex_Icc _ _)
  have hmax : maxError (fun _ => 0) 1 (midpointError (fun _ => 0) 1) := by
    refine ⟨fun x _ => ?_, 1/2, by norm_num, rfl⟩
    simp [midpointError, B]
  have hbad := (h (fun _ => 0) hconvex 1 (by decide)).2 hmax 0 (by norm_num)
  norm_num [constantOne, realize, midpointError, B] at hbad

def family : Registration arena (type_of% @midpoint_below_iff) where
  actual := realize Evaluation (fun _ p x => (B p.2 p.1).eval x) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨midpoint_below_iff, constantOne, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law evaluation constantOne rejected_law
  dependence := evaluation_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@midpoint_below_iff) (Realization Evaluation) Unit Unit where
  unitName := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence.midpoint_below_iff.audit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence.Midpoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize Evaluation (fun _ p x => (B p.2 p.1).eval x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Midpoint

namespace Quartic

private abbrev signature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => quartic (1 - x)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := Continuous quartic ∧ admissible quartic ∧
      (∀ x : ℝ, R.readout () () x = quartic x) ∧
      maxError quartic 2 (9 / 256) ∧ midpointError quartic 2 = 1 / 32 ∧
      (B 2 quartic).eval (1 / 4) - midpointError quartic 2 - quartic (1 / 4) = 1 / 256 ∧
      (∀ M N : ℝ, maxError quartic 2 M → maxError quartic 4 N →
        (B 4 quartic).eval (1 / 4) - N < (B 2 quartic).eval (1 / 4) - M)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hbad := h.2.2.1 (1/2)
  norm_num [rejected, realize, quartic] at hbad

def family : Registration arena (type_of% @quartic_obstructions) where
  actual := realize signature (fun _ _ x => quartic (1 - x)) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨quartic_obstructions, rejected, rejected_law⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), (1/2 : ℝ), ?_⟩
    change quartic (1 - 0) ≠ quartic (1 - 1/2)
    norm_num [quartic]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quartic_obstructions) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence.quartic_obstructions.audit
  realizationName := `Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence.Quartic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => quartic (1 - x)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Quartic

end

end Reg.D5.S3.Analytic.SeriesInequalities.OccilBernsteinCorrectionConvergence
