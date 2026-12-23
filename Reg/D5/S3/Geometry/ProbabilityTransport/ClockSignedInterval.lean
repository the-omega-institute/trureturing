import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval

/-! Variations of the two score occurrences in the interval maximum law. -/

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval
open LeanInformationAudit Set

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval

abbrev signature : Signature where
  Params := Σ _ : ℝ, Σ _ : ℝ, ℝ
  State _ := ℝ
  Role := Bool
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p u => expScore p.1 p.2.1 p.2.2 u) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (A B s : ℝ) {l r : ℝ}, 0 < s → l ≤ r →
    ∃ u ∈ Icc l r,
      (u = l ∨ u = r ∨ (A < 0 ∧ B < 0 ∧ u = Real.log (B / A) / (2*s))) ∧
      ∀ v ∈ Icc l r, R.readout false ⟨A,B,s⟩ v ≤ R.readout true ⟨A,B,s⟩ u

private theorem bridge : (type_of% @exp_score_has_endpoint_or_stationary_max) ↔ arena.Law actual :=
  Iff.rfl

def altered (k : Bool) : Realization signature :=
  realize signature (fun role p u =>
    if role = k then (if k then -1 else 1) else actual.readout role p u)
    (fun e => nomatch e)

private theorem altered_fails (k : Bool) : ¬ arena.Law (altered k) := by
  intro h
  obtain ⟨u, hu, _, hmax⟩ := h 0 0 1 (l := 0) (r := 0) zero_lt_one le_rfl
  have he : u = 0 := le_antisymm hu.2 hu.1
  have hbad := hmax 0 ⟨le_rfl, le_rfl⟩
  cases k <;> norm_num [altered, actual, realize, expScore, he] at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1,0,1⟩, 0, 1, ?_⟩
  change expScore 1 0 1 0 ≠ expScore 1 0 1 1
  simpa [expScore] using Real.exp_lt_exp.mpr (show (0:ℝ) < 1 by norm_num) |>.ne

def source : Registration arena (type_of% @exp_score_has_endpoint_or_stationary_max) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp (@exp_score_has_endpoint_or_stationary_max), altered false, altered_fails false⟩
  sensitivity := ⟨fun k => ⟨altered k, fun role hne => by
    funext p u
    simp [altered,realize,hne], rfl, altered_fails k⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exp_score_has_endpoint_or_stationary_max) (Realization signature) Bool Unit where
  unitName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval.unit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }, {
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.ProbabilityTransport.ClockSignedInterval
