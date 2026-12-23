import D5.S3.Analytic.Interpolation.SeparatedTripleRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the weighted tail lower bound for packed triples. -/

open MeasureTheory Set LeanInformationAudit
open scoped BigOperators
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open D5.S3.Analytic.Interpolation.SeparatedTripleRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Interpolation.SeparatedTripleRecovery

universe u

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law V := ∀ {I : Type u} {a b ε M : ℝ}
    (ha : 0 < a) (he : 0 ≤ ε)
    (cells : Finset I) (mass width : I → ℝ) (u v w : I → Icc a b)
    (base : Icc a b) {A : Set (Icc a b)} (hbase : base ∈ A)
    (hA : ∀ i ∈ cells, u i ∈ A ∧ v i ∈ A ∧ w i ∈ A)
    (hm : ∀ i ∈ cells, 0 ≤ mass i) (hmass : (∑ i ∈ cells, mass i) ≤ 1)
    (hwidth : ∀ i ∈ cells, 0 < width i ∧ width i / 8 ≤ (v i).1 - (u i).1 ∧
      width i / 8 ≤ (w i).1 - (v i).1 ∧ (w i).1 - (u i).1 ≤ width i)
    (hsep : (cells : Set I).PairwiseDisjoint (fun i => Ico (u i).1 (w i).1))
    (hpeak : ∀ i ∈ cells, mass i * (width i / a) ≤ ε)
    (moment : Icc a b → ℝ) (cost : I → ℝ)
    (hcost : ∀ i ∈ cells, moment (u i) ≤ cost i ∧ moment (v i) ≤ cost i ∧ moment (w i) ≤ cost i)
    (hbaseCost : 0 ≤ moment base) (hbudget : moment base + (∑ i ∈ cells, mass i * cost i) ≤ M)
    (weight : ℝ → ℝ) (lowerWeight : I → ℝ)
    (hWeight : ∀ i ∈ cells, IntegrableOn weight (Ico (u i).1 (w i).1))
    (hLower : ∀ i ∈ cells, 0 ≤ lowerWeight i ∧
      ∀ t ∈ Ico (u i).1 (w i).1, lowerWeight i ≤ weight t),
    ∃ Q₁ Q₂ : Measure (Icc a b),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧ Q₁ Aᶜ = 0 ∧ Q₂ Aᶜ = 0 ∧
      Integrable moment Q₁ ∧ Integrable moment Q₂ ∧
      (∫ x, moment x ∂Q₁) ≤ M ∧ (∫ x, moment x ∂Q₂) ≤ M ∧
      (∀ t : ℝ, |survival Q₁ t - survival Q₂ t| ≤ ε) ∧
      IntegrableOn (fun t => |tail Q₁ t - tail Q₂ t| * weight t) (Icc a b) ∧
      V.readout () () (∑ i ∈ cells, mass i * (lowerWeight i * (a * width i / (32 * b))))
        (∫ t in Icc a b, |tail Q₁ t - tail Q₂ t| * weight t)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let base : Icc (1 : ℝ) 1 := ⟨1, le_rfl, le_rfl⟩
  let points : ULift.{u} Unit → Icc (1 : ℝ) 1 := fun _ => base
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hFalse⟩ := h
    (I := ULift.{u} Unit) (a := 1) (b := 1) (ε := 0) (M := 0) zero_lt_one le_rfl
    ∅ (fun _ => 0) (fun _ => 1) points points points base (A := univ) (mem_univ _)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (fun _ => 0) (fun _ => 0) (by simp) le_rfl (by simp)
    (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  exact hFalse

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact (show ¬ (1 : ℝ) ≤ 0 by norm_num) ((congrFun h 0).mp le_rfl)

def family : Registration arena.{u} (type_of% @exists_recovery_pair_of_separated_triples.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_recovery_pair_of_separated_triples.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual
    rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_recovery_pair_of_separated_triples.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.SeparatedTripleRecovery.exists_recovery_pair_of_separated_triples.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.SeparatedTripleRecovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.SeparatedTripleRecovery
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Interpolation.SeparatedTripleRecovery
