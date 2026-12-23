import D5.S3.Analytic.Interpolation.RelativeTripleRecovery
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the weighted-tail lower bound within relative measure bounds. -/

open MeasureTheory Set LeanInformationAudit
open scoped BigOperators ENNReal
open D5.S3.Analytic.Interpolation.FirstTransitionStability
open D5.S3.Analytic.Interpolation.SeparatedTripleRecovery (finiteMixture endpointLaw)
open D5.S3.Analytic.Interpolation.RelativeTripleRecovery
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Analytic.Interpolation.RelativeTripleRecovery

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
  Law V := ∀ {I : Type u} {a b ε : ℝ}
    (ha : 0 < a) (he : 0 ≤ ε) (Q : Measure (Icc a b)) [IsProbabilityMeasure Q]
    {η : ℝ≥0∞} (hη : η ≤ 1)
    (cells : Finset I) (mass width : I → ℝ) (u v w : I → Icc a b)
    (hm : ∀ i ∈ cells, 0 ≤ mass i)
    (hwidth : ∀ i ∈ cells, 0 < width i ∧ width i / 8 ≤ (v i).1 - (u i).1 ∧
      width i / 8 ≤ (w i).1 - (v i).1 ∧ (w i).1 - (u i).1 ≤ width i)
    (hsep : (cells : Set I).PairwiseDisjoint (fun i => Ico (u i).1 (w i).1))
    (hpeak : ∀ i ∈ cells,
      2 * (mass i * (((w i).1 - (v i).1) * ((v i).1 - (u i).1) /
        ((w i).1 - (u i).1) / (v i).1)) ≤ ε)
    (hdom : finiteMixture cells mass (fun i => endpointLaw (u i) (v i) (w i)) +
      finiteMixture cells mass (fun i => Measure.dirac (v i)) ≤ η • Q)
    (weight : ℝ → ℝ) (lowerWeight : I → ℝ)
    (hWeight : ∀ i ∈ cells, IntegrableOn weight (Ico (u i).1 (w i).1))
    (hLower : ∀ i ∈ cells, 0 ≤ lowerWeight i ∧
      ∀ t ∈ Ico (u i).1 (w i).1, lowerWeight i ≤ weight t),
    ∃ Q₁ Q₂ : Measure (Icc a b),
      IsProbabilityMeasure Q₁ ∧ IsProbabilityMeasure Q₂ ∧
      (1 - η) • Q ≤ Q₁ ∧ Q₁ ≤ (1 + η) • Q ∧
      (1 - η) • Q ≤ Q₂ ∧ Q₂ ≤ (1 + η) • Q ∧
      (∀ t : ℝ, |survival Q₁ t - survival Q₂ t| ≤ ε) ∧
      IntegrableOn (fun t => |tail Q₁ t - tail Q₂ t| * weight t) (Icc a b) ∧
      V.readout () () (2 * (∑ i ∈ cells, mass i * (lowerWeight i * (a * width i / (32 * b)))))
        (∫ t in Icc a b, |tail Q₁ t - tail Q₂ t| * weight t)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let base : Icc (1 : ℝ) 1 := ⟨1, le_rfl, le_rfl⟩
  let points : ULift.{u} Unit → Icc (1 : ℝ) 1 := fun _ => base
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hFalse⟩ := h
    (I := ULift.{u} Unit) (a := 1) (b := 1) (ε := 0) zero_lt_one le_rfl
    (Measure.dirac base) (η := 0) (by simp)
    ∅ (fun _ => 0) (fun _ => 1) points points points
    (by simp) (by simp) (by simp) (by simp) (by simp [finiteMixture])
    (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  exact hFalse

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  exact (show ¬ (1 : ℝ) ≤ 0 by norm_num) ((congrFun h 0).mp le_rfl)

def family : Registration arena.{u} (type_of% @exists_relative_recovery_pair_of_separated_triples.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_relative_recovery_pair_of_separated_triples.{u}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual
    rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_relative_recovery_pair_of_separated_triples.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.Interpolation.RelativeTripleRecovery.exists_relative_recovery_pair_of_separated_triples.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.RelativeTripleRecovery.family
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
    owner := `D5.S3.Analytic.Interpolation.RelativeTripleRecovery
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.Interpolation.RelativeTripleRecovery
