import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport
import Reg.Support.SingleDependentReadout

/-! Source-bound readout of the optimal affine squared-risk comparison. -/

namespace Reg.D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport

open LeanInformationAudit MeasureTheory
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

noncomputable section

universe u v w

private abbrev scalarSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization scalarSignature :=
  realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e)

private def rejected : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := scalarSignature
  Law R := ∀ {ι : Type u} [Fintype ι]
    {μ : Type v} {Outcome : μ → Type w} [∀ m, Fintype (Outcome m)] [Nonempty μ]
    (p x : ι → ℝ) (kernel : (m : μ) → ι → Outcome m → ℝ)
    {t lower upper : ℝ}, 0 ≤ t → lower ≤ upper → 0 < 1 + t * lower →
    (∀ i, x i ∈ Set.Icc lower upper) →
    (∀ i, 0 ≤ p i) → (∀ m i o, 0 ≤ kernel m i o) →
    R.readout () () (bayesRisk p x kernel / (1 + t * upper) ^ 3)
      (bayesRisk (fun i => p i * (1 + t * x i)) (fun i => tiltedScore t (x i)) kernel)

private theorem rejected_law : ¬ arena.{u, v, w}.Law rejected := by
  intro h
  exact h (ι := ULift.{u} Unit) (μ := ULift.{v} Unit)
    (Outcome := fun _ => ULift.{w} Unit)
    (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0)
    (t := 0) (lower := 0) (upper := 0) le_rfl le_rfl (by norm_num)
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl) (fun _ _ _ => le_rfl)

private theorem dependence : ObservationalDependence scalarSignature actual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  intro h
  have h₀ : (0 : ℝ) ≤ 0 := le_rfl
  have h₁ : (1 : ℝ) ≤ 0 := Eq.mp (congrFun h 0) h₀
  exact (not_le_of_gt zero_lt_one) h₁

def family : Registration arena.{u, v, w}
    (type_of% @bayes_risk_affine_transport.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bayes_risk_affine_transport.{u, v, w}, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bayes_risk_affine_transport.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport.bayes_risk_affine_transport.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev leftArena : Arena where
  signature := scalarSignature
  Law R := ∀ {ι : Type u} [Fintype ι]
    {μ : Type v} {Outcome : μ → Type w} [∀ m, Fintype (Outcome m)] [Nonempty μ]
    (p x : ι → ℝ) (kernel : (m : μ) → ι → Outcome m → ℝ)
    {lower upper : ℝ}, -1 < lower → lower ≤ upper →
    (∀ i, x i ∈ Set.Icc lower upper) →
    (∀ i, 0 ≤ p i) → (∀ m i o, 0 ≤ kernel m i o) →
    IntervalIntegrable (fun t : ℝ => t *
      bayesRisk (fun i => p i * (1 + t * x i)) (fun i => tiltedScore t (x i)) kernel)
      MeasureTheory.volume 0 1 →
    R.readout () () (bayesRisk p x kernel / (2 * (1 + upper) ^ 2))
      (∫ t : ℝ in (0 : ℝ)..1, t *
        bayesRisk (fun i => p i * (1 + t * x i)) (fun i => tiltedScore t (x i)) kernel)

private theorem left_rejected_law : ¬ leftArena.{u, v, w}.Law rejected := by
  intro h
  have hR : IntervalIntegrable (fun t : ℝ => t *
      bayesRisk (fun _ : ULift.{u} Unit => 0) (fun _ => 0)
        (fun (_ : ULift.{v} Unit) _ (_ : ULift.{w} Unit) => 0))
      MeasureTheory.volume 0 1 := by
    simp [bayesRisk, predictionRisk, intervalIntegrable_const]
  apply h (ι := ULift.{u} Unit) (μ := ULift.{v} Unit) (Outcome := fun _ => ULift.{w} Unit)
    (fun _ => 0) (fun _ => 0) (fun _ _ _ => 0)
    (lower := 0) (upper := 0) (by norm_num) le_rfl
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
  simpa [tiltedScore] using hR

def leftFamily : Registration leftArena.{u, v, w}
    (type_of% @bayes_risk_affine_left_moment.{u, v, w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@bayes_risk_affine_left_moment.{u, v, w}, rejected, left_rejected_law⟩
  sensitivity := sensitivity leftArena.Law actual rejected left_rejected_law
  dependence := dependence

def leftAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bayes_risk_affine_left_moment.{u, v, w}) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport.bayes_risk_affine_left_moment.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport.leftFamily
  realizationSource := none
  generated := false
  arena := .source ⟨leftArena⟩
  objectArena := .source ⟨leftArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source leftArena ⟨leftFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature (fun _ _ x y => x ≤ y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Recovery.Complementary.PetzAffineRiskTransport
