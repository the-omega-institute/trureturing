import D5.S3.Geometry.ProbabilityTransport.PrescribedSurvivalResidual
import Reg.D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout

/-! The readout cost remains necessary for the comparison at a nonzero residual. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.PrescribedSurvivalResidual

open _root_.CostTransport.PrescribedSurvivalResidual
open _root_.CostTransport.JointSurvivalReadout (tailNorm)
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set
open scoped NNReal

open _root_.Reg.D5.S3.Geometry.ProbabilityTransport.JointSurvivalReadout
  (μ diagonal profile readout diagonal_coupling μ_pos read_int profile_mass
    source_norm target_norm survival_cost_zero source_admissible)

noncomputable section

private abbrev CapSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ≥0) (fun _ => ℝ≥0)

private def actual : Realization CapSignature :=
  realize CapSignature (fun _ _ cap => cap) (fun a => nomatch a)

private def rejected : Realization CapSignature :=
  realize CapSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := CapSignature
  Law O := ∀ (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (π : Measure (ℝ × ℝ)) (_hπ : CostTransport.IsCoupling π P Q)
    (_hsP : ∀ᵐ w ∂P, 0 < w) (_hsQ : ∀ᵐ w ∂Q, 0 < w)
    (F G residual : ℝ → ℝ) (_hF : Integrable F P) (_hG : Integrable G Q)
    (Δ : ℝ≥0) (pos neg ε δ : ℝ) (_hδ : 0 < δ)
    (_hP : (admissibleWithResidual P residual Δ pos neg (ε - δ)).Nonempty)
    (_hQ : (admissibleWithResidual Q residual Δ pos neg (ε - δ)).Nonempty),
    let C := (Δ : ℝ) * ∫ z, |z.1-z.2| / max z.1 z.2 ∂π
    let D := (O.readout () () Δ : ℝ) * ∫ z, |F z.1 - G z.2| ∂π
    let M := (Δ : ℝ) * ((∫ w, |F w| ∂P) + (∫ w, |G w| ∂Q))
    |valueWithResidual P F residual Δ pos neg ε - valueWithResidual Q G residual Δ pos neg ε| ≤
      δ / (δ + C) * D + C / (δ + C) * M

local instance : IsFiniteMeasure μ := by unfold μ; infer_instance

private def baseline (_ : ℝ) : ℝ := 1 / 2

private theorem example_slack :
    (admissibleWithResidual μ baseline 1 1 1 (4 - 1)).Nonempty := by
  refine ⟨fun _ => 0, ⟨aemeasurable_const, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · intro t ht
    norm_num [baseline, correction]

private theorem profile_admissible :
    profile ∈ admissibleWithResidual μ baseline 1 1 1 4 := by
  refine ⟨source_admissible.1, ?_⟩
  intro t ht
  calc
    |baseline t + correction μ profile t| ≤ |baseline t| + |correction μ profile t| :=
      abs_add_le _ _
    _ ≤ 4 := by
      have h := source_admissible.2 t ht
      norm_num [baseline]
      linarith

private theorem first_value : 1 ≤ valueWithResidual μ readout baseline 1 1 1 4 := by
  have hb : BddAbove ((fun h => tailNorm μ h readout) '' admissibleWithResidual μ baseline 1 1 1 4) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    change tailNorm μ f readout ≤ 1
    rw [source_norm f hf.1.2.2.1]
    have hcap := hf.1.2.1
    have hsecond := (ae_add_measure_iff.mp hcap).2
    simpa only [ae_dirac_eq, Filter.eventually_pure, NNReal.coe_one] using hsecond
  have h := le_csSup hb (mem_image_of_mem (fun f => tailNorm μ f readout) profile_admissible)
  change tailNorm μ profile readout ≤ valueWithResidual μ readout baseline 1 1 1 4 at h
  simpa [source_norm profile profile_mass, profile] using h

private theorem second_value : valueWithResidual μ (fun _ => 0) baseline 1 1 1 4 = 0 := by
  have hi : (fun h => tailNorm μ h (fun _ => 0)) '' admissibleWithResidual μ baseline 1 1 1 4 = {0} := by
    ext x
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact Set.mem_singleton_iff.mpr (target_norm f hf.1.2.2.1)
    · intro hx
      subst x
      exact ⟨profile, profile_admissible, target_norm profile profile_mass⟩
  simp [valueWithResidual, hi]

private theorem rejected_cap (cap : ℝ≥0) : rejected.readout () () cap = 0 := rfl

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hb := law μ μ diagonal diagonal_coupling μ_pos μ_pos readout (fun _ => 0)
    baseline read_int (integrable_const 0) 1 1 1 4 1 zero_lt_one example_slack example_slack
  norm_num [rejected_cap, survival_cost_zero, second_value] at hb
  linarith [first_value]

def family : Registration arena (type_of% @same_tolerance_of_slack) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@same_tolerance_of_slack, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@same_tolerance_of_slack) (Realization CapSignature) Unit Unit where
  unitName := `CostTransport.PrescribedSurvivalResidual.same_tolerance_of_slack.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.PrescribedSurvivalResidual.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CapSignature (fun _ _ cap => cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.PrescribedSurvivalResidual
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "value", "fn", "arg", "arg"]
      stateBinder := 13
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.PrescribedSurvivalResidual
