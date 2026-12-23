import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderSharpness
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audits of the powers used to normalize the leading primitives. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderSharpness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open Asymptotics Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev powerSignature : Signature :=
  signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization powerSignature :=
  realize powerSignature (fun _ p t => t ^ p) (fun e => nomatch e)

private def rejected : Realization powerSignature :=
  realize powerSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence powerSignature actual := by
  intro _
  refine ⟨3, 1 / 2, 1 / 4, ?_⟩
  change (1 / 2 : ℝ) ^ (3 : ℝ) ≠ (1 / 4 : ℝ) ^ (3 : ℝ)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, Real.rpow_natCast, Real.rpow_natCast]
  norm_num

namespace Density

private abbrev arena : Arena where
  signature := powerSignature
  Law O := ∀ {α p c : ℝ} (_ : 0 < α) (_ : α ≤ 1)
    (_ : 1 + α < p) (_ : 0 < c),
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ (∀ t > 0, 0 < g t) ∧
      (∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |g x - g y| ≤ M * |x - y| ^ α) ∧
      ((fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) - c * t ^ p) =O[𝓝[>] (0 : ℝ)]
        (fun t : ℝ => t ^ ((p - 1) + (p - 1) / α))) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) / O.readout () p t) (𝓝[>] 0) (𝓝 c) ∧
      ∀ a : ℝ, ¬ Tendsto (fun t : ℝ => g t / t ^ (p - 1)) (𝓝[>] 0) (𝓝 a)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  obtain ⟨g, _, _, _, _, _, hlimit, _⟩ := law (α := 1) (p := 3) (c := 1 / 3)
    one_pos le_rfl (by norm_num) (by norm_num)
  change Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, g x) / 0) (𝓝[>] 0) (𝓝 (1 / 3)) at hlimit
  simp only [div_zero] at hlimit
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hlimit hzero
  norm_num at heq

def family : Registration arena (type_of% @power_primitive_sharpness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@power_primitive_sharpness, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@power_primitive_sharpness) (Realization powerSignature) Unit Unit where
  unitName := Lean.Name.str `CostTransport.CutoffEnvelope.power_primitive_sharpness "audit"
  realizationName := Lean.Name.str
    (Lean.Name.str `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderSharpness "Density") "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize powerSignature (fun _ p t => t ^ p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderSharpness
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "fn", "arg", "fn", "fn",
        "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Density

namespace Cutoff

private abbrev arena : Arena where
  signature := powerSignature
  Law O := ∀ {α p c : ℝ}
    (_ : 0 < α) (_ : α ≤ 1) (_ : 1 + α < p) (_ : 0 < c),
    ∃ (f : ℝ → ℝ) (hf : Continuous f), (∀ x, 0 ≤ f x) ∧
      (∃ M : ℝ,
        (∀ x ∈ Icc 0 (1 / 2 : ℝ), ∀ y ∈ Icc 0 (1 / 2 : ℝ),
          |f (-1 + x) - f (-1 + y)| ≤ M * |x - y| ^ α) ∧
        (∀ x ∈ Icc 0 (1 / 2 : ℝ), ∀ y ∈ Icc 0 (1 / 2 : ℝ),
          |f x - f y| ≤ M * |x - y| ^ α)) ∧
      let q := (p - 1) + (p - 1) / α
      ((fun t : ℝ => leftPrimitive f t - c * t ^ p) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ q)) ∧
      ((fun t : ℝ => rightPrimitive f t - c * t ^ p) =O[𝓝[>] (0 : ℝ)] (fun t => t ^ q)) ∧
      Tendsto (fun t : ℝ => leftPrimitive f t / O.readout () p t) (𝓝[>] 0) (𝓝 c) ∧
      Tendsto (fun t : ℝ => rightPrimitive f t / t ^ p) (𝓝[>] 0) (𝓝 c) ∧
      ContDiffAt ℝ 2 (cutoffEnvelope hf) 1 ∧
      HasDerivAt (deriv (cutoffEnvelope hf)) (baselineBudget f / 2) 1 ∧
      (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ (cutoffEnvelope hf) (1 - s) ∧
        DifferentiableAt ℝ (deriv (cutoffEnvelope hf)) (1 - s)) ∧
      ∀ a : ℝ, ¬ Tendsto
        (fun s : ℝ => (deriv (deriv (cutoffEnvelope hf)) (1 - s) - baselineBudget f / 2) /
          s ^ (p - 1))
        (𝓝[>] 0) (𝓝 a)

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  obtain ⟨f, _, _, _, _, _, hlimit, _⟩ := law (α := 1) (p := 3) (c := 1 / 3)
    one_pos le_rfl (by norm_num) (by norm_num)
  change Tendsto (fun t : ℝ => leftPrimitive f t / 0) (𝓝[>] 0) (𝓝 (1 / 3)) at hlimit
  simp only [div_zero] at hlimit
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have heq := tendsto_nhds_unique hlimit hzero
  norm_num at heq

def family : Registration arena (type_of% @quadratic_cutoff_power_bigO_nonconvergence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_power_bigO_nonconvergence, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_power_bigO_nonconvergence) (Realization powerSignature) Unit Unit where
  unitName := Lean.Name.str `CostTransport.CutoffEnvelope.quadratic_cutoff_power_bigO_nonconvergence "audit"
  realizationName := Lean.Name.str
    (Lean.Name.str `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderSharpness "Cutoff") "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize powerSignature (fun _ p t => t ^ p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderSharpness
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "body", "arg", "arg", "body", "arg", "arg", "fn", "arg",
        "fn", "fn", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cutoff

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderSharpness
