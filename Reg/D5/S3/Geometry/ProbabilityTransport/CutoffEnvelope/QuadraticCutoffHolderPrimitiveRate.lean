import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderPrimitiveRate
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audit of the right primitive coefficient in the cutoff curvature limit. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderPrimitiveRate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open Asymptotics Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev incomingSignature : Signature :=
  signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization incomingSignature :=
  realize incomingSignature (fun _ _ c => c ^ (-(2 : ℝ)⁻¹)) (fun e => nomatch e)

private def rejected : Realization incomingSignature :=
  realize incomingSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := incomingSignature
  Law O := ∀ {f : ℝ → ℝ} (_ : ContinuousOn f (Icc (-1 : ℝ) 1))
    (_ : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ f x) {C : FiniteMeasure ℝ}
    (_ : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {δ α ML MR cL cR : ℝ} (_ : 0 < δ) (_ : 0 < α) (_ : α ≤ 1)
    (_ : 0 < cL) (_ : 0 < cR) (_ : 0 ≤ ML) (_ : 0 ≤ MR)
    (_ : ∀ x ∈ Icc 0 (min δ 1), ∀ y ∈ Icc 0 (min δ 1),
      |f (-1 + x) - f (-1 + y)| ≤ ML * |x - y| ^ α)
    (_ : ∀ x ∈ Icc 0 (min δ 1), ∀ y ∈ Icc 0 (min δ 1), |f x - f y| ≤ MR * |x - y| ^ α)
    (_ : (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) - cL * t ^ 2) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (1 + α⁻¹)))
    (_ : (fun t : ℝ => (∫ x in 0..t, f x) - cR * t ^ 2) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (1 + α⁻¹))),
    let B := (C : Measure ℝ).real (Ioc 0 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    ContDiffAt ℝ 2 H 1 ∧ HasDerivAt (deriv H) (B / 2) 1 ∧
    (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ H (1 - s) ∧
      DifferentiableAt ℝ (deriv H) (1 - s)) ∧
    Tendsto (fun s : ℝ => (deriv (deriv H) (1 - s) - B / 2) / s)
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * (cL ^ (-(2 : ℝ)⁻¹) + O.readout () () cR) ^ (-(2 : ℝ))))

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let f := symmetricDensity id
  have hf : Continuous f := ((continuous_id.add continuous_const).abs.min continuous_id.abs)
  have hn (x : ℝ) : 0 ≤ f x := le_min (abs_nonneg _) (abs_nonneg _)
  have hLeft (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : f (-1 + t) = t :=
    symmetric_at_left id ht
  have hRight (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : f t = t :=
    symmetric_at_right id ht.1
  have hMax : min (1/2 : ℝ) 1 = 1/2 := min_eq_left (by norm_num)
  have hHolder {g : ℝ → ℝ} (hg : ∀ t ∈ Icc 0 (1/2), g t = t) :
      ∀ x ∈ Icc 0 (min (1/2 : ℝ) 1), ∀ y ∈ Icc 0 (min (1/2 : ℝ) 1),
        |g x - g y| ≤ 1 * |x - y| ^ (3/4 : ℝ) := by
    rw [hMax]
    intro x hx y hy
    rw [hg x hx, hg y hy, one_mul]
    have hxy : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x - y)) hxy
        (by norm_num : 0 ≤ (3/4 : ℝ)) (by norm_num : (3/4 : ℝ) ≤ 1)
  have hPrim (t : ℝ) : rightPrimitive id t = (1 / 2) * t ^ 2 := by
    change (∫ x in 0..t, x) = (1 / 2) * t ^ 2
    rw [integral_id]
    ring
  have hRate : (fun t : ℝ => rightPrimitive id t - (1/2) * t ^ 2) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (1 + (3/4 : ℝ)⁻¹)) := by
    exact (isLittleO_zero _ _).congr_left fun t => by rw [hPrim, sub_self]
  have hPL : (fun t : ℝ => leftPrimitive f t - (1/2) * t ^ 2) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (1 + (3/4 : ℝ)⁻¹)) := by
    refine hRate.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [(symmetric_primitives id ⟨ht.1.le, ht.2.le⟩).1]
  have hPR : (fun t : ℝ => rightPrimitive f t - (1/2) * t ^ 2) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (1 + (3/4 : ℝ)⁻¹)) := by
    refine hRate.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [(symmetric_primitives id ⟨ht.1.le, ht.2.le⟩).2]
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hα : (0 : ℝ) < 3 / 4 := by norm_num
  have hα1 : (3/4 : ℝ) ≤ 1 := by norm_num
  have hActual := quadratic_cutoff_curvature_of_holder_primitive_remainder hf.continuousOn
    (fun x _ => hn x) (C := densityCap hf) rfl hpos hα hα1 hpos hpos zero_le_one zero_le_one
    (hHolder hLeft) (hHolder hRight) hPL hPR
  have hChanged := law hf.continuousOn (fun x _ => hn x) (C := densityCap hf) rfl
    hpos hα hα1 hpos hpos zero_le_one zero_le_one (hHolder hLeft) (hHolder hRight) hPL hPR
  have heq := tendsto_nhds_unique hActual.2.2.2 hChanged.2.2.2
  let a : ℝ := (1/2 : ℝ) ^ (-(2 : ℝ)⁻¹)
  change 2 * (a + a) ^ (-(2 : ℝ)) = 2 * (a + 0) ^ (-(2 : ℝ)) at heq
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have ha2 : a ^ 2 = 2 := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Real.rpow_neg, Real.rpow_one]
  have hsum : (a + a) ^ 2 = 8 := by nlinarith
  rw [add_zero, Real.rpow_neg (add_nonneg ha ha), Real.rpow_neg ha,
    Real.rpow_two, Real.rpow_two, hsum, ha2] at heq
  norm_num at heq

private theorem dependence : ObservationalDependence incomingSignature actual := by
  intro _
  refine ⟨(), 1, 4, ?_⟩
  change (1 : ℝ) ^ (-(2 : ℝ)⁻¹) ≠ (4 : ℝ) ^ (-(2 : ℝ)⁻¹)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  norm_num [show √(4 : ℝ) = 2 by norm_num]

def family :
    Registration arena (type_of% @quadratic_cutoff_curvature_of_holder_primitive_remainder) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@quadratic_cutoff_curvature_of_holder_primitive_remainder, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_curvature_of_holder_primitive_remainder) (Realization incomingSignature)
    Unit Unit where
  unitName :=
    `CostTransport.CutoffEnvelope.quadratic_cutoff_curvature_of_holder_primitive_remainder.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderPrimitiveRate.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize incomingSignature (fun _ _ c => c ^ (-(2 : ℝ)⁻¹)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderPrimitiveRate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body",
        "arg", "arg", "arg", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffHolderPrimitiveRate
