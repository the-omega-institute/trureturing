import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderPrimitiveRate
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound audits for the recovered density amplitude and the matched-cutoff limit. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderPrimitiveRate

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open _root_.CostTransport.CutoffEnvelope
open Asymptotics Filter LeanInformationAudit MeasureTheory Set
open scoped Topology

set_option autoImplicit false

noncomputable section

private abbrev coefficientSignature : Signature :=
  signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def rejected : Realization coefficientSignature :=
  realize coefficientSignature (fun _ _ _ => 0) (fun e => nomatch e)

namespace DensityRate

private def actual : Realization coefficientSignature :=
  realize coefficientSignature (fun _ p c => p * c) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := coefficientSignature
  Law O := ∀ {P g : ℝ → ℝ} {c α δ M p : ℝ} (_ : 1 + α ≤ p) (_ : 0 < α) (_ : 0 < δ)
    (_ : ∀ t ∈ Ioo 0 δ, HasDerivAt P (g t) t)
    (_ : ∀ x ∈ Ioo 0 δ, ∀ y ∈ Ioo 0 δ, |g x - g y| ≤ M * |x - y| ^ α)
    (_ : (fun t : ℝ => P t - c * t ^ p) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ => t ^ ((p - 1) + (p - 1) / α))),
    Tendsto (fun t : ℝ => g t / t ^ (p - 1)) (𝓝[>] 0) (𝓝 (O.readout () p c))

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  let P := fun t : ℝ => (1 / 2) * t ^ 2
  have hD (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (id t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul (1/2 : ℝ) using 1
    · rfl
    · simp [id]
  have hHolder (x : ℝ) (_ : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) (_ : y ∈ Ioo (0 : ℝ) 1) :
      |id x - id y| ≤ 1 * |x - y| ^ (1 : ℝ) := by simp [Real.rpow_one]
  have hp (t : ℝ) : t ^ (2 : ℝ) = t ^ (2 : ℕ) := by norm_cast
  have hR : (fun t => P t - (1/2) * t ^ (2 : ℝ)) =o[𝓝[>] (0 : ℝ)]
      (fun t => t ^ (((2 : ℝ) - 1) + ((2 : ℝ) - 1) / 1)) :=
    (isLittleO_zero _ _).congr_left fun t => by rw [hp, show P t = (1/2) * t ^ 2 from rfl, sub_self]
  have hOne : Tendsto (fun t : ℝ => id t / t ^ ((2 : ℝ) - 1)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ht.ne']
  have hChanged := law (p := 2) (α := 1) (δ := 1) (c := 1/2) (M := 1)
    (by norm_num) one_pos one_pos hD hHolder hR
  change Tendsto (fun t : ℝ => id t / t ^ ((2 : ℝ) - 1)) (𝓝[>] 0) (𝓝 0)
    at hChanged
  have heq := tendsto_nhds_unique hOne hChanged
  norm_num at heq

def family : Registration arena (type_of% @density_rate_of_holder_power_primitive) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@density_rate_of_holder_power_primitive, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := by
    intro _
    exact ⟨2, 1, 2, by change (2 : ℝ) * 1 ≠ 2 * 2; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@density_rate_of_holder_power_primitive) (Realization coefficientSignature) Unit Unit where
  unitName := `CostTransport.CutoffEnvelope.density_rate_of_holder_power_primitive.audit
  realizationName :=
    Lean.Name.str (Lean.Name.str
      `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderPrimitiveRate
      "DensityRate") "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature (fun _ p c => p * c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderPrimitiveRate
    definition := none
    coordinates := #[6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DensityRate

namespace CutoffCurvature

private def actual : Realization coefficientSignature :=
  realize coefficientSignature (fun _ p c => c ^ (-p⁻¹)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := coefficientSignature
  Law O := ∀ {f : ℝ → ℝ} (_ : ContinuousOn (fun x => max (f x) 0) (Icc (-1 : ℝ) 1))
    {C : FiniteMeasure ℝ}
    (_ : (C : Measure ℝ) = (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      (fun x => ENNReal.ofReal (f x)))
    {r δ αL αR ML MR pL pR cL cR : ℝ} (_ : r ∈ Ioo (-1 : ℝ) 1) (_ : 0 < δ)
    (_ : 0 < αL) (_ : 0 < αR) (_ : 1 + αL ≤ pL) (_ : 1 + αR ≤ pR)
    (_ : 0 < cL) (_ : 0 < cR)
    (_ : ∀ x ∈ Icc 0 (min δ (1 - r)), ∀ y ∈ Icc 0 (min δ (1 - r)),
      |f (-1 + x) - f (-1 + y)| ≤ ML * |x - y| ^ αL)
    (_ : ∀ x ∈ Icc 0 (min δ (1 - r)), ∀ y ∈ Icc 0 (min δ (1 - r)),
      |f (r + x) - f (r + y)| ≤ MR * |x - y| ^ αR)
    (_ : (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) - cL * t ^ pL) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ ((pL - 1) + (pL - 1) / αL)))
    (_ : (fun t : ℝ => (∫ x in r..(r + t), f x) - cR * t ^ pR) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ ((pR - 1) + (pR - 1) / αR))),
    let b := 1 - r
    let B := (C : Measure ℝ).real (Ioc r 1)
    let H := envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) C B
    let p := max pL pR
    let σ := (if pL = p then cL ^ (-pL⁻¹) else 0) +
      (if pR = p then O.readout () pR cR else 0)
    ContDiffAt ℝ 2 H b ∧ HasDerivAt (deriv H) (B / 2) b ∧
    (∀ᶠ s in 𝓝[>] 0, DifferentiableAt ℝ H (b - s) ∧ DifferentiableAt ℝ (deriv H) (b - s)) ∧
    Tendsto (fun s : ℝ => (deriv (deriv H) (b - s) - B / 2) / s ^ (p - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 ((r + 1) * p * σ ^ (-p)))

private theorem rejectedLaw : ¬ arena.Law rejected := by
  intro law
  let f := symmetricDensity id
  have hf : Continuous f := ((continuous_id.add continuous_const).abs.min continuous_id.abs)
  have hg : ContinuousOn (fun x => max (f x) 0) (Icc (-1 : ℝ) 1) :=
    (hf.sup continuous_const).continuousOn
  have hLeft (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : f (-1 + t) = t :=
    symmetric_at_left id ht
  have hRight (t : ℝ) (ht : t ∈ Icc 0 (1/2)) : f (0 + t) = t := by
    simpa only [f, zero_add, id_eq] using symmetric_at_right id ht.1
  have hMax : min (1/2 : ℝ) (1 - 0) = 1/2 := by norm_num
  have hHolder {g : ℝ → ℝ} (hEq : ∀ t ∈ Icc 0 (1/2), g t = t) :
      ∀ x ∈ Icc 0 (min (1/2 : ℝ) (1 - 0)), ∀ y ∈ Icc 0 (min (1/2 : ℝ) (1 - 0)),
        |g x - g y| ≤ 1 * |x - y| ^ (1 : ℝ) := by
    rw [hMax]
    intro x hx y hy
    simp [hEq x hx, hEq y hy, Real.rpow_one]
  have hPrim (t : ℝ) : rightPrimitive id t = (1 / 2) * t ^ (2 : ℝ) := by
    change (∫ x in 0..t, x) = (1 / 2) * t ^ (2 : ℝ)
    rw [integral_id, show t ^ (2 : ℝ) = t ^ (2 : ℕ) by norm_cast]
    ring
  have hRate : (fun t : ℝ => rightPrimitive id t - (1/2) * t ^ (2 : ℝ)) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (((2 : ℝ) - 1) + ((2 : ℝ) - 1) / 1)) :=
    (isLittleO_zero _ _).congr_left fun t => by rw [hPrim, sub_self]
  have hPL : (fun t : ℝ => leftPrimitive f t - (1/2) * t ^ (2 : ℝ)) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (((2 : ℝ) - 1) + ((2 : ℝ) - 1) / 1)) := by
    refine hRate.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [(symmetric_primitives id ⟨ht.1.le, ht.2.le⟩).1]
  have hPR : (fun t : ℝ => rightPrimitive f t - (1/2) * t ^ (2 : ℝ)) =o[𝓝[>] 0]
      (fun t : ℝ => t ^ (((2 : ℝ) - 1) + ((2 : ℝ) - 1) / 1)) := by
    refine hRate.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    rw [(symmetric_primitives id ⟨ht.1.le, ht.2.le⟩).2]
  have hzero : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hp : (1 : ℝ) + 1 ≤ 2 := by norm_num
  have hActual := quadratic_cutoff_power_curvature_of_holder_primitive_remainders hg
    (C := densityCap hf) rfl hzero hpos one_pos one_pos hp hp hpos hpos
    (hHolder hLeft) (hHolder hRight) hPL (by simpa only [zero_add, rightPrimitive] using hPR)
  have hChanged := law hg (C := densityCap hf) rfl hzero hpos one_pos one_pos hp hp hpos hpos
    (hHolder hLeft) (hHolder hRight) hPL (by simpa only [zero_add, rightPrimitive] using hPR)
  have heq := tendsto_nhds_unique hActual.2.2.2 hChanged.2.2.2
  simp only [zero_add, max_self, ite_true, one_mul] at heq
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

def family :
    Registration arena
      (type_of% @quadratic_cutoff_power_curvature_of_holder_primitive_remainders) where
  actual := actual
  bridge := Iff.rfl
  variation :=
    ⟨@quadratic_cutoff_power_curvature_of_holder_primitive_remainders, rejected, rejectedLaw⟩
  sensitivity := sensitivity arena.Law actual rejected rejectedLaw
  dependence := by
    intro _
    refine ⟨2, 1, 4, ?_⟩
    change (1 : ℝ) ^ (-(2 : ℝ)⁻¹) ≠ (4 : ℝ) ^ (-(2 : ℝ)⁻¹)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    norm_num [show √(4 : ℝ) = 2 by norm_num]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@quadratic_cutoff_power_curvature_of_holder_primitive_remainders)
    (Realization coefficientSignature) Unit Unit where
  unitName :=
    Lean.Name.str
      `CostTransport.CutoffEnvelope.quadratic_cutoff_power_curvature_of_holder_primitive_remainders
      "audit"
  realizationName :=
    Lean.Name.str (Lean.Name.str
      `Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderPrimitiveRate
      "CutoffCurvature") "family"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coefficientSignature (fun _ p c => c ^ (-p⁻¹)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderPrimitiveRate
    definition := none
    coordinates := #[11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "value", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CutoffCurvature

end

end Reg.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.PowerCutoffHolderPrimitiveRate
