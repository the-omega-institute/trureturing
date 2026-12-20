import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound registration of the normalized curvature modulus in the joint limit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

private noncomputable abbrev fourthRoot (x : ℝ) := Real.sqrt (Real.sqrt x)
private noncomputable abbrev r₀ := fourthRoot (6/5 : ℝ)

private theorem fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

open LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature := _root_.Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℝ × ℝ × ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ x => x.2.2.2^5 * optimalPhysicalModulus x.1 x.2.1 x.2.2.1 x.2.2.2)
    (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def jointArena : Arena where
  signature := signature
  Law model :=
    let readModulus := model.readout () ()
    ∀ {a : ℝ}, 0 < a → ∀ t cap : ℝ → ℝ,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, t ε ∈ Icc 0 1) → (∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < cap ε) →
      Tendsto cap (𝓝[>] 0) (𝓝 0) →
      let zeroBest := fun ε => sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (limitingCost a (a*ε*t ε) (a*ε*(1-t ε))) p.1 p.2) '' cappedUnitDirections)
      Tendsto (fun ε => (zeroBest ε / a - 4) / fourthRoot ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) ∧
      Tendsto (fun ε => (readModulus (a,a*ε*t ε,a*ε*(1-t ε),cap ε) - zeroBest ε) / (a * cap ε))
        (𝓝[>] 0) (𝓝 (1/2))

private theorem test_domain :
    (∀ᶠ _ε : ℝ in 𝓝[>] 0, (0:ℝ) ∈ Icc 0 1) ∧
      (∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε) ∧ Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
  ⟨Eventually.of_forall (fun _ => by norm_num), self_mem_nhdsWithin,
    tendsto_id.mono_left nhdsWithin_le_nhds⟩

private theorem zero_rejected : ¬ jointArena.Law zeroReadout := by
  intro h
  obtain ⟨ht,hp,hc⟩ := test_domain
  have he := h (a := 1) (by norm_num) (fun _ => 0) id ht hp hc
  have hS : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hCont : Continuous fourthRoot := Real.continuous_sqrt.comp Real.continuous_sqrt
    simpa [fourthRoot] using hCont.continuousAt.tendsto.comp hc
  let z := fun ε => sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineHessian (limitingCost 1 0 ε) p.1 p.2) '' cappedUnitDirections)
  have hz : Tendsto (fun ε => (z ε - 4)/fourthRoot ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) := by
    simpa only [z, id_eq, one_mul, mul_zero, sub_zero, mul_one, div_one] using he.1
  have h4 := (hz.mul hS).add_const 4
  rw [mul_zero, zero_add] at h4
  have hz4 : Tendsto z (𝓝[>] 0) (𝓝 4) := by
    refine h4.congr' ?_
    filter_upwards [hp] with ε hε
    rw [div_mul_cancel₀ _ (fourthRoot_pos hε).ne', sub_add_cancel]
  have h0 : Tendsto (fun ε => -(z ε)/ε) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa only [z, id_eq, one_mul, mul_zero, sub_zero, mul_one, zeroReadout,
      realize, zero_sub] using he.2
  have hContr := h0.mul hc
  rw [mul_zero] at hContr
  have hNeg : Tendsto (fun ε => -(z ε)) (𝓝[>] 0) (𝓝 0) := by
    refine hContr.congr' ?_
    filter_upwards [hp] with ε hε
    exact div_mul_cancel₀ _ hε.ne'
  have heq := tendsto_nhds_unique hNeg hz4.neg
  norm_num at heq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨ht,hp,hc⟩ := test_domain
  have h := joint_curvature_limit (a := 1) (by norm_num) (fun _ => 0) id ht hp hc
  have hS : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hCont : Continuous fourthRoot := Real.continuous_sqrt.comp Real.continuous_sqrt
    simpa [fourthRoot] using hCont.continuousAt.tendsto.comp hc
  let z := fun ε => sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    lineHessian (limitingCost 1 0 ε) p.1 p.2) '' cappedUnitDirections)
  let f := fun ε : ℝ => ε^5 * optimalPhysicalModulus 1 0 ε ε
  have hz : Tendsto (fun ε => (z ε - 4)/fourthRoot ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) := by
    simpa only [z, id_eq, one_mul, mul_zero, sub_zero, mul_one, div_one] using h.1
  have h4 := (hz.mul hS).add_const 4
  rw [mul_zero, zero_add] at h4
  have hz4 : Tendsto z (𝓝[>] 0) (𝓝 4) := by
    refine h4.congr' ?_
    filter_upwards [hp] with ε hε
    rw [div_mul_cancel₀ _ (fourthRoot_pos hε).ne', sub_add_cancel]
  have hDiff : Tendsto (fun ε => (f ε-z ε)/ε) (𝓝[>] 0) (𝓝 (1/2)) := by
    simpa only [z, f, id_eq, one_mul, mul_zero, sub_zero, mul_one] using h.2
  have hF := (hDiff.mul hc).add hz4
  rw [mul_zero, zero_add] at hF
  have hf : Tendsto f (𝓝[>] 0) (𝓝 4) := by
    refine hF.congr' ?_
    filter_upwards [hp] with ε hε
    rw [id_eq, div_mul_cancel₀ _ hε.ne', sub_add_cancel]
  obtain ⟨ε, hε⟩ := (hf.eventually (Ioi_mem_nhds (show (0:ℝ) < 4 by norm_num))).exists
  refine ⟨(), (1,0,ε,ε), (1,0,ε,0), ?_⟩
  change f ε ≠ 0^5 * optimalPhysicalModulus 1 0 ε 0
  simpa only [zero_pow (by decide : (5:ℕ) ≠ 0), zero_mul] using (show 0 < f ε from hε).ne'

noncomputable def jointCapFamily : Registration jointArena (type_of% @joint_curvature_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@joint_curvature_limit, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity jointArena.Law actual
    zeroReadout zero_rejected
  dependence := dependence



set_option linter.style.longLine false in
noncomputable def jointCapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@joint_curvature_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit.joint_curvature_limit.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit.jointCapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨jointArena⟩
  objectArena := .source ⟨jointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source jointArena ⟨jointCapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit
