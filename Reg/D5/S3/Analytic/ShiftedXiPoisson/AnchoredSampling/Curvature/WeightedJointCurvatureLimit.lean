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
    ∀ {a capRatio : ℝ}, 0 < a → ∀ t cap : ℝ → ℝ,
      (∀ᶠ ε : ℝ in 𝓝[>] 0, t ε ∈ Icc 0 1) → (∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < cap ε) →
      Tendsto (fun ε => cap ε / fourthRoot ε) (𝓝[>] 0) (𝓝 capRatio) →
      Tendsto (fun ε => (readModulus (a,a*ε*t ε,a*ε*(1-t ε),cap ε) / a - 4) / fourthRoot ε)
        (𝓝[>] 0) (𝓝 ((40/3)*r₀+capRatio/2))

private theorem vanishing_scale :
    Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ε / fourthRoot ε) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto fourthRoot (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hCont : Continuous fourthRoot := Real.continuous_sqrt.comp Real.continuous_sqrt
    simpa [fourthRoot] using hCont.continuousAt.tendsto.comp
        (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0))
  refine ⟨hs, ?_⟩
  have hRoot (x : ℝ) (hx : 0 ≤ x) : fourthRoot x ^ 4 = x := by
    change (Real.sqrt (Real.sqrt x)) ^ (2*2) = x
    rw [pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]
  have h := hs.pow 3
  rw [zero_pow (by decide : (3:ℕ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with ε hε
  have he : 0 < ε := hε
  calc
    fourthRoot ε ^ 3 = fourthRoot ε ^ 4 / fourthRoot ε := by
      field_simp [(fourthRoot_pos he).ne']
    _ = ε / fourthRoot ε := by rw [hRoot ε he.le]

private theorem zero_rejected : ¬ jointArena.Law zeroReadout := by
  intro h
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, (0:ℝ) ∈ Icc 0 1 := Eventually.of_forall fun _ => by norm_num
  have he := h (a := 1) (capRatio := 0) (by norm_num) (fun _ => 0) id ht hp vanishing_scale.2
  have h0 : Tendsto (fun ε : ℝ => (-4:ℝ) / fourthRoot ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) := by
    simpa only [zeroReadout, realize, zero_div, zero_sub, add_zero] using he
  have hContr := h0.mul vanishing_scale.1
  rw [mul_zero] at hContr
  have hNeg : Tendsto (fun _ : ℝ => (-4:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine hContr.congr' ?_
    filter_upwards [hp] with ε hε
    exact div_mul_cancel₀ _ (fourthRoot_pos hε).ne'
  have heq := tendsto_nhds_unique hNeg
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (-4:ℝ)) (𝓝[>] 0) (𝓝 (-4)))
  norm_num at heq

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ht : ∀ᶠ ε : ℝ in 𝓝[>] 0, (0:ℝ) ∈ Icc 0 1 := Eventually.of_forall fun _ => by norm_num
  have hL := joint_curvature_limit (a := 1) (capRatio := 0) (by norm_num) (fun _ => 0) id ht hp
    vanishing_scale.2
  let f := fun ε : ℝ => ε^5 * optimalPhysicalModulus 1 0 ε ε
  have hLim : Tendsto (fun ε => (f ε - 4)/fourthRoot ε) (𝓝[>] 0) (𝓝 ((40/3)*r₀)) := by
    simpa only [f, id_eq, one_mul, mul_zero, sub_zero, mul_one, div_one, zero_div, add_zero] using hL
  have h4 := (hLim.mul vanishing_scale.1).add_const 4
  rw [mul_zero, zero_add] at h4
  have hf : Tendsto f (𝓝[>] 0) (𝓝 4) := by
    refine h4.congr' ?_
    filter_upwards [hp] with ε hε
    rw [div_mul_cancel₀ _ (fourthRoot_pos hε).ne', sub_add_cancel]
  have hPositive := hf.eventually (Ioi_mem_nhds (show (0:ℝ) < 4 by norm_num))
  obtain ⟨ε, hε⟩ := hPositive.exists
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
