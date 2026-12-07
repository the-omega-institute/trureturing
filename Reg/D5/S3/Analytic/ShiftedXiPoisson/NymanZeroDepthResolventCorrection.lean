import D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The zero-depth coefficient detects the dependence of the resolvent on the order. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
  (zero_depth_resolvent_second_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale (scaledIntegral)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ → ℝ → ℝ)

private def integralReadout : Realization signature :=
  realize signature (fun _ _ k p q => scaledIntegral p q k (1,0)) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ _ _ => 0) (fun e => nomatch e)

private def correction (I : ℝ → ℝ → ℝ) (k : ℕ) (p q : ℝ) : ℝ :=
  (p*q*(p+q) * I p q - 2 + 2*(k+3 : ℕ)*p*q) / (p*q*(p+q))

private def coefficient (k : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.range (k+3), ((k+3 : ℕ)-j : ℝ) * ((Nat.centralBinom j : ℝ) / 4^j)

private def arena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ),
    let I := R.readout () () k
    ∀ (p q : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
      Tendsto (fun e => correction I k (p e) (q e)) (𝓝[>] 0) (𝓝 (coefficient k))

private theorem tendsto_parameter : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem tendsto_double : Tendsto (fun e : ℝ => 2*e) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_parameter.const_mul (2 : ℝ)

private theorem sample_order : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 2*e := by
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [h] with e he
  exact ⟨he, by linarith only [he]⟩

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hh := h 0 id (fun e => 2*e) tendsto_double sample_order
  have hpair : Tendsto (fun e : ℝ => e*(2*e)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_parameter.mul tendsto_double
  have hsum : Tendsto (fun e : ℝ => e+2*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_parameter.add tendsto_double
  have hN : Tendsto (fun e : ℝ => e*(2*e)*(e+2*e)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hpair.mul hsum
  have hzero : Tendsto (fun e : ℝ => -2 + 6*(e*(2*e))) (𝓝[>] 0) (𝓝 0) := by
    refine (show Tendsto (fun e : ℝ =>
        correction (zeroReadout.readout () () 0) 0 e (2*e) * (e*(2*e)*(e+2*e)))
        (𝓝[>] 0) (𝓝 0) by simpa only [mul_zero, id_eq] using hh.mul hN).congr' ?_
    filter_upwards [sample_order] with e he
    have he₀ := he.1
    have hpos : 0 < e*(2*e)*(e+2*e) := by positivity
    unfold correction
    rw [div_mul_cancel₀ _ hpos.ne']
    change e*(2*e)*(e+2*e) * 0 - 2 + 2*(3 : ℝ)*e*(2*e) = _
    ring
  have hneg : Tendsto (fun e : ℝ => -2 + 6*(e*(2*e))) (𝓝[>] 0) (𝓝 (-2)) := by
    simpa using tendsto_const_nhds.add (hpair.const_mul (6 : ℝ))
  have hbad := tendsto_nhds_unique hzero hneg
  norm_num at hbad

private theorem dependence : ObservationalDependence signature integralReadout := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have hi (k : ℕ) :
      Tendsto (fun e : ℝ => correction (integralReadout.readout () () k) k e (2*e))
        (𝓝[>] 0) (𝓝 (coefficient k)) :=
    zero_depth_resolvent_second_correction k id (fun e => 2*e) tendsto_double sample_order
  have hsum : Tendsto (fun e : ℝ => e+2*e) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_parameter.add tendsto_double
  have h0 : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    refine (show Tendsto (fun e : ℝ =>
        (correction (integralReadout.readout () () 1) 1 e (2*e) -
          correction (integralReadout.readout () () 0) 0 e (2*e)) * (e+2*e))
        (𝓝[>] 0) (𝓝 0) by simpa only [mul_zero] using ((hi 1).sub (hi 0)).mul hsum).congr' ?_
    filter_upwards [sample_order] with e he
    have he₀ := he.1
    have hI := congrFun (congrFun heq e) (2*e)
    have hpos : 0 < e*(2*e)*(e+2*e) := by positivity
    unfold correction
    rw [hI, ← sub_div]
    push_cast
    field_simp [ne_of_gt he₀, hpos.ne']
    ring
  have hbad := tendsto_nhds_unique h0
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 2))
  norm_num at hbad

def integralFamily : Registration arena (type_of% @zero_depth_resolvent_second_correction) where
  actual := integralReadout
  bridge := Iff.rfl
  variation := ⟨@zero_depth_resolvent_second_correction, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law integralReadout
    zeroReadout zero_rejected
  dependence := dependence

def integralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_depth_resolvent_second_correction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection.integralAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection.integralFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨integralFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature integralReadout.readout integralReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
