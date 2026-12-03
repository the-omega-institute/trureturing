import D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The correction laws observe the integral and pole readouts of the same three-node block. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection
  (scaled_integral_first_correction pole_balance_first_correction)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
  (eventually_unique_varying_threshold)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
  (scaledIntegral scaledPole clusterDepth cluster derivative)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ → ℝ → ℝ → ℝ)

private def integralReadout : Realization signature :=
  realize signature (fun _ _ k p q x => scaledIntegral p q k (1,x)) (fun e => nomatch e)

private def poleReadout : Realization signature :=
  realize signature (fun _ _ k p q z => scaledPole p q k (1,z)) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ _ _ _ => 0) (fun e => nomatch e)

private theorem zeroReadout_eval (k : ℕ) (p q x : ℝ) :
    zeroReadout.readout () () k p q x = 0 := rfl

private def integralArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ),
    let I := R.readout () () k
    ∀ {x₀ : ℝ}, x₀ < 1/2 → ∀ (p q x : ℝ → ℝ),
    Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    Tendsto x (𝓝[>] 0) (𝓝 x₀) →
    Tendsto (fun e =>
      (2*((1-x e)⁻¹)^(k+1) - p e*q e*(p e+q e) * I (p e) (q e) (x e)) / (p e*q e))
      (𝓝[>] 0)
      (𝓝 (2 * (2*((1-x₀)⁻¹)^(k+1) + (k+1 : ℕ)*((1-x₀)⁻¹)^(k+2))))

private def poleArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ),
    let P := R.readout () () k
    Odd k → ∀ (p q z : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
    (∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (clusterDepth (q e) 1) ∧
      derivative (p e) (q e) k 1 (z e) = 0) →
    Tendsto (fun e =>
      (2*((1-z e)⁻¹)^(k+1) -
        p e*q e*(p e+q e) * P (p e) (q e) (z e) / (z e)^(k+2)) / (p e*q e))
      (𝓝[>] 0) (𝓝 (2*((k : ℝ)+3)))

private theorem tendsto_parameter : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem tendsto_double : Tendsto (fun e : ℝ => 2*e) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_parameter.const_mul (2 : ℝ)

private theorem sample_order : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 2*e := by
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  filter_upwards [h] with e he
  exact ⟨he, by linarith only [he]⟩

private theorem remove_sample_denominator {a : ℝ → ℝ} {L : ℝ}
    (h : Tendsto (fun e => a e / (e * (2 * e))) (𝓝[>] 0) (𝓝 L)) :
    Tendsto a (𝓝[>] 0) (𝓝 0) := by
  have hD : Tendsto (fun e : ℝ => e*(2*e)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_parameter.mul tendsto_double
  have hmul : Tendsto (fun e => (a e/(e*(2*e)))*(e*(2*e))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h.mul hD
  refine hmul.congr' ?_
  filter_upwards [sample_order] with e he
  have he₀ := he.1
  exact div_mul_cancel₀ _ (by positivity)

private theorem constant_integral_rejected : ¬ integralArena.Law zeroReadout := by
  intro h
  have ht := h 0 (x₀ := 0) (by norm_num) id (fun e => 2*e) (fun _ => 0)
    tendsto_double sample_order tendsto_const_nhds
  have ht' : Tendsto (fun e : ℝ => 2/(e*(2*e))) (𝓝[>] 0) (𝓝 6) := by
    simpa [zeroReadout_eval, show (2 : ℝ) * (2+1) = 6 by norm_num] using ht
  have hk := tendsto_nhds_unique (remove_sample_denominator ht')
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2 : ℝ)) (𝓝[>] 0) (𝓝 2))
  norm_num at hk

private def sampleRoot (e : ℝ) : ℝ :=
  Classical.epsilon fun z =>
    z ∈ Ioo 0 (clusterDepth (2*e) 1) ∧ derivative e (2*e) 1 1 z = 0

private theorem sample_root_valid : ∀ᶠ e in 𝓝[>] (0 : ℝ),
    sampleRoot e ∈ Ioo 0 (clusterDepth (2*e) 1) ∧ derivative e (2*e) 1 1 (sampleRoot e) = 0 := by
  have hex := eventually_unique_varying_threshold 1 id (fun e => 2*e)
    tendsto_double sample_order (by decide)
  filter_upwards [hex] with e he
  have he' : ∃ z, z ∈ Ioo 0 (clusterDepth (2*e) 1) ∧ derivative e (2*e) 1 1 z = 0 := by
    simpa only [clusterDepth, derivative, cluster, one_pow, one_mul, id_eq] using he.exists
  exact Classical.epsilon_spec he'

private theorem constant_pole_rejected : ¬ poleArena.Law zeroReadout := by
  intro h
  have ht := h 1 (by decide) id (fun e => 2*e) sampleRoot
    tendsto_double sample_order sample_root_valid
  have ht' : Tendsto (fun e : ℝ => (2*((1-sampleRoot e)⁻¹)^2)/(e*(2*e))) (𝓝[>] 0) (𝓝 8) := by
    simpa [zeroReadout_eval, show (2 : ℝ) * (1+3) = 8 by norm_num] using ht
  have hsmall := (remove_sample_denominator ht').eventually
    (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨e, he, hz⟩ := (hsmall.and sample_root_valid).exists
  have hz₁ : sampleRoot e < 1 := by
    have hlt := hz.1.2
    dsimp [clusterDepth] at hlt
    nlinarith [sq_nonneg (2*e)]
  have hinv : 1 ≤ (1-sampleRoot e)⁻¹ := by
    simpa only [inv_one] using inv_anti₀ (sub_pos.mpr hz₁)
      (show 1-sampleRoot e ≤ 1 by linarith [hz.1.1])
  have hsq : 1 ≤ ((1-sampleRoot e)⁻¹)^2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hinv 2
  have he' : 2*((1-sampleRoot e)⁻¹)^2 < 1 := he
  linarith

private theorem integral_dependence : ObservationalDependence signature integralReadout := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have h := scaled_integral_first_correction 0 (x₀ := 0) (by norm_num) id (fun e => 2*e)
    (fun _ => 0) tendsto_double sample_order tendsto_const_nhds
  have g := scaled_integral_first_correction 1 (x₀ := 0) (by norm_num) id (fun e => 2*e)
    (fun _ => 0) tendsto_double sample_order tendsto_const_nhds
  have h₀ : Tendsto (fun e : ℝ =>
      (2-e*(2*e)*(e+2*e)*scaledIntegral e (2*e) 0 (1,0))/(e*(2*e)))
      (𝓝[>] 0) (𝓝 6) := by
    simpa [show (2 : ℝ) * (2+1) = 6 by norm_num] using h
  have h₁ : Tendsto (fun e : ℝ =>
      (2-e*(2*e)*(e+2*e)*scaledIntegral e (2*e) 0 (1,0))/(e*(2*e)))
      (𝓝[>] 0) (𝓝 8) := by
    have hg : Tendsto (fun e : ℝ =>
        (2-e*(2*e)*(e+2*e)*scaledIntegral e (2*e) 1 (1,0))/(e*(2*e)))
        (𝓝[>] 0) (𝓝 8) := by
      simpa [show (2 : ℝ) * (2+2) = 8 by norm_num] using g
    refine hg.congr ?_
    intro e
    have hi : scaledIntegral e (2*e) 0 (1,0) = scaledIntegral e (2*e) 1 (1,0) :=
      congrFun (congrFun (congrFun heq e) (2*e)) 0
    rw [hi]
  have hne := tendsto_nhds_unique h₀ h₁
  norm_num at hne

private theorem pole_dependence : ObservationalDependence signature poleReadout := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have h : scaledPole (1/4) (1/2) 0 (1,1/8) = scaledPole (1/4) (1/2) 1 (1,1/8) :=
    congrFun (congrFun (congrFun heq (1/4)) (1/2)) (1/8)
  norm_num [scaledPole,clusterDepth] at h

def integralFamily :
    Registration integralArena (type_of% @scaled_integral_first_correction) where
  actual := integralReadout
  bridge := Iff.rfl
  variation := ⟨@scaled_integral_first_correction, zeroReadout, constant_integral_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity integralArena.Law integralReadout
    zeroReadout constant_integral_rejected
  dependence := integral_dependence

def integralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scaled_integral_first_correction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection.integralAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection.integralFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integralArena⟩
  objectArena := .source ⟨integralArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source integralArena ⟨integralFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature integralReadout.readout integralReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection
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

def poleFamily : Registration poleArena (type_of% @pole_balance_first_correction) where
  actual := poleReadout
  bridge := Iff.rfl
  variation := ⟨@pole_balance_first_correction, zeroReadout, constant_pole_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity poleArena.Law poleReadout
    zeroReadout constant_pole_rejected
  dependence := pole_dependence

def poleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pole_balance_first_correction) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection.poleAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection.poleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨poleArena⟩
  objectArena := .source ⟨poleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source poleArena ⟨poleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature poleReadout.readout poleReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdCorrection
