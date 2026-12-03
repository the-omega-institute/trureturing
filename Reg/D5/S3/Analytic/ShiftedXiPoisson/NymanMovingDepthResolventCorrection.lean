import D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection
import Reg.Support.SingleDependentReadout

/-! The moving-depth limits detect changes in the resolvent integral and pole. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
  (clusterDepth derivative scaledIntegral scaledPole)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanVaryingEndpointThresholdScale
  (eventually_unique_varying_threshold)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℝ → ℝ → ℝ → ℝ)

private def integral : Realization signature :=
  realize signature (fun _ _ k p q x => scaledIntegral p q k (1, x)) (fun e => nomatch e)

private def shiftedIntegral : Realization signature :=
  realize signature (fun _ _ k p q x => scaledIntegral p q k (1, x) + 1)
    (fun e => nomatch e)

private def pole : Realization signature :=
  realize signature (fun _ _ k p q z => scaledPole p q k (1, z)) (fun e => nomatch e)

private def shiftedPole : Realization signature :=
  realize signature (fun _ _ k p q z => scaledPole p q k (1, z) + z ^ (k + 2))
    (fun e => nomatch e)

private def normalizer (p q : ℝ) : ℝ := p * q * (p + q)

private def correction (I : ℝ) (k : ℕ) (p q x : ℝ) : ℝ :=
  (normalizer p q * I - 2 * smoothFactor (k + 1) (1 - x) 0 +
    2 * p * q * firstFactor (k + 1) (1 - x) 0) / normalizer p q

private def integralCoefficient (k : ℕ) (x₀ : ℝ) : ℝ :=
  (4 / Real.pi) * ∫ u : ℝ in Ioi 0, centeredRemainder (k + 1) (1 - x₀) (u ^ 2)

private def poleCoefficient (k : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.range (k + 3),
    ((k + 3 : ℕ) - j : ℝ) * ((Nat.centralBinom j : ℝ) / 4 ^ j)

private def integralArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ),
    let I := R.readout () () k
    ∀ {x₀ : ℝ}, x₀ < 1 / 2 → ∀ (p q x : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
      Tendsto x (𝓝[>] 0) (𝓝 x₀) →
      Tendsto (fun e => correction (I (p e) (q e) (x e)) k (p e) (q e) (x e))
        (𝓝[>] 0) (𝓝 (integralCoefficient k x₀))

private def poleArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ),
    let P := R.readout () () k
    Odd k → ∀ (p q z : ℝ → ℝ), Tendsto q (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < p e ∧ p e < q e) →
      (∀ᶠ e in 𝓝[>] (0 : ℝ), z e ∈ Ioo 0 (clusterDepth (q e) 1) ∧
        derivative (p e) (q e) k 1 (z e) = 0) →
      let normalizer := fun e => p e * q e * (p e + q e)
      Tendsto (fun e =>
        (normalizer e * (P (p e) (q e) (z e) / (z e) ^ (k + 2)) -
          2 * smoothFactor (k + 1) (1 - z e) 0 +
          2 * p e * q e * firstFactor (k + 1) (1 - z e) 0) / normalizer e)
        (𝓝[>] 0) (𝓝 (poleCoefficient k))

private theorem correction_add_one (I : ℝ) (k : ℕ) (p q x : ℝ)
    (hp : 0 < p) (hpq : p < q) :
    correction (I + 1) k p q x = correction I k p q x + 1 := by
  have hq := hp.trans hpq
  have hN : normalizer p q ≠ 0 := (mul_pos (mul_pos hp hq) (add_pos hp hq)).ne'
  unfold correction
  field_simp [hN]
  ring

private theorem sample_tendsto : Tendsto (fun e : ℝ => 2 * e) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using h.const_mul (2 : ℝ)

private theorem sample_order : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < 2 * e := by
  have h : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  exact h.mono fun _ he => ⟨he, by linarith⟩

private theorem shiftedIntegral_rejected : ¬ integralArena.Law shiftedIntegral := by
  intro h
  have hx : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  have ha := moving_depth_integral_limit 0 (by norm_num : (0 : ℝ) < 1 / 2)
    id (fun e => 2 * e) (fun _ => 0) sample_tendsto sample_order hx
  have hb := h 0 (by norm_num : (0 : ℝ) < 1 / 2) id (fun e => 2 * e) (fun _ => 0)
    sample_tendsto sample_order hx
  have hc : Tendsto (fun e =>
      correction (shiftedIntegral.readout () () 0 e (2 * e) 0) 0 e (2 * e) 0)
      (𝓝[>] 0) (𝓝 (integralCoefficient 0 0 + 1)) := by
    refine (ha.add_const 1).congr' ?_
    filter_upwards [sample_order] with e he
    exact (correction_add_one (scaledIntegral e (2 * e) 0 (1, 0)) 0 e (2 * e) 0
      he.1 he.2).symm
  have heq := tendsto_nhds_unique hb hc
  linarith

private theorem integral_dependence : ObservationalDependence signature integral := by
  rintro ⟨⟩
  obtain ⟨⟨⟩, a, b, hne⟩ :=
    _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanZeroDepthResolventCorrection.integralFamily.dependence ()
  refine ⟨(), a, b, fun heq => hne ?_⟩
  funext p q
  exact congrFun (congrFun (congrFun heq p) q) 0

private theorem shiftedPole_rejected : ¬ poleArena.Law shiftedPole := by
  classical
  intro h
  let E (e z : ℝ) : Prop :=
    z ∈ Ioo 0 (clusterDepth (2 * e) 1) ∧ derivative e (2 * e) 1 1 z = 0
  have hodd : Odd (1 : ℕ) := by decide
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ z, E e z := by
    have hs := eventually_unique_varying_threshold 1 id (fun e => 2 * e)
      sample_tendsto sample_order hodd
    filter_upwards [hs] with e he
    have hex := he.exists
    simpa [E, clusterDepth, derivative,
      _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.cluster] using hex
  let z (e : ℝ) : ℝ := if h : ∃ u, E e u then h.choose else 0
  have hz : ∀ᶠ e in 𝓝[>] (0 : ℝ), E e (z e) := by
    filter_upwards [he] with e hx
    simpa only [z, dite_eq_left hx] using hx.choose_spec
  have ha := moving_depth_pole_limit 1 hodd id (fun e => 2 * e) z
    sample_tendsto sample_order hz
  have hb := h 1 hodd id (fun e => 2 * e) z sample_tendsto sample_order hz
  have hc : Tendsto (fun e =>
      correction (shiftedPole.readout () () 1 e (2 * e) (z e) / (z e) ^ (1 + 2 : ℕ))
        1 e (2 * e) (z e)) (𝓝[>] 0) (𝓝 (poleCoefficient 1 + 1)) := by
    refine (ha.add_const 1).congr' ?_
    filter_upwards [sample_order, hz] with e he hz'
    have hpow : (z e) ^ (1 + 2 : ℕ) ≠ 0 := pow_ne_zero _ hz'.1.1.ne'
    change correction (scaledPole e (2 * e) 1 (1, z e) / (z e) ^ (1 + 2 : ℕ))
        1 e (2 * e) (z e) + 1 =
      correction ((scaledPole e (2 * e) 1 (1, z e) + (z e) ^ (1 + 2 : ℕ)) /
        (z e) ^ (1 + 2 : ℕ)) 1 e (2 * e) (z e)
    rw [add_div, div_self hpow, correction_add_one _ _ _ _ _ he.1 he.2]
  have heq := tendsto_nhds_unique hb hc
  linarith

private theorem pole_dependence : ObservationalDependence signature pole := by
  rintro ⟨⟩
  refine ⟨(), 0, 1, fun heq => ?_⟩
  have h := congrFun (congrFun (congrFun heq 0) 0) 0
  change scaledPole 0 0 0 (1, 0) = scaledPole 0 0 1 (1, 0) at h
  norm_num [scaledPole, clusterDepth] at h

def integralFamily : Registration integralArena (type_of% @moving_depth_integral_limit) where
  actual := integral
  bridge := Iff.rfl
  variation := ⟨@moving_depth_integral_limit, shiftedIntegral, shiftedIntegral_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity integralArena.Law integral
    shiftedIntegral shiftedIntegral_rejected
  dependence := integral_dependence

def poleFamily : Registration poleArena (type_of% @moving_depth_pole_limit) where
  actual := pole
  bridge := Iff.rfl
  variation := ⟨@moving_depth_pole_limit, shiftedPole, shiftedPole_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity poleArena.Law pole
    shiftedPole shiftedPole_rejected
  dependence := pole_dependence

def integralAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_depth_integral_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection.integralAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection.integralFamily
  realizationSource := none
  generated := false
  arena := .source ⟨integralArena⟩
  objectArena := .source ⟨integralArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source integralArena ⟨integralFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature integral.readout integral.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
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

def poleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moving_depth_pole_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection.poleAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection.poleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨poleArena⟩
  objectArena := .source ⟨poleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source poleArena ⟨poleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature pole.readout pole.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanMovingDepthResolventCorrection
