import D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Both laws use the readout of the fixed-order residual derivative as the upper pair moves. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale
  (eventually_unique_endpoint_threshold endpoint_threshold_scale)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock (residual residual_odd_bound)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ k e x =>
    iteratedDeriv k (residual ({1, 1 - e^2} : Finset ℝ)) x)
    (fun e => nomatch e)

private def constantReadout (c : ℝ) : Realization signature :=
  realize signature (fun _ _ _ _ _ => c) (fun e => nomatch e)

private def existenceArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), Even k →
    let D := R.readout () () k
    ∀ᶠ e : ℝ in 𝓝[>] 0, ∃! z : ℝ, z ∈ Ioo 0 (1 - e^2) ∧ D e z = 0

private def scaleArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ), Even k → ∀ (z : ℝ → ℝ),
    let D := R.readout () () k
    (∀ᶠ e : ℝ in 𝓝[>] 0, z e ∈ Ioo 0 (1 - e^2) ∧ D e (z e) = 0) →
    Tendsto (fun e : ℝ => (z e)^(k+2) / e) (𝓝[>] 0) (𝓝 (2 * ((k : ℝ) + 1)))

private theorem rejected_existence : ¬ existenceArena.Law (constantReadout 1) := by
  intro h
  obtain ⟨_, z, hz, _⟩ := (h 0 ⟨0, rfl⟩).exists
  have hone : (1 : ℝ) = 0 := hz.2
  norm_num at hone

private theorem rejected_scale : ¬ scaleArena.Law (constantReadout 0) := by
  intro h
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 (1/2 : ℝ) := by
    exact Ioo_mem_nhdsGT (by norm_num)
  have hz : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 (1 - e^2) ∧
      (constantReadout 0).readout () () 0 e e = 0 := by
    filter_upwards [he] with e he'
    have hs := pow_le_pow_left₀ he'.1.le he'.2.le 2
    norm_num at hs
    exact ⟨⟨he'.1, by linarith [he'.2]⟩, rfl⟩
  have hlim : Tendsto (fun e : ℝ => e^2/e) (𝓝[>] 0) (𝓝 2) := by
    simpa using h 0 ⟨0, rfl⟩ (fun e => e) hz
  have hid : Tendsto (fun e : ℝ => e^2/e) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [he] with e he'
    change e = e^2/e
    field_simp [he'.1.ne']
  have hvals := tendsto_nhds_unique hlim hid
  norm_num at hvals

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, z, hz, _⟩ :=
    (he.and (eventually_unique_endpoint_threshold 0 ⟨0, rfl⟩)).exists
  let B : Finset ℝ := {1, 1 - e^2}
  have hlt : (1 : ℝ) - e^2 < 1 := by linarith [sq_pos_of_pos he]
  have hB : ∀ b ∈ B, z < b ∧ b ≤ 1 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨hz.1.2.trans hlt, le_rfl⟩
    · rw [Finset.mem_singleton.mp hb]
      exact ⟨hz.1.2, hlt.le⟩
  have hcard : B.card = 2 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hlt.ne'),
      Finset.card_singleton]
  have hodd : Odd (B.card + 1) := by rw [hcard]; exact ⟨1, rfl⟩
  have hD := residual_odd_bound (a := z) ⟨hz.1.1, hz.1.2.trans hlt⟩
    hB ⟨hz.1.1, le_rfl⟩ 1 hodd
  refine ⟨(), 0, 1, ?_⟩
  intro heq
  have heq' : iteratedDeriv 0 (residual B) z = iteratedDeriv 1 (residual B) z :=
    congrFun (congrFun heq e) z
  have hz0 : iteratedDeriv 0 (residual B) z = 0 := hz.2
  rw [← heq', hz0] at hD
  norm_num at hD

def existenceFamily :
    Registration existenceArena (type_of% @eventually_unique_endpoint_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eventually_unique_endpoint_threshold, constantReadout 1, rejected_existence⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity existenceArena.Law actual
    (constantReadout 1) rejected_existence
  dependence := dependence

def scaleFamily : Registration scaleArena (type_of% @endpoint_threshold_scale) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@endpoint_threshold_scale, constantReadout 0, rejected_scale⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleArena.Law actual
    (constantReadout 0) rejected_scale
  dependence := dependence

def existenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_unique_endpoint_threshold) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale.existenceAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale.existenceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨existenceArena⟩
  objectArena := .source ⟨existenceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source existenceArena ⟨existenceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def scaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@endpoint_threshold_scale) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale.scaleAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale.scaleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scaleArena⟩
  objectArena := .source ⟨scaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleArena ⟨scaleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanEndpointThresholdScale
