import D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Both laws observe the fixed-order residual derivative as the three upper depths move. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
  (eventually_unique_three_node_threshold three_node_threshold_scale)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanPrescribedUpperBlock (residual residual_odd_bound)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ → ℝ → ℝ → ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ k a b e x =>
    iteratedDeriv k (residual ({1, 1-e^2*a^2, 1-e^2*b^2} : Finset ℝ)) x)
    (fun e => nomatch e)

private def constantReadout (c : ℝ) : Realization signature :=
  realize signature (fun _ _ _ _ _ _ _ => c) (fun e => nomatch e)

private def existenceArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ),
    let D := R.readout () () k
    ∀ (a b : ℝ), 0 < a → a < b → Odd k →
      ∀ᶠ e : ℝ in 𝓝[>] 0, ∃! z : ℝ, z ∈ Ioo 0 (1-e^2*b^2) ∧ D a b e z = 0

private def scaleArena : Arena where
  signature := signature
  Law R := ∀ (k : ℕ),
    let D := R.readout () () k
    ∀ (a b : ℝ), 0 < a → a < b → Odd k → ∀ (z : ℝ → ℝ),
      (∀ᶠ e : ℝ in 𝓝[>] 0, z e ∈ Ioo 0 (1-e^2*b^2) ∧ D a b e (z e) = 0) →
        Tendsto (fun e : ℝ => (z e)^(k+2)/e^3) (𝓝[>] 0)
          (𝓝 (2*((k : ℝ)+1)*a*b*(a+b)))

private theorem rejected_existence : ¬ existenceArena.Law (constantReadout 1) := by
  intro h
  obtain ⟨_, z, hz, _⟩ := (h 1 1 2 (by norm_num) (by norm_num) (by decide)).exists
  have hone : (1 : ℝ) = 0 := hz.2
  norm_num at hone

private theorem rejected_scale : ¬ scaleArena.Law (constantReadout 0) := by
  intro h
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, e ∈ Ioo 0 (1/4 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hz : ∀ᶠ e : ℝ in 𝓝[>] 0, e^2 ∈ Ioo 0 (1-e^2*(2 : ℝ)^2) ∧
      (constantReadout 0).readout () () 1 1 2 e (e^2) = 0 := by
    filter_upwards [he] with e he'
    have hs := pow_le_pow_left₀ he'.1.le he'.2.le 2
    refine ⟨⟨sq_pos_of_pos he'.1, ?_⟩, rfl⟩
    norm_num at hs ⊢
    linarith
  have ht := h 1 1 2 (by norm_num) (by norm_num) (by decide) (fun e => e^2) hz
  have ht' : Tendsto (fun e : ℝ => (e^2)^3/e^3) (𝓝[>] 0) (𝓝 24) := by
    norm_num at ht
    exact ht
  have hidentity : Tendsto (fun e : ℝ => e^3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0)).pow 3
  have hzero : Tendsto (fun e : ℝ => (e^2)^3/e^3) (𝓝[>] 0) (𝓝 0) := by
    refine hidentity.congr' ?_
    filter_upwards [he] with e he'
    field_simp [he'.1.ne']
  have hvals := tendsto_nhds_unique ht' hzero
  norm_num at hvals

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have he : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  have hex := eventually_unique_three_node_threshold 1 1 2 (by norm_num) (by norm_num) (by decide)
  obtain ⟨e, he, z, hz, _⟩ := (he.and hex).exists
  let u : ℝ := 1-e^2*(1 : ℝ)^2
  let v : ℝ := 1-e^2*(2 : ℝ)^2
  let B : Finset ℝ := {1,u,v}
  have hvu : v < u := by dsimp [u,v]; nlinarith [sq_pos_of_pos he]
  have hu1 : u < 1 := by dsimp [u]; nlinarith [sq_pos_of_pos he]
  have hv1 := hvu.trans hu1
  have hzv : z < v := hz.1.2
  have hB : ∀ b ∈ B, z < b ∧ b ≤ 1 := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨hzv.trans hv1, le_rfl⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ⟨hzv.trans hvu, hu1.le⟩
    rw [Finset.mem_singleton.mp hb]
    exact ⟨hzv, hv1.le⟩
  have hn1 : (1 : ℝ) ∉ ({u,v} : Finset ℝ) := by simp [hu1.ne', hv1.ne']
  have hn2 : u ∉ ({v} : Finset ℝ) := by simp [hvu.ne']
  have hcard : B.card = 3 := by
    dsimp [B]
    rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
      Finset.card_singleton]
  have hodd : Odd (B.card + 2) := by rw [hcard]; exact ⟨2, rfl⟩
  have hD := residual_odd_bound (a := z) ⟨hz.1.1, hzv.trans hv1⟩
    hB ⟨hz.1.1, le_rfl⟩ 2 hodd
  refine ⟨(), 1, 2, ?_⟩
  intro heq
  have heq' : iteratedDeriv 1 (residual B) z = iteratedDeriv 2 (residual B) z :=
    congrFun (congrFun (congrFun (congrFun heq 1) 2) e) z
  have hz0 : iteratedDeriv 1 (residual B) z = 0 := hz.2
  rw [← heq', hz0] at hD
  norm_num at hD

def existenceFamily :
    Registration existenceArena (type_of% @eventually_unique_three_node_threshold) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@eventually_unique_three_node_threshold, constantReadout 1, rejected_existence⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity existenceArena.Law actual
    (constantReadout 1) rejected_existence
  dependence := dependence

def scaleFamily :
    Registration scaleArena (type_of% @three_node_threshold_scale) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_node_threshold_scale, constantReadout 0, rejected_scale⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scaleArena.Law actual
    (constantReadout 0) rejected_scale
  dependence := dependence

def existenceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@eventually_unique_three_node_threshold) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.existenceAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.existenceFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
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

def scaleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_node_threshold_scale) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.scaleAudit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale.scaleFamily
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanThreeEndpointThresholdScale
