import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost
import Reg.Support.SingleDependentReadout

/-! Source-bound cost readout for the sharp three-register limit. -/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Reg.D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording
open _root_.D5.S3.Quantum.Information.RecordWriting.TwoRegister (Law)

open private costsAt allThreeReadable costsAt_bddBelow from
  D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost
open private Protocol.cost_nonneg from
  D5.S3.Quantum.Information.RecordWriting.LocalBathWeakRecording

noncomputable section

abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ m => threeRecordInfimum m) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law S := Tendsto (fun m : ℝ => S.readout () () m / m ^ 2) (𝓝[>] 0) (𝓝 2)

private theorem zero_cost : threeRecordInfimum 0 = 0 := by
  let p : Law (Point (Fin 3)) := uniform
  let t : Protocol p := .stop
  have hz : (0 : ℝ) ∈ costsAt 0 := by
    refine ⟨t, t, ?_, ?_⟩
    · intro i
      refine ⟨fun _ => false, ?_⟩
      simp [readoutError, t, Protocol.final, p, (uniform : Law (Point (Fin 3))).normalized]
    · simp [productCost, t, Protocol.activity, Protocol.entropy]
  unfold threeRecordInfimum
  apply le_antisymm (csInf_le (costsAt_bddBelow 0) hz)
  apply le_csInf ⟨0, hz⟩
  rintro c ⟨t₀, t₁, _, rfl⟩
  exact mul_nonneg
    (div_nonneg (add_nonneg (Protocol.cost_nonneg t₀).1 (Protocol.cost_nonneg t₁).1) (by norm_num))
    (div_nonneg (add_nonneg (Protocol.cost_nonneg t₀).2.1 (Protocol.cost_nonneg t₁).2.1)
      (by norm_num))

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  have hlarge := (tendsto_order.1 three_record_cost_ratio_tendsto).1 1 (by norm_num)
  have hpos : ∀ᶠ m : ℝ in 𝓝[>] 0, 0 < m := self_mem_nhdsWithin
  obtain ⟨m, hm, hm'⟩ := (hlarge.and hpos).exists
  have hcost : 0 < threeRecordInfimum m := by
    have h := (lt_div_iff₀ (sq_pos_of_pos hm')).mp hm
    nlinarith [sq_pos_of_pos hm']
  refine ⟨(), 0, m, ?_⟩
  change threeRecordInfimum 0 ≠ threeRecordInfimum m
  rw [zero_cost]
  exact hcost.ne

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  change Tendsto (fun m : ℝ => (0 : ℝ) / m ^ 2) (𝓝[>] 0) (𝓝 2) at h
  have h' : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 2) := by
    simpa only [zero_div] using h
  have h₀ : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
  exact (by norm_num : (0 : ℝ) ≠ 2) (tendsto_nhds_unique h₀ h')

def family : Registration arena (type_of% three_record_cost_ratio_tendsto) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨three_record_cost_ratio_tendsto, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    three_record_cost_ratio_tendsto (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost.mainUnit
  realizationName := `Reg.D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => threeRecordInfimum m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Information.RecordWriting.SharpThreeRecordCost
