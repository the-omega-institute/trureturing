import D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The readout is the centered threshold value at each derivative order. -/

set_option autoImplicit false

open Filter LeanInformationAudit Set
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
  (threshold threshold_asymptotic)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def centered (n : ℕ) : ℝ :=
  (n : ℝ) * (threshold n - 1 / 2) - (5 / 8 : ℝ) * Real.log n

private abbrev evenOrders : Filter ℕ := atTop ⊓ 𝓟 {n : ℕ | Even n}

private def target : ℝ := Real.log (16 * Real.sqrt (2 * Real.pi)) / 4

private def actual : Realization signature :=
  realize signature (fun _ _ n => centered n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law r := Tendsto (r.readout () ()) evenOrders (𝓝 target)

private theorem evenOrders_neBot : evenOrders.NeBot := by
  have h : Tendsto (fun n : ℕ => 2 * n) atTop evenOrders := by
    apply tendsto_inf.2
    refine ⟨tendsto_atTop_mono (fun n => by change n ≤ 2 * n; omega) tendsto_id, ?_⟩
    exact tendsto_principal.2 (Eventually.of_forall fun n => ⟨n, by omega⟩)
  exact h.neBot

private theorem target_pos : 0 < target := by
  unfold target
  apply div_pos _ (by norm_num)
  apply Real.log_pos
  have h : 1 < Real.sqrt (2 * Real.pi) := (Real.lt_sqrt (by norm_num)).2 (by
    nlinarith [Real.pi_gt_three])
  linarith

private theorem rejected_law : ¬ arena.Law zeroReadout := by
  intro h
  let _ := evenOrders_neBot
  change Tendsto (fun _ : ℕ => (0 : ℝ)) evenOrders (𝓝 target) at h
  have heq := tendsto_nhds_unique h
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) evenOrders (𝓝 0))
  exact target_pos.ne' heq

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  let _ := evenOrders_neBot
  have hlim : Tendsto centered evenOrders (𝓝 target) := threshold_asymptotic
  obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds target_pos)).exists
  have hZero : centered 0 = 0 := by simp [centered]
  refine ⟨(), n, 0, ?_⟩
  change centered n ≠ centered 0
  rw [hZero]
  exact (mem_Ioi.mp hn).ne'

def family : Registration arena (type_of% @threshold_asymptotic) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨threshold_asymptotic, zeroReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threshold_asymptotic) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic.threshold_asymptotic.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic
