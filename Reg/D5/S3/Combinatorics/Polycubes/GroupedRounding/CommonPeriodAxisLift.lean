import D5.S3.Combinatorics.Polycubes.GroupedRounding.CommonPeriodAxisLift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Truth readouts for a common radius step as the dimension varies. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.CommonPeriodAxisLift

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.CommonPeriodAxisLift
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisExactPeriod
  (physicalCommonPeriod_six_iff_dvd)

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ × ℕ) (fun _ => Bool)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ v => @decide (PhysicalCommonPeriod v.1 v.2) (Classical.propDecidable _))
    (fun e => nomatch e)

private def onlySeven : Realization signature :=
  realize signature (fun _ _ v => decide (v.1 = 7)) (fun e => nomatch e)

private def constantTrue : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev descentArena : Arena where
  signature := signature
  Law R := ∀ k p, R.readout () () (k+1,p) = true → R.readout () () (k,p) = true

private abbrev divisorArena : Arena where
  signature := signature
  Law R := ∀ k p, 6 ≤ k → R.readout () () (k,p) = true → 60 ∣ p

private theorem only_seven_rejected : ¬ descentArena.Law onlySeven := by
  intro law
  have impossible := law 6 0 (by decide)
  change false = true at impossible
  exact Bool.noConfusion impossible

private theorem constant_rejected : ¬ divisorArena.Law constantTrue := by
  intro law
  exact (by decide : ¬ 60 ∣ (1 : ℕ)) (law 6 1 le_rfl rfl)

private theorem descent_bridge : (type_of% @physical_common_period_of_succ) ↔
    descentArena.Law actual := by
  unfold descentArena actual realize
  change (∀ k p, PhysicalCommonPeriod (k+1) p → PhysicalCommonPeriod k p) ↔
    (∀ k p, @decide (PhysicalCommonPeriod (k+1) p) (Classical.propDecidable _) = true →
      @decide (PhysicalCommonPeriod k p) (Classical.propDecidable _) = true)
  simp only [decide_eq_true_eq]

private theorem divisor_bridge : (type_of% @every_common_period_above_six_dvd) ↔
    divisorArena.Law actual := by
  unfold divisorArena actual realize
  change (∀ k p, 6 ≤ k → PhysicalCommonPeriod k p → 60 ∣ p) ↔
    (∀ k p, 6 ≤ k → @decide (PhysicalCommonPeriod k p) (Classical.propDecidable _) = true → 60 ∣ p)
  simp only [decide_eq_true_eq]

private theorem dependence : ObservationalDependence signature actual := by
  classical
  intro role
  refine ⟨(), (6,0), (6,1), ?_⟩
  change @decide (PhysicalCommonPeriod 6 0) (Classical.propDecidable _) ≠
    @decide (PhysicalCommonPeriod 6 1) (Classical.propDecidable _)
  have zero := (physicalCommonPeriod_six_iff_dvd 0).mpr (dvd_zero 60)
  have one : ¬ PhysicalCommonPeriod 6 1 := fun h =>
    (by decide : ¬ 60 ∣ (1 : ℕ)) (every_common_period_above_six_dvd 6 1 le_rfl h)
  rw [decide_eq_true zero, decide_eq_false one]
  decide

noncomputable def descentFamily :
    Registration descentArena (type_of% @physical_common_period_of_succ) where
  actual := actual
  bridge := descent_bridge
  variation := ⟨descent_bridge.mp physical_common_period_of_succ, onlySeven, only_seven_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ only_seven_rejected
  dependence := dependence

noncomputable def divisorFamily :
    Registration divisorArena (type_of% @every_common_period_above_six_dvd) where
  actual := actual
  bridge := divisor_bridge
  variation := ⟨divisor_bridge.mp every_common_period_above_six_dvd, constantTrue, constant_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ constant_rejected
  dependence := dependence

noncomputable def descentAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_common_period_of_succ) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``physical_common_period_of_succ "__information_unit"
  realizationName := ``descentFamily
  realizationSource := none
  generated := false
  arena := .source ⟨descentArena⟩
  objectArena := .source ⟨descentArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source descentArena ⟨descentFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ v => @decide (PhysicalCommonPeriod v.1 v.2) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

noncomputable def divisorAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@every_common_period_above_six_dvd) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``every_common_period_above_six_dvd "__information_unit"
  realizationName := ``divisorFamily
  realizationSource := none
  generated := false
  arena := .source ⟨divisorArena⟩
  objectArena := .source ⟨divisorArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source divisorArena ⟨divisorFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ v => @decide (PhysicalCommonPeriod v.1 v.2) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := none
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.CommonPeriodAxisLift
