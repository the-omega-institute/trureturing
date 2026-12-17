import D5.S1.Recurrence.DingThueMorse.MahlerOrder
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-!
The observation is the set of homogeneous orders of a formal series.
The zero series and the Thue–Morse-coupled Stern series have different order sets.
-/

namespace Reg.D5.S1.Recurrence.DingThueMorse.MahlerOrder

open _root_.D5.S1.Recurrence.DingThueMorse
open _root_.D5.S1.Recurrence.DingDualIndicator
  (HasHomogeneousMahlerOrder homogeneousMahlerOrders)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => PowerSeries ℚ) (fun _ => Set ℕ)

abbrev actual : Realization signature :=
  realize signature (fun _ _ f => homogeneousMahlerOrders f) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := IsLeast (R.readout () () thueMorseSeries) 4

private abbrev rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h.1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, thueMorseSeries, ?_⟩
  change homogeneousMahlerOrders 0 ≠ homogeneousMahlerOrders thueMorseSeries
  have h₀ : (0 : ℕ) ∈ homogeneousMahlerOrders 0 := by
    change HasHomogeneousMahlerOrder 0 0
    refine ⟨fun _ => 1, one_ne_zero, ?_⟩
    simp
  intro h
  rw [h] at h₀
  have hle : (4 : ℕ) ≤ 0 := ding_q5_thue_morse.2 h₀
  omega

def family : Registration arena (type_of% (@ding_q5_thue_morse)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨ding_q5_thue_morse, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@ding_q5_thue_morse) (Realization signature) Type Unit where
  unitName := `D5.S1.Recurrence.DingThueMorse.ding_q5_thue_morse.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.DingThueMorse.MahlerOrder.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ f => homogeneousMahlerOrders f)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.DingThueMorse.MahlerOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S1.Recurrence.DingThueMorse.MahlerOrder
