import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpOnset
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The physical step-120 law changes truth value across the cutoff. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpOnset

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpOnset

set_option autoImplicit false

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => Bool)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ c => @decide (PhysicalStep120From c) (Classical.propDecidable _))
    (fun e => nomatch e)

private def constantFalse : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ c, R.readout () () c = true ↔ 6 ≤ c

private theorem constant_rejected : ¬ arena.Law constantFalse := by
  intro law
  exact Bool.noConfusion ((law 6).mpr le_rfl)

private theorem bridge : (type_of% @physical_step120_from_iff) ↔ arena.Law actual := by
  unfold arena actual realize
  change (∀ c, PhysicalStep120From c ↔ 6 ≤ c) ↔
    (∀ c, @decide (PhysicalStep120From c) (Classical.propDecidable _) = true ↔ 6 ≤ c)
  simp only [decide_eq_true_eq]

private theorem dependence : ObservationalDependence signature actual := by
  classical
  intro role
  refine ⟨(), 5, 6, ?_⟩
  change @decide (PhysicalStep120From 5) (Classical.propDecidable _) ≠
    @decide (PhysicalStep120From 6) (Classical.propDecidable _)
  have before : ¬ PhysicalStep120From 5 := fun h => by
    have impossible := (physical_step120_from_iff 5).mp h
    omega
  have onward : PhysicalStep120From 6 := (physical_step120_from_iff 6).mpr le_rfl
  rw [decide_eq_false before, decide_eq_true onward]
  decide

noncomputable def cutoffFamily : Registration arena (type_of% @physical_step120_from_iff) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp physical_step120_from_iff, constantFalse, constant_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ constant_rejected
  dependence := dependence

noncomputable def cutoffAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_step120_from_iff) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``physical_step120_from_iff "__information_unit"
  realizationName := ``cutoffFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨cutoffFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ c => @decide (PhysicalStep120From c) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpOnset
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpOnset
