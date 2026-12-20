import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.NonBacktracking.Tricyclic.SmallOrders

namespace Reg.D5.S3.Combinatorics.NonBacktracking.Tricyclic.SmallOrders

open _root_.D5.S3.Combinatorics.NonBacktracking.Tricyclic
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 6) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ k => smallMaximum k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ k : Fin 6, r.readout () () k =
    (![133/12, 2741/210, 769/48, 302/15, 1151/50, 611/22] : Fin 6 → ℚ) k

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h 0
  change (0 : ℚ) = 133/12 at h0
  norm_num at h0

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), 0, 1, ?_⟩
  change smallMaximum 0 ≠ smallMaximum 1
  rw [smallMaximum_table, smallMaximum_table]
  decide +kernel

def family : Registration arena (type_of% (@smallMaximum_table)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨smallMaximum_table, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def tableRegistration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@smallMaximum_table) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.NonBacktracking.Tricyclic.smallMaximum_table.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.NonBacktracking.Tricyclic.SmallOrders.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ k => smallMaximum k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.NonBacktracking.Tricyclic.SmallOrders
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.NonBacktracking.Tricyclic.SmallOrders
