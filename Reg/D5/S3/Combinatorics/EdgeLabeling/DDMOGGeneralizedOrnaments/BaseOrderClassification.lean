import D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.BaseOrderClassification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Audit the full family of unrestricted and edgeless base-order sets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.BaseOrderClassification

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace zero_base_orders_classification

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℕ)
    (fun _ => Bool → Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => ZeroBaseOrders p.1 p.2) (fun e => nomatch e)

private def admits_full_attachment : Realization signature :=
  realize signature (fun _ _ p edgeless =>
    if edgeless then ZeroBaseOrders p.1 p.2 true else insert p.1 (ZeroBaseOrders p.1 p.2 false))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let orders := R.readout () ()
    ∀ s k : ℕ, 3 ≤ s → 4 ≤ k →
      let least := if k ≤ 5 ∧ (s % 4 = 1 ∨ s % 4 = 2) then s + 1 else s
      (orders (s, k)) false = Set.Ici least ∧ (orders (s, k)) true = Set.Ici least

private theorem full_attachment_rejected : ¬ arena.Law admits_full_attachment := by
  intro h
  have he : insert 5 (ZeroBaseOrders 5 5 false) = Set.Ici 6 :=
    (h 5 5 (by decide) (by decide)).1
  have hm : 5 ∈ insert 5 (ZeroBaseOrders 5 5 false) := Set.mem_insert _ _
  rw [he] at hm
  exact (by decide : ¬ 6 ≤ 5) hm

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (5, 5), (5, 6), ?_⟩
  change ZeroBaseOrders 5 5 ≠ ZeroBaseOrders 5 6
  have h5 : ZeroBaseOrders 5 5 true = Set.Ici 6 :=
    (zero_base_orders_classification 5 5 (by decide) (by decide)).2
  have h6 : ZeroBaseOrders 5 6 true = Set.Ici 5 :=
    (zero_base_orders_classification 5 6 (by decide) (by decide)).2
  intro he
  have he' := congrFun he true
  rw [h5, h6] at he'
  exact (by decide : ¬ 6 ≤ 5) (he'.symm ▸ (show 5 ∈ Set.Ici (5 : ℕ) from le_rfl))

def family : Registration arena (type_of% @zero_base_orders_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨zero_base_orders_classification, admits_full_attachment, full_attachment_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    admits_full_attachment full_attachment_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_base_orders_classification) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.zero_base_orders_classification.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.BaseOrderClassification.zero_base_orders_classification.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ p => ZeroBaseOrders p.1 p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.BaseOrderClassification
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end zero_base_orders_classification

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.BaseOrderClassification
