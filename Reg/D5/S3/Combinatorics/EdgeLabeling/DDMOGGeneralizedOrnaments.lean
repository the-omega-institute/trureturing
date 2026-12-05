import D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Audit the family of feasible internal arc counts, bounded attainment, and sharp four-high base order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace counts_classification

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℕ)
    (fun _ => Set ℕ × Set ℕ × (Bool → Set ℕ))

private def actual : Realization signature :=
  realize signature (fun _ _ p => (Counts p.1 p.2, BoundedCounts p.1 p.2, ZeroBaseOrders p.1 p.2))
    (fun e => nomatch e)

private def admits_full_attachment : Realization signature :=
  realize signature (fun _ _ p =>
    (Counts p.1 p.2, BoundedCounts p.1 p.2, fun edgeless =>
      if edgeless then ZeroBaseOrders p.1 p.2 true else insert p.1 (ZeroBaseOrders p.1 p.2 false)))
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let counts := R.readout () ()
    ∀ s k : ℕ, 0 < s →
      (k < 4 → (counts (s, k)).1 = ∅) ∧
      (s = 1 → 4 ≤ k → IsLeast (counts (s, k)).1 4 ∧ 4 ∈ (counts (s, k)).2.1) ∧
      (s = 2 → k = 4 → IsLeast (counts (s, k)).1 3 ∧ 3 ∈ (counts (s, k)).2.1) ∧
      (s = 2 → 5 ≤ k → IsLeast (counts (s, k)).1 2 ∧ 2 ∈ (counts (s, k)).2.1) ∧
      (3 ≤ s → 4 ≤ k → IsLeast (counts (s, k)).1 0 ∧ 0 ∈ (counts (s, k)).2.1) ∧
      (3 ≤ s → k = 4 → IsLeast ((counts (s, k)).2.2 false) (fourHighBaseOrder s) ∧
        fourHighBaseOrder s ∈ (counts (s, k)).2.2 true)

private theorem full_attachment_rejected : ¬ arena.Law admits_full_attachment := by
  intro h
  have hmin := ((h 5 4 (by decide)).2.2.2.2.2 (by decide) rfl).1
  have hmem : 5 ∈ insert 5 (ZeroBaseOrders 5 4 false) := Set.mem_insert _ _
  have hle : 6 ≤ 5 := hmin.2 hmem
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (1, 4), (1, 3), ?_⟩
  change (Counts 1 4, BoundedCounts 1 4, ZeroBaseOrders 1 4) ≠
    (Counts 1 3, BoundedCounts 1 3, ZeroBaseOrders 1 3)
  have h4 : IsLeast (Counts 1 4) 4 := ((counts_classification 1 4 (by decide)).2.1 rfl (by decide)).1
  have h3 : Counts 1 3 = ∅ := (counts_classification 1 3 (by decide)).1 (by decide)
  intro he
  have he' := congrArg Prod.fst he
  change Counts 1 4 = Counts 1 3 at he'
  rw [h3] at he'
  exact (he' ▸ h4.1 : 4 ∈ (∅ : Set ℕ))

def family : Registration arena (type_of% @counts_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨counts_classification, admits_full_attachment, full_attachment_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    admits_full_attachment full_attachment_rejected
  dependence := actual_dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@counts_classification) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.counts_classification.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments.counts_classification.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ p => (Counts p.1 p.2, BoundedCounts p.1 p.2, ZeroBaseOrders p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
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

end counts_classification

end Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
