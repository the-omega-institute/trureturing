import D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Audit the family of feasible internal arc counts by site count and ornament order. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.EdgeLabeling.DDMOGGeneralizedOrnaments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace counts_classification

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ × ℕ) (fun _ => Set ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ p => Counts p.1 p.2) (fun e => nomatch e)

private def empty : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R :=
    let counts := R.readout () ()
    ∀ s k : ℕ, 0 < s →
      (k < 4 → counts (s, k) = ∅) ∧
      (s = 1 → 4 ≤ k → IsLeast (counts (s, k)) 4) ∧
      (s = 2 → k = 4 → IsLeast (counts (s, k)) 3) ∧
      (s = 2 → 5 ≤ k → IsLeast (counts (s, k)) 2) ∧
      (3 ≤ s → 4 ≤ k → IsLeast (counts (s, k)) 0)

private theorem empty_rejected : ¬ arena.Law empty := by
  intro h
  have h4 : IsLeast (∅ : Set ℕ) 4 := (h 1 4 (by decide)).2.1 rfl (by decide)
  exact h4.1

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), (1, 4), (1, 3), ?_⟩
  change Counts 1 4 ≠ Counts 1 3
  have h4 : IsLeast (Counts 1 4) 4 := (counts_classification 1 4 (by decide)).2.1 rfl (by decide)
  have h3 : Counts 1 3 = ∅ := (counts_classification 1 3 (by decide)).1 (by decide)
  rw [h3]
  intro he
  exact (he ▸ h4.1 : 4 ∈ (∅ : Set ℕ))

def family : Registration arena (type_of% @counts_classification) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨counts_classification, empty, empty_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual empty
    empty_rejected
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
  readout := some (realize signature (fun _ _ p => Counts p.1 p.2) (fun e => nomatch e))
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
