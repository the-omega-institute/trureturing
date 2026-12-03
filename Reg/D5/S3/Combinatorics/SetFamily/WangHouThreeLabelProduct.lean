import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct
import Reg.Support.SingleDependentReadout

/-! Source-bound observations of the sharp product value as the threshold varies. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SetFamily.WangHouThreeLabelSlices
open _root_.D5.S3.Combinatorics.SetFamily.WangHouThreeLabelBalancedSlices
open _root_.D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct
open _root_.Reg.Support.SingleDependentReadout

private abbrev productSignature : Signature :=
  signature ℕ (fun _ => ℕ) (fun _ => ℕ)

private def actual : Realization productSignature :=
  realize productSignature (fun _ k t => bestSize k (k - t) ^ 2) (fun e => nomatch e)

private def rejected : Realization productSignature :=
  realize productSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence productSignature actual := by
  rintro ⟨⟩
  exact ⟨1, 0, 1, by decide⟩

private theorem empty_multiset_family : IsKFamily 0 ({0} : Finset M) := by
  simp [IsKFamily]

private theorem zero_cross : CrossIntersects 0 ({0} : Finset M) {0} := by
  simp [CrossIntersects]

private abbrev productArena : Arena where
  signature := productSignature
  Law R := ∀ {k t : ℕ}, t ≤ k → ∀ {A B : Finset M},
    IsKFamily k A → IsKFamily k B → CrossIntersects t A B →
    A.card * B.card ≤ R.readout () k t ∧
      (A.card * B.card = bestSize k (k - t) ^ 2 ↔
        ∃ lo : Fin 3 → ℕ, (∑ i, lo i) ≤ k ∧
          (k - ∑ i, lo i = bestLevel k (k - t) ∨ k - ∑ i, lo i = otherBestLevel k (k - t)) ∧
          A = boxSlice k lo (fun i => lo i + (k - t)) ∧
          B = boxSlice k lo (fun i => lo i + (k - t)))

private theorem product_rejected : ¬ productArena.Law rejected := by
  intro h
  have hbound := (h (k := 0) (t := 0) le_rfl
    empty_multiset_family empty_multiset_family zero_cross).1
  change ({0} : Finset M).card * ({0} : Finset M).card ≤ 0 at hbound
  simp at hbound

def productSource : Registration productArena (type_of% @three_label_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_label_product, rejected, product_rejected⟩
  sensitivity := sensitivity _ _ _ product_rejected
  dependence := dependence

def productRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_label_product) (Realization productSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct.productUnit
  realizationName := ``productSource
  realizationSource := none
  generated := false
  arena := .source ⟨productArena⟩
  objectArena := .source ⟨productArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source productArena ⟨productSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productSignature
    (fun _ k t => bestSize k (k - t) ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

private abbrev maximumArena : Arena where
  signature := productSignature
  Law R := ∀ {k t : ℕ}, t ≤ k →
    IsGreatest {p : ℕ | ∃ A B : Finset M, IsKFamily k A ∧ IsKFamily k B ∧
      CrossIntersects t A B ∧ p = A.card * B.card} (R.readout () k t)

private theorem maximum_rejected : ¬ maximumArena.Law rejected := by
  intro h
  have hbound := (h (k := 0) (t := 0) le_rfl).2
    (show 1 ∈ {p : ℕ | ∃ A B : Finset M, IsKFamily 0 A ∧ IsKFamily 0 B ∧
      CrossIntersects 0 A B ∧ p = A.card * B.card} from
        ⟨{0}, {0}, empty_multiset_family, empty_multiset_family, zero_cross, by simp⟩)
  change 1 ≤ 0 at hbound
  exact Nat.not_succ_le_zero 0 hbound

def maximumSource : Registration maximumArena (type_of% @three_label_maximum) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@three_label_maximum, rejected, maximum_rejected⟩
  sensitivity := sensitivity _ _ _ maximum_rejected
  dependence := dependence

def maximumRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_label_maximum) (Realization productSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct.maximumUnit
  realizationName := ``maximumSource
  realizationSource := none
  generated := false
  arena := .source ⟨maximumArena⟩
  objectArena := .source ⟨maximumArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source maximumArena ⟨maximumSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize productSignature
    (fun _ k t => bestSize k (k - t) ^ 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.SetFamily.WangHouThreeLabelProduct
