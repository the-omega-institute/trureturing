import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement

/-! Read the actual heap agreement count at a pair of adjacent lifts, at the end of a finite
prefix, and on the ordinary binary digits. -/

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

namespace Adjacent

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun m => BitVec (m + 2) → BitVec (m + 2))
    (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ R => agreementCount R) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 47) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {m : ℕ} {q : BitVec m → BitVec m}
    {Q : BitVec (m + 1) → BitVec (m + 1)} {R : BitVec (m + 2) → BitVec (m + 2)}
    (_ : Compatible q Q) (_ : Compatible Q R) (_ : SeparatesFibers Q) (_ : SeparatesFibers R),
    L.readout () m R ∈ Set.Icc
      (2 * agreementCount Q + 32 * (2 * (2 ^ m) ^ 2 - 2 ^ m)) (6 * agreementCount Q)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have sep (m : ℕ) : SeparatesFibers (id : BitVec (m + 1) → BitVec (m + 1)) := by
    intro x e
    simpa using congrArg BitVec.msb e
  have z := (@h 0 id id id (fun _ => rfl) (fun _ => rfl) (sep 0) (sep 1)).1
  change 2 * agreementCount (id : BitVec 1 → BitVec 1) + 32 * (2 * (2 ^ 0) ^ 2 - 2 ^ 0) ≤ 47 at z
  rw [agreementCount_digits 0] at z
  norm_num at z

def family : Registration arena (type_of% @agreementCount_succ_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@agreementCount_succ_bounds, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨0, id, fun _ => 0, ?_⟩
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@agreementCount_succ_bounds) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement.Adjacent.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement.Adjacent.family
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
    (fun _ _ R => agreementCount R) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Adjacent

namespace FinitePrefix

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun m => (j : ℕ) → j ≤ m + 1 → BitVec j → BitVec j)
    (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ m q => agreementCount (q (m + 1) le_rfl)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ m _ => 8 * 6 ^ m + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ (m : ℕ) (q : (j : ℕ) → j ≤ m + 1 → BitVec j → BitVec j)
    (_ : ∀ h : 2 ≤ m + 1, q 2 h 0 ≠ q 2 h 2 ∨ q 2 h 1 ≠ q 2 h 3)
    (_ : ∀ j (hj : j + 1 ≤ m + 1), 2 ≤ j →
      Compatible (q j (by omega)) (q (j + 1) hj) ∧ SeparatesFibers (q (j + 1) hj)),
    L.readout () m q ≤ 8 * 6 ^ m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have z := h 0 (fun _ _ => id) (by intro h; omega) (by intro j hj hpos; omega)
  change 8 * 6 ^ 0 + 1 ≤ 8 * 6 ^ 0 at z
  norm_num at z

def family : Registration arena (type_of% @agreementCount_prefix_le) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@agreementCount_prefix_le, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨1, fun _ _ => id, fun _ _ _ => 0, ?_⟩
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@agreementCount_prefix_le) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement.FinitePrefix.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement.FinitePrefix.family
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
    (fun _ m q => agreementCount (q (m + 1) le_rfl)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FinitePrefix

namespace Digits

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ _ m => agreementCount (id : BitVec (m + 1) → BitVec (m + 1))) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ m : ℕ, L.readout () () m = 8 * 6 ^ m

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have z := h 0
  change 0 = 8 * 6 ^ 0 at z
  norm_num at z

def family : Registration arena (type_of% @agreementCount_digits) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@agreementCount_digits, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨(), 0, 1, ?_⟩
    change agreementCount (id : BitVec (0 + 1) → BitVec (0 + 1)) ≠
      agreementCount (id : BitVec (1 + 1) → BitVec (1 + 1))
    rw [agreementCount_digits 0, agreementCount_digits 1]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@agreementCount_digits) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement.Digits.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement.Digits.family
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
    (fun _ _ m => agreementCount (id : BitVec (m + 1) → BitVec (m + 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Digits

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.BinaryTowerHeapAgreement
