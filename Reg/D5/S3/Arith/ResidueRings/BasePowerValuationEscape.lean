import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.ResidueRings.BasePowerValuationEscape
import Reg.Support.SingleDependentReadout

/-! Both readouts measure full ordered escape across the entire parameter family. -/

namespace Reg.D5.S3.Arith.ResidueRings.BasePowerValuationEscape
open _root_.D5.S3.Arith.ResidueRings.BasePowerValuationEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.ConceptDynamics.CIRPT
open Finset
set_option autoImplicit false
noncomputable section

namespace Tower

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature
    (fun _ b k =>
      (b ^ k - 1) * ((b - 1) * b ^ k - 2) / (b + 1)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature
    (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨2, 2, 0, ?_⟩
  cases i
  decide

abbrev lawArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ (b k : ℕ) [NeZero b],
    let C := valuationTower b k
    C.escapeNumerator C.fullIndexSet = R.readout () b k ∧
    (b + 1) * C.escapeNumerator C.fullIndexSet =
      (b ^ k - 1) * ((b - 1) * b ^ k - 2) ∧
    b + 1 ∣ (b ^ k - 1) * ((b - 1) * b ^ k - 2) ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔ b = 1 ∨ k = 0 ∨ (k = 1 ∧ b = 2)) ∧
    (∀ j < k, (univ.filter fun x : ZMod (b ^ k) =>
      b ^ j ∣ x.val ∧ ¬ b ^ (j + 1) ∣ x.val).card = (b - 1) * b ^ (k - 1 - j)) ∧
    (univ.filter fun x : ZMod (b ^ k) => x = 0).card = 1

private theorem rejected_law : ¬ lawArena.Law rejected := by
  intro h
  have hf := (h 2 2).1
  have ht := (valuation_tower_escape 2 2).1
  have contra := ht.symm.trans hf
  change 2 = (0 : ℕ) at contra
  exact absurd contra (by decide)

def source_registration : Registration lawArena (type_of% @valuation_tower_escape) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@valuation_tower_escape, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    lawArena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@valuation_tower_escape) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.ResidueRings.BasePowerValuationEscape.Tower.unit
  realizationName :=
    `Reg.D5.S3.Arith.ResidueRings.BasePowerValuationEscape.Tower.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena⟩
  objectArena := .source ⟨lawArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ b k =>
      (b ^ k - 1) * ((b - 1) * b ^ k - 2) / (b + 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ResidueRings.BasePowerValuationEscape
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Tower

namespace Joint

universe v

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature
    (fun _ p r =>
      (p.1 ^ r - 1) * p.1 ^ (p.2 - r) * (p.1 ^ (p.2 - r) - 1) +
        (p.1 ^ (p.2 - r) - 1) * ((p.1 - 1) * p.1 ^ (p.2 - r) - 2) / (p.1 + 1))
    (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature
    (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨⟨2, 2⟩, 0, 2, ?_⟩
  cases i
  decide

abbrev lawArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ (b k r : ℕ) [NeZero b] (_ : r ≤ k),
    let C := carryMixed b k r
    let V := fun m => (valuationTower b m).escapeNumerator (valuationTower b m).fullIndexSet
    C.escapeNumerator C.fullIndexSet = R.readout () ⟨b, k⟩ r ∧
    C.escapeNumerator (C.without true) = b ^ k * (b ^ (k - r) - 1) ∧
    C.escapeNumerator C.fullIndexSet =
      (b ^ r - 1) * b ^ (k - r) * (b ^ (k - r) - 1) + V (k - r) ∧
    (b + 1) * C.uniqueCaptureCount true = 2 * (b ^ (2 * (k - r)) - 1) ∧
    C.uniqueCaptureCount false = b ^ (2 * (k - r)) * V r ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔
      b = 1 ∨ r = k ∨ (k = r + 1 ∧ r = 0 ∧ b = 2)) ∧
    (CatalogIrredundant C ↔ 1 < b ∧ 0 < r ∧ r < k ∧ (1 < r ∨ 2 < b)) ∧
    ∀ B : PrimitiveBundle.{0, v} (ZMod (b ^ k)),
      ((C.escapePairs C.fullIndexSet).filter (fun z => B.agrees z.1 z.2)).card = 0 ↔
        (∀ x y : ZMod (b ^ k), x.val ≡ y.val [MOD b ^ r] → ¬ b ^ r ∣ x.val →
          B.agrees x y → x = y) ∧
        (∀ x y : ZMod (b ^ k), b ^ r ∣ x.val → b ^ r ∣ y.val →
          (∀ i, r < i → i ≤ k → (b ^ i ∣ x.val ↔ b ^ i ∣ y.val)) → B.agrees x y → x = y)

private theorem rejected_law : ¬ lawArena.{v}.Law rejected := by
  intro h
  have hf := (h 2 2 0 (by decide)).1
  have ht := (carry_valuation_tradeoff.{v} 2 2 0 (by decide)).1
  have contra := ht.symm.trans hf
  change 2 = (0 : ℕ) at contra
  exact absurd contra (by decide)

def source_registration : Registration lawArena.{v} (type_of% @carry_valuation_tradeoff.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@carry_valuation_tradeoff.{v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    lawArena.{v}.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@carry_valuation_tradeoff.{v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.ResidueRings.BasePowerValuationEscape.Joint.unit
  realizationName :=
    `Reg.D5.S3.Arith.ResidueRings.BasePowerValuationEscape.Joint.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena.{v}⟩
  objectArena := .source ⟨lawArena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena.{v} ⟨source_registration.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p r =>
      (p.1 ^ r - 1) * p.1 ^ (p.2 - r) * (p.1 ^ (p.2 - r) - 1) +
        (p.1 ^ (p.2 - r) - 1) * ((p.1 - 1) * p.1 ^ (p.2 - r) - 2) / (p.1 + 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ResidueRings.BasePowerValuationEscape
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Joint

end
end Reg.D5.S3.Arith.ResidueRings.BasePowerValuationEscape
