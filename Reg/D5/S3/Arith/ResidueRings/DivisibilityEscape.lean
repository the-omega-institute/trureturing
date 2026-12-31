import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.ResidueRings.DivisibilityEscape
import Reg.Support.SingleDependentReadout

/-! Variation of the support collision count and the residue-only collision count. -/

namespace Reg.D5.S3.Arith.ResidueRings.DivisibilityEscape
open _root_.D5.S3.Arith.ResidueRings.DivisibilityEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.ConceptDynamics.CIRPT
open Finset
set_option autoImplicit false
noncomputable section

namespace Window

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ S => (∏ p ∈ S, ((p - 1) ^ 2 + 1)) - (∏ p ∈ S, p)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨(), ∅, {3}, ?_⟩
  change (0 : ℕ) ≠ 2
  decide

abbrev lawArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ (S : Finset ℕ) [NeZero (∏ p ∈ S, p)]
    (_ : (S : Set ℕ).Pairwise Nat.Coprime),
    let C := window S
    C.escapeNumerator C.fullIndexSet = R.readout () () S ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔ ∀ p ∈ S, p ≤ 2) ∧
    ∀ D ⊆ S, (univ.filter fun x : ZMod (∏ i ∈ S, i) =>
      S.filter (fun p => ¬ p ∣ x.val) = D).card = ∏ p ∈ D, (p - 1)

private theorem rejected_law : ¬ lawArena.Law rejected := by
  intro h
  let _ : NeZero (∏ p ∈ (∅ : Finset ℕ), p) := ⟨by simp⟩
  have hf := (h ∅ (by simp)).1
  have ht := (window_escape ∅ (by simp)).1
  have contra := ht.symm.trans hf
  change 0 = (1 : ℕ) at contra
  exact absurd contra (by decide)

def source_registration : Registration lawArena (type_of% @window_escape) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@window_escape, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    lawArena.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@window_escape) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.ResidueRings.DivisibilityEscape.Window.unit
  realizationName :=
    `Reg.D5.S3.Arith.ResidueRings.DivisibilityEscape.Window.source_registration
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
    (fun _ _ S => (∏ p ∈ S, ((p - 1) ^ 2 + 1)) - (∏ p ∈ S, p)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ResidueRings.DivisibilityEscape
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Window

namespace Refinement

universe v

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p q => q * p * (p - 1)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨2, 1, 3, ?_⟩
  change (2 : ℕ) ≠ 6
  decide

abbrev lawArena : DependentFamily.Arena where
  signature := signature
  Law R := ∀ {p q : ℕ} [NeZero p] [NeZero q] (h : p.Coprime q),
    let C := mixed p q
    C.escapeNumerator (C.without true) = R.readout () p q ∧
    C.escapeNumerator C.fullIndexSet = q * (p - 1) * (p - 2) ∧
    C.escapeRate C.fullIndexSet =
      ((q * (p - 1) * (p - 2) : ℕ) : ℚ) / ((p * q * (p * q - 1) : ℕ) : ℚ) ∧
    (C.escapeNumerator C.fullIndexSet = 0 ↔ p ≤ 2) ∧
    C.uniqueCaptureCount true = 2 * q * (p - 1) ∧
    C.uniqueCaptureCount false = q * (q - 1) * ((p - 1) ^ 2 + 1) ∧
    (CatalogIrredundant C ↔ 1 < p ∧ 1 < q) ∧
    ∀ B : PrimitiveBundle.{0, v} (ZMod (p * q)),
      ((C.escapePairs C.fullIndexSet).filter (fun z => B.agrees z.1 z.2)).card = 0 ↔
        ∀ (r : ZMod q) (a b : ZMod p), a ≠ 0 → b ≠ 0 →
          B.agrees ((ZMod.chineseRemainder h).symm (a, r))
            ((ZMod.chineseRemainder h).symm (b, r)) → a = b

private theorem rejected_law : ¬ lawArena.{v}.Law rejected := by
  intro h
  have hf := (h (p := 2) (q := 1) (by decide)).1
  have ht := (residue_refinement.{v} (p := 2) (q := 1) (by decide)).1
  have contra := ht.symm.trans hf
  change 1 * 2 * (2 - 1) = (0 : ℕ) at contra
  exact absurd contra (by decide)

def source_registration : Registration lawArena.{v} (type_of% @residue_refinement.{v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@residue_refinement.{v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    lawArena.{v}.Law actual rejected rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@residue_refinement.{v}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.ResidueRings.DivisibilityEscape.Refinement.unit
  realizationName :=
    `Reg.D5.S3.Arith.ResidueRings.DivisibilityEscape.Refinement.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨lawArena.{v}⟩
  objectArena := .source ⟨lawArena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source lawArena.{v} ⟨source_registration.{v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p q => q * p * (p - 1))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.ResidueRings.DivisibilityEscape
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Refinement

end
end Reg.D5.S3.Arith.ResidueRings.DivisibilityEscape
