import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount
import Reg.Support.SingleDependentReadout

/-! Source-bound cardinality readouts for observation slots and active blocks. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldtSamples (label)
open LeanInformationAudit
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

private abbrev slotSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset Slot) (fun _ => ℕ)

private def slotCard : Realization slotSignature :=
  realize slotSignature (fun _ _ s => s.card) (fun e => nomatch e)

namespace DyadicCount

def arena : Arena where
  signature := slotSignature
  Law R := ∀ J : ℕ,
    2 * R.readout () () (slotsThrough ((2 : ℝ) ^ (J + 1))) = J * (J + 3)

private def rejected : Realization slotSignature :=
  realize slotSignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hzero := h 0
  norm_num [rejected, realize] at hzero

def family : Registration arena (type_of% slotsThrough_dyadic_count) where
  actual := slotCard
  bridge := Iff.rfl
  variation := ⟨slotsThrough_dyadic_count, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law slotCard rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (∅ : Finset Slot), ({⟨0, 0⟩} : Finset Slot), ?_⟩
    change (∅ : Finset Slot).card ≠ ({⟨0, 0⟩} : Finset Slot).card
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    slotsThrough_dyadic_count (Realization slotSignature) Unit Unit where
  unitName := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount.slotsThrough_dyadic_count.audit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount.DyadicCount.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slotSignature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DyadicCount

namespace RealCutoff

def arena : Arena where
  signature := slotSignature
  Law R := ∀ X : ℝ,
    (∀ p : Slot, p ∈ slotsThrough X ↔ label (p.1 + 1) p.2 ≤ X) ∧
      (2 ≤ X → (R.readout () () (slotsThrough X) : ℝ) ≤ 2 * (Real.log X / Real.log 2) ^ 2)

private def rejected : Realization slotSignature :=
  realize slotSignature (fun _ _ _ => 3) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have htwo := (h 2).2 le_rfl
  norm_num [rejected, realize, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at htwo

def family : Registration arena (type_of% slotsThrough_spec) where
  actual := slotCard
  bridge := Iff.rfl
  variation := ⟨slotsThrough_spec, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law slotCard rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (∅ : Finset Slot), ({⟨0, 0⟩} : Finset Slot), ?_⟩
    change (∅ : Finset Slot).card ≠ ({⟨0, 0⟩} : Finset Slot).card
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    slotsThrough_spec (Realization slotSignature) Unit Unit where
  unitName := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount.slotsThrough_spec.audit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount.RealCutoff.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize slotSignature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RealCutoff

namespace BoxSupport

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ s => s.card) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := LocallyFinite logBox ∧
    ∀ u : ℝ,
      (∀ p : Slot, p ∈ boxSlots u ↔
        Real.log (label (p.1 + 1) p.2) ∈ Set.Icc (u - Real.log 2) u) ∧
      R.readout () () ((boxSlots u).image Sigma.fst) ≤ 2

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 3) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : ¬ 3 ≤ 2) (h.2 0).2

def family : Registration arena (type_of% box_support) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨box_support, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨(), (∅ : Finset ℕ), ({0} : Finset ℕ), ?_⟩
    change (∅ : Finset ℕ).card ≠ ({0} : Finset ℕ).card
    simp

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    box_support (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount.box_support.audit
  realizationName :=
    `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount.BoxSupport.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BoxSupport

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.SparseMangoldt.ObservationCount
