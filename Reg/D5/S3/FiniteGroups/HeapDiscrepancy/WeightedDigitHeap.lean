import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap

/-! Observe a cyclic summand in the triple comparison and the full score for a chosen switch. -/

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

namespace Pointwise

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ m : ℕ, Σ _ : ℕ → ℤ, Σ _ : ℤ, BitVec m → Bool)
    (fun p => LiftWord p.1)
    (fun _ => ℤ)

private def actual : Realization signature :=
  realize signature
    (fun _ p x => switchValue p.2.1 p.2.2.1 p.2.2.2 x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {m : ℕ} (a : ℕ → ℤ) (c : ℤ) (f : BitVec m → Bool) (x y z : LiftWord m),
    (L.readout () ⟨m, a, c, f⟩ x + switchValue a c f z ≡
      switchValue a c f y + switchValue a c f (liftHeap x y z) [ZMOD (2 : ℤ) ^ (m + 1)]) ↔
        switchAgrees (fun _ => 0) 0 f x y z

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let x : LiftWord 0 := (0, false)
  have z := @h 0 (fun _ => 0) 0 (fun _ => false) x x x
  exact (by decide : ¬ ((1 : ℤ) ≡ 0 [ZMOD 2])) (z.mpr (by decide))

def family : Registration arena (type_of% @switch_agrees_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@switch_agrees_iff, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    refine ⟨⟨0, fun _ => 0, 0, fun _ => false⟩, (0, false), (0, true), ?_⟩
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@switch_agrees_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap.Pointwise.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap.Pointwise.family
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
    (fun _ p x => switchValue p.2.1 p.2.2.1 p.2.2.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Pointwise

namespace Score

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Σ m : ℕ, Σ _ : ℕ → ℤ, Σ _ : ℤ, BitVec m → Bool)
    (fun p => Finset (LiftWord p.1 × LiftWord p.1 × LiftWord p.1))
    (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature
    (fun _ p sample => switchScore p.2.1 p.2.2.1 p.2.2.2 sample) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {m : ℕ} (a : ℕ → ℤ) (c : ℤ) (f : BitVec m → Bool)
    (sample : Finset (LiftWord m × LiftWord m × LiftWord m)),
    L.readout () ⟨m, a, c, f⟩ sample = switchScore (fun _ => 0) 0 f sample

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let x : LiftWord 0 := (0, false)
  have z := @h 0 (fun _ => 0) 0 (fun _ => false) {(x, x, x)}
  exact (by decide : ¬ (0 = switchScore (fun _ => 0) 0 (fun _ => false) {(x, x, x)})) z

def family : Registration arena (type_of% @switchScore_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@switchScore_eq, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    rintro ⟨⟩
    let x : LiftWord 0 := (0, false)
    refine ⟨⟨0, fun _ => 0, 0, fun _ => false⟩, ∅, {(x, x, x)}, ?_⟩
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@switchScore_eq) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap.Score.unit
  realizationName :=
    `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap.Score.family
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
    (fun _ p sample => switchScore p.2.1 p.2.2.1 p.2.2.2 sample) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Score

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap
