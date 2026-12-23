import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
import Reg.Support.SingleDependentReadout

/-! Source-bound observations on the whole dependent fringe cap family. -/

namespace Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe

open LeanInformationAudit
open _root_.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped Pointwise BigOperators

noncomputable section

private abbrev Params := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

private abbrev readoutSignature : Signature :=
  signature Params (fun p => Fin p.2.2.2 → ℕ) (fun _ => Finset ℕ)

private theorem cap_dependence :
    fringe 30 5 11 (fun _ : Fin 1 => 2) ≠ fringe 30 5 11 (fun _ : Fin 1 => 3) := by
  decide

namespace Zero

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 p.2.2.1 cap) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ∅) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (a R b W : ℕ) (cap : Fin W → ℕ),
    0 ∈ O.readout () ⟨a, R, b, W⟩ cap

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Finset.notMem_empty 0 (h 0 0 0 0 (fun _ => 0))

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨30, 5, 11, 1⟩, fun _ => 2, fun _ => 3, cap_dependence⟩

def evidence : Registration arena (type_of% @zero_mem_fringe) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@zero_mem_fringe, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@zero_mem_fringe) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Zero.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Zero.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 p.2.2.1 cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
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

end Zero

namespace Cutoff

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 p.2.2.1 cap) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ p _ => {(p.2.1 + 1) * p.1}) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {a R b W x : ℕ} {cap : Fin W → ℕ},
    (hR : 2 ≤ R) → (hb : 2 * R < b) → (ha : (W + 1) * b ≤ a) →
    (hc : ∀ h, 2 ≤ cap h) → (hx : x ∈ O.readout () ⟨a, R, b, W⟩ cap) →
    x + 1 < (R + 1) * a

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (a := 30) (R := 5) (b := 11) (W := 1) (x := 180)
    (cap := fun _ => 2) (by decide) (by decide) (by decide) (fun _ => by decide)
    (by simp [rejected, realize])
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨30, 5, 11, 1⟩, fun _ => 2, fun _ => 3, cap_dependence⟩

def evidence : Registration arena (type_of% @fringe_point_lt_cutoff_sub_one) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fringe_point_lt_cutoff_sub_one, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fringe_point_lt_cutoff_sub_one) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Cutoff.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Cutoff.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 p.2.2.1 cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

/-- Recursive comparison for the strict cutoff decision used by both mirrors. -/
private def recursiveLE : ℕ → ℕ → Bool
  | .zero, _ => true
  | .succ _, .zero => false
  | .succ n, .succ m => recursiveLE n m

private theorem recursiveLE_eq (n m : ℕ) : recursiveLE n m = Nat.ble n m := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m => simpa only [recursiveLE, Nat.ble] using ih m

private theorem recursiveLE_lt (x cutoff : ℕ) :
    (recursiveLE x.succ cutoff).Reflects (x < cutoff) := by
  rw [recursiveLE_eq]
  exact @Decidable.reflects_decide (x < cutoff) (Nat.decLt x cutoff)

def decision (cutoff x : ℕ) : Decidable (x < cutoff) :=
  ⟨recursiveLE x.succ cutoff, recursiveLE_lt x cutoff⟩

theorem filter_eq (s : Finset ℕ) (cutoff : ℕ) :
    @Finset.filter ℕ (fun x => x < cutoff) (decision cutoff) s =
      s.filter (fun x => x < cutoff) := by
  apply Finset.ext
  intro x
  simp only [Finset.mem_filter]

end Cutoff

namespace Cardinality

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 p.2.2.1 cap) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ∅) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {a R b W : ℕ} (cap : Fin W → ℕ),
    (hR : 2 ≤ R) → (hb : 2 * R < b) → (ha : (W + 1) * b ≤ a) →
    (hc : ∀ h, 2 * cap h ≤ R + 1) → (hp : ∀ h, 2 ≤ cap h) →
    (O.readout () ⟨a, R, b, W⟩ cap).card = 4 + W

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (a := 30) (R := 5) (b := 11) (W := 1) (fun _ => 2)
    (by decide) (by decide) (by decide) (fun _ => by decide) (fun _ => by decide)
  change 0 = 5 at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨30, 5, 11, 1⟩, fun _ => 2, fun _ => 3, cap_dependence⟩

def evidence : Registration arena (type_of% @card_fringe) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_fringe, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_fringe) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Cardinality.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Cardinality.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 p.2.2.1 cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Cardinality

namespace Truncated

abbrev readoutSignature : Signature :=
  signature (Σ _ : ℕ, Σ _ : ℕ, ℕ) (fun p => Fin p.2.2 → ℕ) (fun _ => Finset ℕ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 (2 * p.2.1 + 1) cap) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ∅) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {a R W : ℕ} (cap : Fin W → ℕ),
    (ha : (W + 1) * (2 * R + 1) ≤ a) →
    (hc : ∀ h, 2 * cap h ≤ R + 1) → (hp : ∀ h, 2 ≤ cap h) → (n : ℕ) →
    (@Finset.filter ℕ (fun x => x < (R + 1) * a)
        (Cutoff.decision ((R + 1) * a)) (n • O.readout () ⟨a, R, W⟩ cap)).card =
      (min n R + 1) ^ 2 + ∑ h : Fin W, (min n (cap h)) ^ 2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (a := 30) (R := 5) (W := 1) (fun _ => 2)
    (by decide) (fun _ => by decide) (fun _ => by decide) 1
  simp [rejected, realize] at impossible

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨30, 5, 1⟩, fun _ => 2, fun _ => 3, cap_dependence⟩

private theorem source_equivalence : (type_of% @card_truncated_fringe) ↔ arena.Law actual := by
  simp only [arena, actual, realize, Cutoff.filter_eq]

def evidence : Registration arena (type_of% @card_truncated_fringe) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp @card_truncated_fringe, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_truncated_fringe) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Truncated.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Truncated.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p cap => fringe p.1 p.2.1 (2 * p.2.1 + 1) cap) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Truncated

end
end Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe
