import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
import Reg.Support.SingleDependentReadout
import Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe

/-! Source-bound width, signed profile and cap-height observations. -/

namespace Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile

open LeanInformationAudit
open _root_.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped Pointwise BigOperators

open _root_.D5.S3.Arith.NumericalSemigroups.Buchweitz
noncomputable section

private abbrev Indicators := ℕ → Bool

private abbrev IndexedSignature : Signature :=
  signature (Σ _ : ℕ, ℕ) (fun _ => Indicators) (fun _ => ℤ)

private theorem widths_depend :
    W 2 (fun _ => false) 2 ≠ W 2 (fun _ => true) 2 := by
  decide

namespace Width

abbrev readoutSignature : Signature :=
  IndexedSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p T => W p.1 T p.2) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => -1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {N n : ℕ} (T : ℕ → Bool), (2 ≤ n) →
    0 ≤ O.readout () ⟨N, n⟩ T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (N := 2) (n := 2) (fun _ => false) (by decide)
  change (0 : ℤ) ≤ -1 at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨2, 2⟩, fun _ => false, fun _ => true, widths_depend⟩

def evidence : Registration arena (type_of% @W_nonneg) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@W_nonneg, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@W_nonneg) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.Width.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.Width.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p T => W p.1 T p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Width

namespace Budget

abbrev readoutSignature : Signature :=
  signature ℕ (fun _ => Indicators) (fun _ => ℤ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ N T => W N T 2) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ N _ => slope N) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {N : ℕ} (T : ℕ → Bool), (2 ≤ N) →
    2 ≤ slope N - 2 * (O.readout () N T + 3)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (N := 2) (fun _ => false) (by decide)
  change (2 : ℤ) ≤ slope 2 - 2 * (slope 2 + 3) at impossible
  have : 0 ≤ slope 2 := by decide
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨2, fun _ => false, fun _ => true, widths_depend⟩

def evidence : Registration arena (type_of% @depthTwoBudget) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@depthTwoBudget, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthTwoBudget) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.Budget.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.Budget.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ N T => W N T 2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Budget

namespace Tail

abbrev readoutSignature : Signature :=
  IndexedSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p T => beta p.1 T p.2) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {N n : ℕ} (T : ℕ → Bool), (2 ≤ N) → (N < n) →
    O.readout () ⟨N, n⟩ T ≤ 0

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (N := 2) (n := 3) (fun _ => false) (by decide) (by decide)
  change (1 : ℤ) ≤ 0 at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨2, 2⟩, fun _ => false, fun _ => true, by
    change beta 2 (fun _ => false) 2 ≠ beta 2 (fun _ => true) 2
    decide⟩

def evidence : Registration arena (type_of% @beta_tail_nonpos) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@beta_tail_nonpos, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@beta_tail_nonpos) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.Tail.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.Tail.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p T => beta p.1 T p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Tail

namespace FiniteTarget

abbrev readoutSignature : Signature :=
  IndexedSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p T => beta p.1 T p.2) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {N : ℕ} (T : Finset ℕ), (2 ≤ N) →
    (∀ n ∈ T, 2 ≤ n ∧ n ≤ N) → ∀ n : ℕ,
    (2 ≤ n ∧ 0 < O.readout () ⟨N, n⟩ (fun j => decide (j ∈ T))) ↔ n ∈ T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := (h (N := 2) {2} (by decide) (by simp) 2).mpr (by simp)
  change (2 ≤ (2 : ℕ) ∧ (0 : ℤ) < 0) at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨2, 2⟩, fun _ => false, fun _ => true, by
    change beta 2 (fun _ => false) 2 ≠ beta 2 (fun _ => true) 2
    decide⟩

def evidence : Registration arena (type_of% @finite_target) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_target, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_target) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.FiniteTarget.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.FiniteTarget.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p T => beta p.1 T p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FiniteTarget

namespace CapHeight

abbrev readoutSignature : Signature :=
  signature (Σ _ : ℕ, Indicators) (fun p => Fin ((W p.1 p.2 2).toNat)) (fun _ => ℕ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p h => cap p.1 p.2 h) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (N : ℕ) (T : ℕ → Bool) (h : Fin ((W N T 2).toNat)),
    2 ≤ O.readout () ⟨N, T⟩ h ∧ cap N T h ≤ N

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := (h 2 (fun _ => false) ⟨0, by decide⟩).1
  change 2 ≤ (0 : ℕ) at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨⟨3, fun _ => false⟩, ⟨0, by decide⟩, ⟨900, by decide⟩, ?_⟩
  change cap 3 (fun _ => false) ⟨0, by decide⟩ ≠ cap 3 (fun _ => false) ⟨900, by decide⟩
  decide

def evidence : Registration arena (type_of% @cap_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@cap_bounds, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cap_bounds) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.CapHeight.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.CapHeight.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p h => cap p.1 p.2 h) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CapHeight

namespace FringeProfile

open _root_.Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Fringe.Cutoff (decision filter_eq)

abbrev readoutSignature : Signature :=
  IndexedSignature

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p T => H p.1 T p.2) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => -1) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ {N a : ℕ} (T : ℕ → Bool) (_hN : 2 ≤ N)
      (_ha : ((W N T 2).toNat + 1) * (2 * (2 * N - 1) + 1) ≤ a) (n : ℕ),
    ((@Finset.filter ℕ (fun x => x < (2 * N - 1 + 1) * a)
        (decision ((2 * N - 1 + 1) * a))
        (n • Fringe.fringe a (2 * N - 1) (2 * (2 * N - 1) + 1) (cap N T))).card : ℤ) =
      O.readout () ⟨N, n⟩ T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible := h (N := 2) (a := 1000) (fun _ => false) (by decide) (by decide) 0
  change (_ : ℤ) = -1 at impossible
  omega

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  exact ⟨⟨2, 2⟩, fun _ => false, fun _ => true, by
    change H 2 (fun _ => false) 2 ≠ H 2 (fun _ => true) 2
    decide⟩

private theorem source_equivalence : (type_of% @fringe_profile) ↔ arena.Law actual := by
  simp only [arena, actual, realize, filter_eq]

def evidence : Registration arena (type_of% @fringe_profile) where
  actual := actual
  bridge := source_equivalence
  variation := ⟨source_equivalence.mp @fringe_profile, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fringe_profile) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.FringeProfile.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile.FringeProfile.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ p T => H p.1 T p.2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FringeProfile

end
end Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Profile
