import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization
import Reg.Support.SingleDependentReadout

/-! Source-bound positive support on the full gapset state space. -/

namespace Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization

open LeanInformationAudit
open _root_.D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.SingleDependentReadout (signature sensitivity)
open scoped Pointwise BigOperators

open _root_.D5.S3.Arith.NumericalSemigroups.Buchweitz
noncomputable section

namespace Support

abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Finset ℕ) (fun _ => Set ℕ)

def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ G => GapsetTransfer.buchweitzSet G) (fun a => nomatch a)

private def rejected : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => ∅) (fun a => nomatch a)

abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (T : Set ℕ) (_hfinite : T.Finite) (_hT : T ⊆ Set.Ici 2) (B : ℕ),
    ∃ (S : AddSubmonoid ℕ) (G : Finset ℕ) (m c : ℕ),
      (G : Set ℕ) = (S : Set ℕ)ᶜ ∧
      IsLeast {x : ℕ | 0 < x ∧ x ∈ S} m ∧
      IsLeast {x : ℕ | ∀ y, x ≤ y → y ∈ S} c ∧
      (c + m - 1) / m = 2 ∧ B < c ∧
      O.readout () () G = T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hT : ({2} : Set ℕ) ⊆ Set.Ici 2 := by simp
  obtain ⟨_, _, _, _, _, _, _, _, _, hsupport⟩ :=
    h {2} (Set.finite_singleton 2) hT 0
  have hm : (2 : ℕ) ∈ ({2} : Set ℕ) := by simp
  rw [← hsupport] at hm
  exact hm

private theorem dependence : ObservationalDependence readoutSignature actual := by
  intro _
  refine ⟨(), ∅, {1, 2, 3}, ?_⟩
  change GapsetTransfer.buchweitzSet ∅ ≠ GapsetTransfer.buchweitzSet {1, 2, 3}
  intro h
  have hm : (2 : ℕ) ∈ GapsetTransfer.buchweitzSet ∅ := by
    change 2 ≤ (2 : ℕ) ∧ 0 < GapsetTransfer.beta ∅ 2
    decide
  have hn : (2 : ℕ) ∉ GapsetTransfer.buchweitzSet {1, 2, 3} := by
    change ¬ (2 ≤ (2 : ℕ) ∧ 0 < GapsetTransfer.beta {1, 2, 3} 2)
    decide
  exact hn (h ▸ hm)

def evidence : Registration arena (type_of% @exists_gapset_with_buchweitz_set) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_gapset_with_buchweitz_set, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_gapset_with_buchweitz_set) (Realization readoutSignature) Unit Unit where
  unitName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization.Support.__information_unit
  realizationName := `Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization.Support.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ G => GapsetTransfer.buchweitzSet G) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Support

end
end Reg.D5.S3.Arith.NumericalSemigroups.Buchweitz.Realization
