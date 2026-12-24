import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Graph.Comparability.RoundedCuts

/-! Source-bound observation of the forward pointer scan. -/

namespace Reg.D5.S3.Combinatorics.Graph.Comparability.RoundedCuts

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Comparability.ForwardWindows
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout

namespace Seek

private abbrev sig : Signature :=
  signature (Σ _ : Nat, Nat) (fun _ => Nat → Bool) (fun _ => Nat × Nat)

private def actual : Realization sig :=
  realize sig (fun _ p test => seek test p.2 p.1) (fun e => nomatch e)

private def blind : Realization sig :=
  realize sig (fun _ p _ => seek (fun _ => false) p.2 p.1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ {test : Nat → Bool} {boundary pointer fuel : Nat},
    pointer ≤ boundary ∧ boundary ≤ pointer + fuel →
    (∀ j < boundary, test j ≠ true) →
    (boundary < pointer + fuel → test boundary = true) →
    R.readout () ⟨pointer, fuel⟩ test = (boundary, boundary - pointer + 1)

private theorem blind_fails : ¬ arena.Law blind := by
  intro law
  have h := law (test := fun _ => true) (boundary := 0) (pointer := 0) (fuel := 1)
    (by decide) (fun _ hj => (Nat.not_lt_zero _ hj).elim) (fun _ => rfl)
  change (1, 2) = ((0, 1) : Nat × Nat) at h
  exact (by decide : (1, 2) ≠ ((0, 1) : Nat × Nat)) h

def family : Registration arena (type_of% (@seek_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@seek_exact, blind, blind_fails⟩
  sensitivity := sensitivity arena.Law actual blind blind_fails
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨0, 1⟩, fun _ => true, fun _ => false, by decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@seek_exact) (Realization sig) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Comparability.ForwardWindows.seek_exact.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Comparability.RoundedCuts.Seek.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p test => seek test p.2 p.1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Comparability.RoundedCuts
    definition := none
    coordinates := #[2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Seek

end Reg.D5.S3.Combinatorics.Graph.Comparability.RoundedCuts
