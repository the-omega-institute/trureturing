import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionUniqueness
import Reg.Support.SingleDependentReadout

/-! A source-bound observation of the completing pair. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CPECCBridge.Biplane

noncomputable section

namespace Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionUniqueness

namespace CompletionUnique

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Finset (Finset ℕ))
    (fun _ => Finset (Finset ℕ))

def actual : Realization signature :=
  realize signature (fun _ _ T => T) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ T, CompletesTwo exampleDesign exampleFour T → R.readout () () T = examplePair

private theorem pair_nonempty : examplePair ≠ ∅ := by simp [examplePair]

theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact pair_nonempty (h examplePair
    (example_completion.2.2.2 examplePair (Finset.mem_singleton_self _))).symm

theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), examplePair, ∅, pair_nonempty⟩

def source_registration : Registration arena
    (∀ T, CompletesTwo exampleDesign exampleFour T → T = examplePair)
    where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨example_completion_unique, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@example_completion_unique) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionUniqueness.CompletionUnique.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionUniqueness.CompletionUnique.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ P => P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionUniqueness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end CompletionUnique

end Reg.D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionUniqueness
