import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle
import Reg.Support.SingleDependentReadout

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Finset SimpleGraph
open scoped symmDiff

namespace Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle

noncomputable section

abbrev signature := Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ m => binaryMinDimension (cycleGraph m)) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

/-- Keep the entire interval assertion and vary the minimum dimension in its original scope. -/
abbrev arena : Arena where
  signature := signature
  Law r :=
    (∀ (m : ℕ), Odd m → ∀ X : Finset (ZMod m), X.Nonempty → (∃ j : ZMod m, j ∉ X) →
      ∃ i : ZMod m, ∃ l : ℕ, l ≤ m ∧
        (window i l ∆ X).card < min (window i l).card (m - (window i l).card)) ∧
    (∀ (m : ℕ), 3 ≤ m → Odd m → r.readout () () m = m - 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have contradiction : 0 = 3 - 1 := h.2 3 (by decide) ⟨1, rfl⟩
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro ⟨⟩
  refine ⟨(), 3, 5, ?_⟩
  change binaryMinDimension (cycleGraph 3) ≠ binaryMinDimension (cycleGraph 5)
  rw [result.2 3 (by decide) ⟨1, rfl⟩, result.2 5 (by decide) ⟨2, rfl⟩]
  decide

def sourceRegistration : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@result) (type_of% actual) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle.unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => binaryMinDimension (cycleGraph m)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaOddCycle
