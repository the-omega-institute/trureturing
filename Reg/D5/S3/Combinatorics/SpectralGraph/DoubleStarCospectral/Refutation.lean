import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral.Refutation

/-! Source-bound audit of the finite divisor certificate. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral
open LeanInformationAudit

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Fin 6
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ i => smallDiv i) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (a : ℕ), a ≤ 40 → a ∣ 136 →
    ∃ i : Fin 6, r.readout () () i = a

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨i, hi⟩ := h 1 (by decide) (by decide)
  change (0 : ℕ) = 1 at hi
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change smallDiv 0 ≠ smallDiv 1
  decide

def family : Registration arena (type_of% @smallDiv_complete) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨smallDiv_complete, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejected_law⟩
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@smallDiv_complete) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral.smallDiv_complete.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => smallDiv i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral.Refutation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.SpectralGraph.DoubleStarCospectral
