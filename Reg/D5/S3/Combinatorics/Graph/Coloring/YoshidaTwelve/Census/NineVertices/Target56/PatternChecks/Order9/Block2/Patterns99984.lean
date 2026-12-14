import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.PatternChecks.Order9.Block2.Patterns99984
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Readouts

/-! The readout checks the actual chain pattern at the supplied index. -/

set_option linter.style.longLine.maxLineLength 151

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.PatternChecks.Order9.Block2.Patterns99984

open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaEleven
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature := Readouts.patternSignature
private abbrev actual := Readouts.patternActual 9
private abbrev rejected := Readouts.patternRejected

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (i : Nat), 9984 ≤ i → i < 10087 → R.readout () () i = true

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have impossible : false = true := h 9984 (by decide) (by decide)
  cases impossible

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 4096 in
-- Reduce the packed table at the first unchecked index.
set_option maxHeartbeats 2000000 in
private theorem dependence : ObservationalDependence signature actual :=
  Readouts.patternDependence 9 9984 10087
    (Patterns99984.checked9984_10087 9984 (by decide) (by decide)) rfl

noncomputable def sourceRegistration : Registration arena (type_of% (@Patterns99984.checked9984_10087)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨Patterns99984.checked9984_10087, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Patterns99984.checked9984_10087) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns99984.checked9984_10087.informationUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.PatternChecks.Order9.Block2.Patterns99984.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ _ i => checkPatternAt edges 9 (table.read 9 i)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.PatternChecks.Order9.Block2.Patterns99984
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.PatternChecks.Order9.Block2.Patterns99984
