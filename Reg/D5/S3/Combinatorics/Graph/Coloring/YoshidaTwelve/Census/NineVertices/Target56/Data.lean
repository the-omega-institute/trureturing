import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the first endpoint of each witness edge. -/

set_option linter.style.longLine.maxLineLength 155

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 6) (fun _ => Fin 9)

private def actual : Realization signature :=
  realize signature (fun _ _ i => (edges i).1) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ i => (edges i).2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ i, R.readout () () i ≠ (edges i).2

private theorem rejectedLaw : ¬ arena.Law rejected :=
  fun law => law 0 rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 0, 1, by decide⟩

noncomputable def Evidence : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration arena (type_of% (@edges_ne)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@edges_ne, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

noncomputable def Registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@edges_ne) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.edges_ne.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data.Evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨Evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ i => (edges i).1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Data
