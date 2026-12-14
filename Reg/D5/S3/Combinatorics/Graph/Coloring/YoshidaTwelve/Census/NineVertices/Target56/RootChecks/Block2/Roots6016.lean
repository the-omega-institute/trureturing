import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.RootChecks.Block2.Roots6016
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Readouts

/-! Observe the chain witness predicate used throughout the extensions. -/

set_option linter.style.longLine.maxLineLength 155

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.RootChecks.Block2.Roots6016

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open YoshidaCycleProbe YoshidaEleven YoshidaSeven.ChainWitness

private abbrev signature := Readouts.witnessSignature
private abbrev actual := Readouts.witnessActual
private abbrev rejected := Readouts.witnessRejected

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (i : Nat), 6016 ≤ i → i < 6144 → AllExtensions (R.readout () ()) 8 (catalog8 i) 4

private theorem rejectedLaw : ¬ arena.Law rejected :=
  fun law => law 6016 (by decide) (by decide) 0 (by decide) 0 (by decide) 0 (by decide) 0 (by decide)

private theorem dependence : ObservationalDependence signature actual :=
  Readouts.witnessDependence
    (Roots6016.covered 6016 (by decide) (by decide) 0 (by decide) 0 (by decide) 0 (by decide) 0 (by decide))

noncomputable def coverageEvidence : _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily.Registration arena (type_of% (@Roots6016.covered)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@Roots6016.covered, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejectedLaw
  dependence := dependence

noncomputable def coverageRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Roots6016.covered) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots6016.covered.informationUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.RootChecks.Block2.Roots6016.coverageEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨coverageEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => HasWitness edges n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.RootChecks.Block2.Roots6016
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.RootChecks.Block2.Roots6016
