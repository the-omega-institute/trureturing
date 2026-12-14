import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Lower
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Upper
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The ordinary forcing predicate changes between eleven and twelve vertices. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Lower

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open YoshidaTargetRamsey

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Bool)

private noncomputable def actual : Realization signature :=
  realize signature
    (fun _ _ n => @decide (OrdinaryForces target n) (Classical.propDecidable _)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : Nat}, n ≤ 11 → ¬ R.readout () () n = true

private theorem rejectedLaw : ¬ arena.Law rejected :=
  fun law => law (Nat.le_refl 11) rfl

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 11, 12, ?_⟩
  have below : ¬ OrdinaryForces target 11 := lower_bound (Nat.le_refl 11)
  simp [actual, realize, below, forces_twelve.ordinary]

noncomputable def sourceRegistration : Registration arena (type_of% (@lower_bound)) where
  actual := actual
  bridge := by simp [arena, actual, realize]
  variation := ⟨by simpa [arena, actual, realize] using @lower_bound, rejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejectedLaw
  dependence := dependence

noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@lower_bound) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.lower_bound.informationUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Lower.sourceRegistration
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
    (fun _ _ n => @decide (OrdinaryForces target n) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Lower
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Lower
