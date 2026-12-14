import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe whether each host order forces a monochromatic copy or a target chain. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open YoshidaTargetRamsey

private abbrev G := YoshidaTargetCensus.graph6Graph "H_?@_OD"

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Prop)

private def ordinary : Realization signature :=
  realize signature (fun _ _ n => OrdinaryForces G n) (fun e => nomatch e)

private def chain : Realization signature :=
  realize signature (fun _ _ n => TargetForces G n) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev exactArena : Arena where
  signature := signature
  Law R :=
    IsLeast {n : Nat | 0 < n ∧ R.readout () () n} 12 ∧
      IsLeast {n : Nat | 0 < n ∧ TargetForces G n} 12

private theorem exactRejected : ¬ exactArena.Law rejected :=
  fun law => law.1.1.2

private theorem below : ¬ OrdinaryForces G 11 := by
  intro h
  have bound : 12 ≤ 11 := exact.1.2 (show 0 < 11 ∧ OrdinaryForces G 11 from ⟨by decide, h⟩)
  omega

private theorem ordinaryDependence : ObservationalDependence signature ordinary := by
  intro _
  refine ⟨(), 11, 12, ?_⟩
  intro h
  change OrdinaryForces G 11 = OrdinaryForces G 12 at h
  exact below (h.symm ▸ (forces_of_le (Nat.le_refl 12)).ordinary)

noncomputable def exactEvidence : Registration exactArena (type_of% (@exact)) where
  actual := ordinary
  bridge := Iff.rfl
  variation := ⟨exact, rejected, exactRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    exactArena.Law ordinary rejected exactRejected
  dependence := ordinaryDependence

noncomputable def exactRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exact) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.exact.informationUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.exactEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨exactArena⟩
  objectArena := .source ⟨exactArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exactArena ⟨exactEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => OrdinaryForces G n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev forcingArena : Arena where
  signature := signature
  Law R := ∀ {n : Nat}, 12 ≤ n → R.readout () () n

private theorem forcingRejected : ¬ forcingArena.Law rejected :=
  fun law => law (Nat.le_refl 12)

private theorem chainDependence : ObservationalDependence signature chain := by
  intro _
  refine ⟨(), 11, 12, ?_⟩
  intro h
  change TargetForces G 11 = TargetForces G 12 at h
  exact below (h.symm ▸ forces_of_le (Nat.le_refl 12)).ordinary

noncomputable def forcingEvidence : Registration forcingArena (type_of% (@forces_of_le)) where
  actual := chain
  bridge := Iff.rfl
  variation := ⟨@forces_of_le, rejected, forcingRejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    forcingArena.Law chain rejected forcingRejected
  dependence := chainDependence

noncomputable def forcingRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@forces_of_le) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.forces_of_le.informationUnit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.forcingEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨forcingArena⟩
  objectArena := .source ⟨forcingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source forcingArena ⟨forcingEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => TargetForces G n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55
