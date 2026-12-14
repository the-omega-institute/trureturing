import D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the target graph's host order in the transport of exact Ramsey orders. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaEight

open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

universe u v

noncomputable section

private abbrev forcingSignature :=
  signature Unit (fun _ => Nat) (fun _ => Nat)

private def actual : Realization forcingSignature :=
  realize forcingSignature (fun _ _ n => n) (fun e => nomatch e)

private def replaced : Realization forcingSignature :=
  realize forcingSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev transportLaw (R : Realization forcingSignature) : Prop :=
  ∀ {V : Type u} {W : Type v} {order : Nat} {G : SimpleGraph V} {H : SimpleGraph W},
    G ≃g H →
    (IsLeast {n | 0 < n ∧ OrdinaryForces G n} order ∧
      IsLeast {n | 0 < n ∧ TargetForces G n} order) →
    IsLeast {n | 0 < n ∧ OrdinaryForces H (R.readout () () n)} order ∧
      IsLeast {n | 0 < n ∧ TargetForces H n} order

private abbrev transportArena : Arena := ⟨forcingSignature, transportLaw.{u,v}⟩

private theorem transport_rejected : ¬ transportLaw.{u,v} replaced := by
  intro law
  let sourceIso := (SimpleGraph.Iso.comap (Equiv.ulift.{u} : ULift.{u} (Fin 6) ≃ Fin 6)
    zCensus).symm
  let targetIso := (SimpleGraph.Iso.comap (Equiv.ulift.{v} : ULift.{v} (Fin 6) ≃ Fin 6)
    zCensus).symm
  have sourceLeast := exact_congr sourceIso elo_exact
  have targetLeast := (law (sourceIso.symm.trans targetIso) sourceLeast).1
  obtain ⟨_, ⟨copy⟩⟩ := targetLeast.1.2 ⊥
  exact Fin.elim0 (copy ⟨0⟩)

private theorem dependence : ObservationalDependence forcingSignature actual :=
  fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def transportEvidence :
    Registration transportArena.{u,v} (type_of% (@exact_congr.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exact_congr, replaced, transport_rejected⟩
  sensitivity := sensitivity transportLaw actual replaced transport_rejected
  dependence := dependence

def exactCongrRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@exact_congr.{u,v}) (Realization forcingSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaEight.exact_congr.informationUnit
  realizationName := ``transportEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨transportArena⟩
  objectArena := .source ⟨transportArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transportArena ⟨transportEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize forcingSignature (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "arg", "body", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaEight
