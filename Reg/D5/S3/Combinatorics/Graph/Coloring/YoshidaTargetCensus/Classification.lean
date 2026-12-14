import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.Classification
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe ordinary forcing as the positive host order varies over each graph. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus

open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus
open _root_.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

universe u

noncomputable section

private abbrev forcingSignature :=
  signature (Σ V : Type u, SimpleGraph V) (fun _ => Nat) (fun _ => Prop)

private def actual : Realization forcingSignature.{u} :=
  realize forcingSignature (fun _ p n => OrdinaryForces p.2 n) (fun e => nomatch e)

private def replaced : Realization forcingSignature.{u} :=
  realize forcingSignature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev witnessGraph : SimpleGraph (ULift.{u} (Fin (graph6Order "E?No"))) :=
  (graph6Graph "E?No").comap Equiv.ulift

private theorem witnessScope :
    witnessGraph.{u}.support = Set.univ ∧ Nat.card witnessGraph.{u}.edgeSet = 6 ∧
      5 < Fintype.card (ULift.{u} (Fin (graph6Order "E?No"))) :=
  (six_edge_target_census_iff witnessGraph).mpr
    ⟨"E?No", by decide, ⟨SimpleGraph.Iso.comap Equiv.ulift (graph6Graph "E?No")⟩⟩

private theorem dependence : ObservationalDependence forcingSignature.{u} actual := by
  intro _
  obtain ⟨hnone, hedges, hvertices⟩ := witnessScope.{u}
  obtain ⟨n, hordinary, _⟩ := ramsey_orders_agree witnessGraph hnone hedges hvertices
  refine ⟨⟨_, witnessGraph⟩, 0, n, ?_⟩
  intro h
  change OrdinaryForces witnessGraph 0 = OrdinaryForces witnessGraph n at h
  obtain ⟨_, ⟨copy⟩⟩ := (h.symm ▸ hordinary.1.2 : OrdinaryForces witnessGraph 0) ⊥
  have hcard := Fintype.card_le_of_injective _ copy.injective
  rw [Fintype.card_fin] at hcard
  omega

private abbrev agreementLaw (R : Realization forcingSignature.{u}) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    G.support = Set.univ → Nat.card G.edgeSet = 6 → 5 < Fintype.card V →
    ∃ n, IsLeast {m | 0 < m ∧ R.readout () ⟨V, G⟩ m} n ∧
      IsLeast {m | 0 < m ∧ TargetForces G m} n

private abbrev agreementArena : Arena := ⟨forcingSignature, agreementLaw⟩

private theorem agreement_rejected : ¬ agreementLaw replaced.{u} := by
  intro law
  obtain ⟨hnone, hedges, hvertices⟩ := witnessScope.{u}
  obtain ⟨_, ho, _⟩ := law witnessGraph hnone hedges hvertices
  exact ho.1.2

def agreementEvidence :
    Registration agreementArena.{u} (type_of% (@ramsey_orders_agree.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ramsey_orders_agree, replaced, agreement_rejected⟩
  sensitivity := sensitivity agreementLaw actual replaced agreement_rejected
  dependence := dependence

def agreementRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@ramsey_orders_agree.{u}) (Realization forcingSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.ramsey_orders_agree.informationUnit
  realizationName := ``agreementEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨agreementArena⟩
  objectArena := .source ⟨agreementArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source agreementArena ⟨agreementEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize forcingSignature (fun _ p n => OrdinaryForces p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.Classification
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev classificationLaw (R : Realization forcingSignature.{u}) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    G.support = Set.univ → Nat.card G.edgeSet = 6 → 5 < Fintype.card V →
    ∃! row : String × Nat, row ∈ thresholdTable ∧
      Nonempty (G ≃g graph6Graph row.1) ∧
      IsLeast {m | 0 < m ∧ R.readout () ⟨V, G⟩ m} row.2 ∧
      IsLeast {m | 0 < m ∧ TargetForces G m} row.2

private abbrev classificationArena : Arena := ⟨forcingSignature, classificationLaw⟩

private theorem classification_rejected : ¬ classificationLaw replaced.{u} := by
  intro law
  obtain ⟨hnone, hedges, hvertices⟩ := witnessScope.{u}
  obtain ⟨_, ⟨_, _, ho, _⟩, _⟩ := law witnessGraph hnone hedges hvertices
  exact ho.1.2

def classificationEvidence :
    Registration classificationArena.{u} (type_of% (@classify.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@classify, replaced, classification_rejected⟩
  sensitivity := sensitivity classificationLaw actual replaced classification_rejected
  dependence := dependence

def classificationRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@classify.{u}) (Realization forcingSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.classify.informationUnit
  realizationName := ``classificationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨classificationArena⟩
  objectArena := .source ⟨classificationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source classificationArena ⟨classificationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize forcingSignature (fun _ p n => OrdinaryForces p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus.Classification
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "fn", "arg", "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetCensus
