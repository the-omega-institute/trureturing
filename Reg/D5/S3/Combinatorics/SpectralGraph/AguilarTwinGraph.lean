import D5.S3.Combinatorics.SpectralGraph.AguilarTwinGraph
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source binding for the twin-graph predicate in the all-orders existence law. -/

namespace Reg.D5.S3.Combinatorics.SpectralGraph.AguilarTwinGraph

open _root_.D5.S3.Combinatorics.SpectralGraph.Aguilar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun n => SimpleGraph (Fin n)) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature
    (fun _ n G => @decide (FiniteTwinGraph (n := n) G) (Classical.propDecidable _))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ) (_hn : 7 ≤ n), ∃ G : SimpleGraph (Fin n),
    R.readout () n G = true ∧ ∀ m : ℕ, TwinPairFamily G m → m ≤ (n - 1) / 2

private theorem bridge : (type_of% aguilar_twin_graph_exists) ↔ arena.Law actual := by
  simp [arena, actual, realize]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨G, hfalse, _⟩ := h 7 (by decide)
  exact Bool.noConfusion hfalse

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  obtain ⟨G, hG, _⟩ := aguilar_twin_graph_exists 7 (by decide)
  have hEmpty : ¬ FiniteTwinGraph (⊥ : SimpleGraph (Fin 7)) := by
    intro h
    obtain ⟨v, hv⟩ := h.1.preconnected.exists_adj_of_nontrivial (0 : Fin 7)
    exact hv
  refine ⟨7, G, ⊥, ?_⟩
  simp [actual, realize, hG, hEmpty]

def sourceRegistration : Registration arena (type_of% aguilar_twin_graph_exists) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp aguilar_twin_graph_exists, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      aguilar_twin_graph_exists (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SpectralGraph.AguilarTwinGraph.unit
  realizationName := `Reg.D5.S3.Combinatorics.SpectralGraph.AguilarTwinGraph.sourceRegistration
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
    (fun _ n G => @decide (FiniteTwinGraph (n := n) G) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SpectralGraph.AguilarTwinGraph
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.SpectralGraph.AguilarTwinGraph
