import D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit of the greatest K₅-free interval-coloring span at odd order. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd

open _root_.IntervalColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

private abbrev targetSignature : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def targetActual : Realization targetSignature :=
  realize targetSignature (fun _ _ n => (3 * n - 5) / 2) (fun e => nomatch e)

private def targetIntervention : Realization targetSignature :=
  realize targetSignature (fun _ _ _ => 3) (fun e => nomatch e)

private abbrev greatestArena : Arena where
  signature := targetSignature
  Law R := ∀ {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n),
    IsGreatest {w | ∃ G : Coloring n w, G.toSimpleGraph.CliqueFree 5} (R.readout () () n)

private theorem intervention_fails : ¬ greatestArena.Law targetIntervention := by
  intro h
  have hodd : Odd (3 : ℕ) := ⟨1, by decide⟩
  have actualGreatest := isGreatest_cliqueFree_of_odd (n := 3) (by decide) hodd
  have intervenedGreatest := @h 3 (by decide) hodd
  have hbound : (3 : ℕ) ≤ 2 := actualGreatest.2 intervenedGreatest.1
  exact (by decide : ¬ (3 : ℕ) ≤ 2) hbound

def greatestEvidence :
    Registration greatestArena (type_of% @IntervalColoring.isGreatest_cliqueFree_of_odd) where
  actual := targetActual
  bridge := Iff.rfl
  variation := ⟨@IntervalColoring.isGreatest_cliqueFree_of_odd, targetIntervention,
    intervention_fails⟩
  sensitivity := sensitivity greatestArena.Law targetActual targetIntervention intervention_fails
  dependence := by
    intro i
    refine ⟨(), 3, 5, ?_⟩
    change (2 : ℕ) ≠ 5
    decide

def isGreatest_cliqueFree_of_oddBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IntervalColoring.isGreatest_cliqueFree_of_odd) (Realization targetSignature) Unit Unit where
  unitName := `IntervalColoring.isGreatest_cliqueFree_of_odd.__information_unit
  realizationName := ``greatestEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨greatestArena⟩
  objectArena := .source ⟨greatestArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source greatestArena ⟨greatestEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize targetSignature (fun _ _ n => (3 * n - 5) / 2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev prependK4Signature : Signature :=
  signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def prependK4Actual : Realization prependK4Signature :=
  realize prependK4Signature (fun _ _ k => k) (fun e => nomatch e)

private def prependK4Intervention : Realization prependK4Signature :=
  realize prependK4Signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev prependK4Arena : Arena where
  signature := prependK4Signature
  Law R := ∀ {n span k : ℕ} (G : Coloring n span) (u v : Vertex n)
    (he : (u, v) ∈ G.edges) (hc : G.color (u, v) = 1)
    (hk : 5 ≤ k) (hG : G.toSimpleGraph.CliqueFree k),
    (G.prependK4 u v he hc).toSimpleGraph.CliqueFree (R.readout () () k)

private theorem prependK4_intervention_fails : ¬ prependK4Arena.Law prependK4Intervention := by
  intro h
  let G : Coloring 2 1 :=
    ((certificate_sound (n := 2) (span := 1) (count := 1)
      [⟨0, 1, 1⟩] [1, 1] (by decide)).toColoring).val
  obtain ⟨⟨u, v⟩, he, hc⟩ := G.covers 1 (by decide) (by decide)
  have hG : G.toSimpleGraph.CliqueFree 5 :=
    SimpleGraph.cliqueFree_of_card_lt (by simp [Vertex])
  have hfree : (G.prependK4 u v he hc).toSimpleGraph.CliqueFree 1 :=
    @h 2 1 5 G u v he hc (by decide) hG
  have hsingleton :
      (G.prependK4 u v he hc).toSimpleGraph.IsNClique 1 {(0 : Vertex 4)} := by
    simp only [SimpleGraph.isNClique_singleton]
  exact hsingleton.not_cliqueFree hfree

def prependK4Evidence :
    Registration prependK4Arena (type_of% @IntervalColoring.prependK4_cliqueFree) where
  actual := prependK4Actual
  bridge := Iff.rfl
  variation := ⟨@IntervalColoring.prependK4_cliqueFree, prependK4Intervention,
    prependK4_intervention_fails⟩
  sensitivity :=
    sensitivity prependK4Arena.Law prependK4Actual prependK4Intervention
      prependK4_intervention_fails
  dependence := by
    intro i
    refine ⟨(), 5, 7, ?_⟩
    change (5 : ℕ) ≠ 7
    decide

def prependK4_cliqueFreeBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@IntervalColoring.prependK4_cliqueFree) (Realization prependK4Signature) Unit Unit where
  unitName := `IntervalColoring.prependK4_cliqueFree.__information_unit
  realizationName := ``prependK4Evidence
  realizationSource := none
  generated := false
  arena := .source ⟨prependK4Arena⟩
  objectArena := .source ⟨prependK4Arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source prependK4Arena ⟨prependK4Evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize prependK4Signature (fun _ _ k => k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring.CliqueFreeFourOdd
