import D5.S3.Geometry.Lorentz.WardGraphMinimax
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.WardGraphMinimax
open LeanInformationAudit SimpleGraph
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax

noncomputable section

universe u

private abbrev Inputs := Σ V : Type u, Σ G : SimpleGraph V, Σ _ : ℕ, ℕ → G.edgeSet

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Inputs.{u}
    (fun p => p.2.1.edgeSet → ℝ) (fun _ => ℝ)

private def actual : Realization signature.{u} :=
  realize signature (fun _ p observed => walkEstimate p.2.2.1 p.2.2.2 observed)
    (fun a => nomatch a)

private def erased : Realization signature.{u} :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private def minimaxLaw (A : Realization signature.{u}) : Prop :=
  ∀ {V : Type u} (G : SimpleGraph V) [Finite V]
    (weight : Sym2 V → ℝ) (hn : ∀ e, 0 ≤ weight e)
    (hconn : G.Connected) (hnot : ¬G.IsBipartite) (root : V),
    let D := shortestDist G.bipartiteDoubleCover (coverWeight weight) (coverWeight_nonneg weight hn)
      (doubleCover_connected G hconn hnot root) (.inl root) (.inr root)
    (∃ (n : ℕ) (vertices : ℕ → V) (edges : ℕ → G.edgeSet),
      Odd n ∧ vertices 0 = root ∧ vertices n = root ∧
      (∀ i < n, Traverses (fun e => (edgeEndpoints G e).1) (fun e => (edgeEndpoints G e).2)
        (edges i) (vertices i) (vertices (i + 1))) ∧
      (∑ i ∈ Finset.range n, weight (edges i).val) = D ∧
      Guarantees (fun e => (edgeEndpoints G e).1) (fun e => (edgeEndpoints G e).2)
        (fun e => weight e.val) root (A.readout () ⟨V, G, n, edges⟩) D) ∧
    IsLeast {r : ℝ | ∃ estimate, Guarantees (fun e => (edgeEndpoints G e).1)
      (fun e => (edgeEndpoints G e).2) (fun e => weight e.val) root estimate r} D

private abbrev arena : Arena := ⟨signature.{u}, minimaxLaw.{u}⟩

private abbrev Test := ULift.{u} (Fin 3)

private def v0 : Test.{u} := ⟨0⟩
private def v1 : Test.{u} := ⟨1⟩
private def v2 : Test.{u} := ⟨2⟩

private abbrev triangle : SimpleGraph Test.{u} := ⊤

private theorem adj01 : triangle.Adj v0 v1 :=
  (top_adj _ _).mpr (by decide)

private theorem adj12 : triangle.Adj v1 v2 :=
  (top_adj _ _).mpr (by decide)

private theorem adj20 : triangle.Adj v2 v0 :=
  (top_adj _ _).mpr (by decide)

private theorem triangleConnected : triangle.{u}.Connected :=
  connected_top

private theorem triangleNonbipartite : ¬ triangle.{u}.IsBipartite := by
  rintro ⟨color⟩
  have h01 := Fin.val_ne_iff.mpr (color.valid adj01)
  have h12 := Fin.val_ne_iff.mpr (color.valid adj12)
  have h20 := Fin.val_ne_iff.mpr (color.valid adj20)
  omega

private noncomputable def triangleWeight (e : Sym2 Test.{u}) : ℝ := by
  classical
  exact if e = s(v0, v1) then 1 else if e = s(v1, v2) then 1 / 2 else 1 / 3

private theorem triangleWeight_nonneg (e : Sym2 Test.{u}) : 0 ≤ triangleWeight e := by
  unfold triangleWeight
  split
  · norm_num
  split <;> norm_num

private def triangleCrossing :
    triangle.{u}.bipartiteDoubleCover.Walk (.inl v0) (.inr v0) :=
  .cons (show triangle.bipartiteDoubleCover.Adj (.inl v0) (.inr v1) from adj01)
    (.cons (show triangle.bipartiteDoubleCover.Adj (.inr v1) (.inl v2) from adj12)
      (.cons (show triangle.bipartiteDoubleCover.Adj (.inl v2) (.inr v0) from adj20) .nil))

private theorem triangleBound :
    shortestDist triangle.{u}.bipartiteDoubleCover (coverWeight triangleWeight)
      (coverWeight_nonneg triangleWeight triangleWeight_nonneg)
      (doubleCover_connected triangle triangleConnected triangleNonbipartite v0)
      (.inl v0) (.inr v0) ≤ 11 / 6 := by
  have h := shortestDist_le triangle.bipartiteDoubleCover (coverWeight triangleWeight)
    (coverWeight_nonneg triangleWeight triangleWeight_nonneg)
    (doubleCover_connected triangle triangleConnected triangleNonbipartite v0) triangleCrossing
  have cost : walkCost triangle.bipartiteDoubleCover (coverWeight triangleWeight) triangleCrossing =
      11 / 6 := by
    change triangleWeight s(v0, v1) + (triangleWeight s(v1, v2) + (triangleWeight s(v2, v0) + 0)) =
      11 / 6
    norm_num [triangleWeight, Sym2.eq_iff, v0, v1, v2]
  exact h.trans_eq cost

private theorem erased_fails : ¬ arena.{u}.Law erased.{u} := by
  intro h
  obtain ⟨⟨n, vertices, edges, _, _, _, _, _, hguarantee⟩, _⟩ :=
    h triangle triangleWeight triangleWeight_nonneg triangleConnected triangleNonbipartite v0
  have hfit : Fits (fun e => (edgeEndpoints triangle e).1) (fun e => (edgeEndpoints triangle e).2)
      (fun e => triangleWeight e.val) (fun _ : Test.{u} => 2)
      (fun _ : triangle.{u}.edgeSet => 2) := by
    intro e
    simpa [edgeMean] using triangleWeight_nonneg e.val
  have himpossible := hguarantee (fun _ => 2) (fun _ => 2) hfit
  change |(0 : ℝ) - 2| ≤ _ at himpossible
  have hle := himpossible.trans triangleBound.{u}
  norm_num at hle

private theorem dependence : ObservationalDependence signature.{u} actual.{u} := by
  intro _
  let e : triangle.{u}.edgeSet := ⟨s(v0, v1), triangle.mem_edgeSet.mpr adj01⟩
  refine ⟨⟨Test.{u}, triangle, 1, fun _ => e⟩, (fun _ => 1), (fun _ => 0), ?_⟩
  change walkEstimate 1 (fun _ => e) (fun _ => 1) ≠ walkEstimate 1 (fun _ => e) (fun _ => 0)
  norm_num [walkEstimate]

def source : Registration arena.{u} (type_of% @weighted_graph_ward_minimax.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_graph_ward_minimax, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@weighted_graph_ward_minimax.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.WardGraphMinimax.weighted_graph_ward_minimax.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p observed => walkEstimate p.2.2.1 p.2.2.2 observed) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WardGraphMinimax
    definition := none
    coordinates := #[0, 1, 9, 11]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax
