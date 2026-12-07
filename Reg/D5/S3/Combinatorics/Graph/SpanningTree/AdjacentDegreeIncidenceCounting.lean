import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceCounting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The contribution of the root to the weighted sum of its descendant subtree. -/

namespace Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceCounting

open _root_.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph
open scoped BigOperators

universe u
noncomputable section

local instance (priority := 2000) {V : Type u} (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

abbrev WeightParams := Σ V : Type u, V

abbrev weightSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature WeightParams
    (fun p => p.1 → ℤ) (fun _ => ℤ)

def weightActual : Realization weightSignature.{u} :=
  realize weightSignature (fun _ p f => f p.2) (fun e => nomatch e)

def weightRejected : Realization weightSignature.{u} :=
  realize weightSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev cutSubtreeSumArena : Arena where
  signature := weightSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
      {p v : V} (f : V → ℤ),
    (∑ w ∈ cutSubtree T p v, f w) =
      R.readout () ⟨V, v⟩ f +
        ∑ c ∈ (T.neighborFinset v).erase p, ∑ w ∈ cutSubtree T v c, f w

private theorem cutSubtreeSumRejected : ¬ cutSubtreeSumArena.{u}.Law weightRejected := by
  intro h
  let v : ULift.{u} Unit := ⟨()⟩
  have hz := h (isTree_starGraph v) (p := v) (v := v) (fun _ => 0)
  simp [weightRejected, realize] at hz

private theorem weightDependence : ObservationalDependence weightSignature.{u} weightActual := by
  intro ⟨⟩
  exact ⟨⟨ULift.{u} Unit, ⟨()⟩⟩, (fun _ => 0), (fun _ => 1), by decide⟩

def cutSubtreeSumFamily : Registration cutSubtreeSumArena.{u} (type_of% @cutSubtree_sum.{u}) where
  actual := weightActual
  bridge := Iff.rfl
  variation := ⟨@cutSubtree_sum, weightRejected, cutSubtreeSumRejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity
    _ _ _ cutSubtreeSumRejected
  dependence := weightDependence

def cutSubtreeSumAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cutSubtree_sum.{u}) (Realization weightSignature.{u}) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.cutSubtree_sum.__information_unit
  realizationName :=
    Lean.Name.str `Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceCounting
      "cutSubtreeSumFamily"
  realizationSource := none
  generated := false
  arena := .source ⟨cutSubtreeSumArena.{u}⟩
  objectArena := .source ⟨cutSubtreeSumArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cutSubtreeSumArena.{u} ⟨cutSubtreeSumFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize weightSignature.{u} (fun _ p f => f p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceCounting
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeIncidenceCounting
