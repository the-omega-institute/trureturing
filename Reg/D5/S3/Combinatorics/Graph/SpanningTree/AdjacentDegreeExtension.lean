import D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Vertex-degree readouts for inserting and deleting one edge. -/

namespace Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension

open _root_.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

universe u
noncomputable section

local instance (priority := 2000) {V : Type u} (G : SimpleGraph V) :
    DecidableRel G.Adj := Classical.decRel _

abbrev DegreeParams := Σ V : Type u, Σ _ : Fintype V, SimpleGraph V

abbrev degreeSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature DegreeParams
    (fun p => p.1) (fun _ => ℕ)

def degreeReadout (p : DegreeParams.{u}) (v : p.1) : ℕ :=
  letI := p.2.1
  p.2.2.degree v

def degreeActual : Realization degreeSignature.{u} :=
  realize degreeSignature (fun _ => degreeReadout) (fun e => nomatch e)

def degreeRejected : Realization degreeSignature.{u} :=
  realize degreeSignature (fun _ _ _ => 42) (fun e => nomatch e)

private theorem degreeDependence : ObservationalDependence degreeSignature.{u} degreeActual := by
  intro _
  let a : ULift.{u} (Fin 3) := ⟨0⟩
  let b : ULift.{u} (Fin 3) := ⟨1⟩
  have hba : b ≠ a := by decide
  refine ⟨⟨ULift.{u} (Fin 3), inferInstance, starGraph a⟩, a, b, ?_⟩
  change (starGraph a).degree a ≠ (starGraph a).degree b
  classical
  have ha := degree_starGraph_center (r := a)
  have hcard : Fintype.card (ULift.{u} (Fin 3)) - 1 = 2 := by simp
  rw [hcard] at ha
  have hb := degree_starGraph_of_ne_center hba
  simp only [← ncard_neighborSet] at ha hb ⊢
  rw [ha, hb]
  decide

namespace Insert

open Classical in
abbrev arena : Arena where
  signature := degreeSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {a b : V},
    a ≠ b → ¬ G.Adj a b → ∀ v : V,
      (G ⊔ edge a b).degree v =
        R.readout () ⟨V, inferInstance, G⟩ v + if v = a ∨ v = b then 1 else 0

private theorem rejected : ¬ arena.{u}.Law degreeRejected := by
  intro h
  let a : ULift.{u} (Fin 2) := ⟨0⟩
  let b : ULift.{u} (Fin 2) := ⟨1⟩
  have hab : a ≠ b := by decide
  have hn : ¬ (⊥ : SimpleGraph (ULift.{u} (Fin 2))).Adj a b := by simp
  have hx := h ⊥ hab hn a
  have ha := degree_sup_edge ⊥ hab hn a
  have hbot : ((⊥ : SimpleGraph (ULift.{u} (Fin 2))).neighborSet a).ncard = 0 := by simp
  simp only [degreeRejected, realize, eq_self, true_or, ite_true, ← ncard_neighborSet] at hx ha
  rw [hbot] at ha
  omega

def family : Registration arena.{u} (type_of% @degree_sup_edge.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@degree_sup_edge, degreeRejected, rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected
  dependence := degreeDependence

end Insert

namespace Delete

open Classical in
abbrev arena : Arena where
  signature := degreeSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {a b : V},
    G.Adj a b → ∀ v : V,
      (G.deleteEdges {s(a, b)}).degree v + (if v = a ∨ v = b then 1 else 0) =
        R.readout () ⟨V, inferInstance, G⟩ v

private theorem rejected : ¬ arena.{u}.Law degreeRejected := by
  intro h
  let a : ULift.{u} (Fin 2) := ⟨0⟩
  let b : ULift.{u} (Fin 2) := ⟨1⟩
  have hab : a ≠ b := by decide
  have hadj := starGraph_center_adj hab
  have hx := h (starGraph a) hadj a
  have ha := degree_delete_edge (starGraph a) hadj a
  classical
  have hc := degree_starGraph_center (r := a)
  have hcard : Fintype.card (ULift.{u} (Fin 2)) - 1 = 1 := by simp
  rw [hcard] at hc
  simp only [degreeRejected, realize, eq_self, true_or, ite_true] at hx
  simp only [eq_self, true_or, ite_true, ← ncard_neighborSet] at hx ha hc
  omega

def family : Registration arena.{u} (type_of% @degree_delete_edge.{u}) where
  actual := degreeActual
  bridge := Iff.rfl
  variation := ⟨@degree_delete_edge, degreeRejected, rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ rejected
  dependence := degreeDependence

end Delete

namespace Insert

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degree_sup_edge.{u}) (Realization degreeSignature.{u}) Unit Unit where
  unitName :=
    Lean.Name.str
      `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.degree_sup_edge
      "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.Insert.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature.{u} (fun _ => degreeReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Insert

namespace Delete

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degree_delete_edge.{u}) (Realization degreeSignature.{u}) Unit Unit where
  unitName :=
    Lean.Name.str
      `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.degree_delete_edge
      "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension.Delete.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature.{u} (fun _ => degreeReadout) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Delete

end
end Reg.D5.S3.Combinatorics.Graph.SpanningTree.AdjacentDegreeExtension
