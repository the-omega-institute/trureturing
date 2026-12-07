import D5.S3.Geometry.Lorentz.WardGraphMinimax
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.FinCases
import Reg.Support.UniverseSingleReadout

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.WardGraphMinimax
open LeanInformationAudit SimpleGraph
open scoped BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax

noncomputable section

universe u v

private abbrev Inputs := Σ E : Type v, Σ _ : ℕ, ℕ → E

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Inputs.{v}
    (fun p => p.1 → ℝ) (fun _ => ℝ)

private def actual : Realization signature.{v} :=
  realize signature (fun _ p observed => walkEstimate p.2.1 p.2.2 observed) (fun a => nomatch a)

private def erased : Realization signature.{v} :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

private def minimaxLaw (A : Realization signature.{v}) : Prop :=
  ∀ {V : Type u} {E : Type v} [Finite V] [Finite E] (left right : E → V)
    (budget : E → ℝ) (_loopless : ∀ e, left e ≠ right e) (hn : ∀ e, 0 ≤ budget e)
    (hconn : (endpointGraph left right).Connected) (hnot : ¬ (endpointGraph left right).IsBipartite)
    (root : V),
    let D := indexedWalkRadius left right budget hn hconn hnot root
    (∃ (n : ℕ) (vertices : ℕ → V) (edges : ℕ → E),
      Odd n ∧ vertices 0 = root ∧ vertices n = root ∧
      (∀ i < n, Traverses left right (edges i) (vertices i) (vertices (i + 1))) ∧
      (∑ i ∈ Finset.range n, budget (edges i)) = D ∧
      Guarantees left right budget root (A.readout () ⟨E, n, edges⟩) D) ∧
    IsLeast {radius : ℝ | ∃ estimate, Guarantees left right budget root estimate radius} D

set_option linter.checkUnivs false in
private abbrev arena : Arena := ⟨signature.{v}, minimaxLaw.{u,v}⟩

private abbrev Vertex := ULift.{u} (Fin 3)
private abbrev Edge := ULift.{v} (Fin 3)

private def left (edge : Edge.{v}) : Vertex.{u} := ⟨edge.down⟩
private def right (edge : Edge.{v}) : Vertex.{u} := ⟨edge.down + 1⟩
private abbrev root : Vertex.{u} := ⟨0⟩

private def budget (edge : Edge.{v}) : ℝ :=
  if edge.down = 0 then 1 else if edge.down = 1 then 1 / 2 else 1 / 3

private theorem budget_nonneg (edge : Edge.{v}) : 0 ≤ budget edge := by
  unfold budget
  split
  · norm_num
  split <;> norm_num

private theorem loopless (edge : Edge.{v}) : left.{u,v} edge ≠ right.{u,v} edge := by
  obtain ⟨edge⟩ := edge
  fin_cases edge <;> decide

private abbrev triangle := endpointGraph left.{u,v} right.{u,v}

private theorem triangleAdj (edge : Edge.{v}) :
    triangle.{u,v}.Adj (left edge) (right edge) :=
  ⟨⟨edge, rfl⟩, loopless edge⟩

private theorem triangleConnected : triangle.{u,v}.Connected := by
  refine (connected_iff_exists_forall_reachable triangle.{u,v}).mpr ⟨root, ?_⟩
  rintro ⟨vertex⟩
  fin_cases vertex
  · exact ⟨Walk.nil⟩
  · exact (triangleAdj (⟨0⟩ : Edge.{v})).reachable
  · exact (triangleAdj (⟨2⟩ : Edge.{v})).symm.reachable

private theorem triangleNonbipartite : ¬ triangle.{u,v}.IsBipartite := by
  rintro ⟨color⟩
  have h01 : (color (⟨0⟩ : Vertex.{u})).val ≠ (color ⟨1⟩).val :=
    Fin.val_ne_iff.mpr (color.valid (triangleAdj (⟨0⟩ : Edge.{v})))
  have h12 : (color (⟨1⟩ : Vertex.{u})).val ≠ (color ⟨2⟩).val :=
    Fin.val_ne_iff.mpr (color.valid (triangleAdj (⟨1⟩ : Edge.{v})))
  have h20 : (color (⟨2⟩ : Vertex.{u})).val ≠ (color ⟨0⟩).val :=
    Fin.val_ne_iff.mpr (color.valid (triangleAdj (⟨2⟩ : Edge.{v})))
  omega

private def triangleEstimate (observed : Edge.{v} → ℝ) : ℝ :=
  observed ⟨0⟩ - observed ⟨1⟩ + observed ⟨2⟩

private theorem triangleGuarantee :
    Guarantees left.{u,v} right.{u,v} budget root triangleEstimate (11 / 6) := by
  intro residual observed hfits
  let e0 : ℝ := observed ⟨0⟩ - (residual ⟨0⟩ + residual ⟨1⟩) / 2
  let e1 : ℝ := observed ⟨1⟩ - (residual ⟨1⟩ + residual ⟨2⟩) / 2
  let e2 : ℝ := observed ⟨2⟩ - (residual ⟨2⟩ + residual ⟨0⟩) / 2
  have h0 : |e0| ≤ 1 := hfits ⟨0⟩
  have h1 : |e1| ≤ 1 / 2 := hfits ⟨1⟩
  have h2 : |e2| ≤ 1 / 3 := hfits ⟨2⟩
  have estimate_error : triangleEstimate observed - residual root = e0 - e1 + e2 := by
    simp only [triangleEstimate, root, e0, e1, e2]
    ring
  rw [estimate_error, abs_le]
  obtain ⟨h0lower, h0upper⟩ := abs_le.mp h0
  obtain ⟨h1lower, h1upper⟩ := abs_le.mp h1
  obtain ⟨h2lower, h2upper⟩ := abs_le.mp h2
  constructor <;> linarith only [h0lower, h0upper, h1lower, h1upper, h2lower, h2upper]

private theorem erased_fails : ¬ arena.{u,v}.Law erased.{v} := by
  intro h
  obtain ⟨⟨n, vertices, edges, _, _, _, _, _, guarantee⟩, least⟩ :=
    h left right budget loopless budget_nonneg triangleConnected triangleNonbipartite root
  have hfit : Fits left.{u,v} right.{u,v} budget (fun _ => 2) (fun _ => 2) := by
    intro e
    simpa [edgeMean] using budget_nonneg e
  have impossible := guarantee (fun _ => 2) (fun _ => 2) hfit
  change |(0 : ℝ) - 2| ≤ _ at impossible
  have hle := impossible.trans (least.2 ⟨triangleEstimate, triangleGuarantee⟩)
  norm_num at hle

private theorem dependence : ObservationalDependence signature.{v} actual.{v} := by
  intro _
  refine ⟨⟨Edge.{v}, 1, fun _ => ⟨0⟩⟩, (fun _ => 1), (fun _ => 0), ?_⟩
  change walkEstimate 1 (fun _ => (⟨0⟩ : Edge.{v})) (fun _ => 1) ≠
    walkEstimate 1 (fun _ => (⟨0⟩ : Edge.{v})) (fun _ => 0)
  norm_num [walkEstimate]

def source : Registration arena.{u,v} (type_of% @indexed_ward_minimax.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@indexed_ward_minimax, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@indexed_ward_minimax.{u,v}) (Realization signature.{v}) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.WardGraphMinimax.indexed_ward_minimax.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p observed => walkEstimate p.2.1 p.2.2 observed) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WardGraphMinimax
    definition := none
    coordinates := #[1, 13, 15]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body",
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

namespace Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax.BipartiteEndpoints

noncomputable section

universe u v

set_option linter.checkUnivs false in
private abbrev Inputs := Σ V : Type u, Σ E : Type v, E → V

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Inputs.{u,v}
    (fun p => p.2.1 → p.1) (fun p => SimpleGraph p.1)

private def actual : Realization signature.{u,v} :=
  realize signature (fun _ p right => endpointGraph p.2.2 right) (fun a => nomatch a)

private def erased : Realization signature.{u,v} :=
  realize signature (fun _ _ _ => ⊥) (fun a => nomatch a)

private def bipartiteLaw (A : Realization signature.{u,v}) : Prop :=
  ∀ {V : Type u} {E : Type v} (left right : E → V) (budget : E → ℝ)
    (_loopless : ∀ e, left e ≠ right e) (_hn : ∀ e, 0 ≤ budget e)
    (_bipartite : (A.readout () ⟨V, E, left⟩ right).IsBipartite) (root : V),
    {radius : ℝ | ∃ estimate, Guarantees left right budget root estimate radius} = ∅

private abbrev arena : Arena := ⟨signature.{u,v}, bipartiteLaw.{u,v}⟩

private abbrev Vertex := ULift.{u} (Fin 3)
private abbrev Edge := ULift.{v} (Fin 3)

private def left (e : Edge.{v}) : Vertex.{u} := ⟨e.down⟩
private def right (e : Edge.{v}) : Vertex.{u} := ⟨e.down + 1⟩
private def pathRight (e : Edge.{v}) : Vertex.{u} := if e.down = 1 then ⟨0⟩ else right e

private theorem triangleLoopless (e : Edge.{v}) : left.{u,v} e ≠ right.{u,v} e := by
  obtain ⟨i⟩ := e
  fin_cases i <;> decide

private def triangleEstimate (observed : Edge.{v} → ℝ) : ℝ :=
  observed ⟨0⟩ - observed ⟨1⟩ + observed ⟨2⟩

private theorem triangleGood :
    Guarantees left.{u,v} right.{u,v} (fun _ => 0) ⟨0⟩ triangleEstimate 0 := by
  intro residual observed hf
  have fit (e : Edge.{v}) : observed e = edgeMean left right residual e := by
    apply sub_eq_zero.mp
    exact abs_eq_zero.mp (le_antisymm (hf e) (abs_nonneg _))
  have h0 : observed ⟨0⟩ = (residual ⟨0⟩ + residual ⟨1⟩) / 2 := fit ⟨0⟩
  have h1 : observed ⟨1⟩ = (residual ⟨1⟩ + residual ⟨2⟩) / 2 := fit ⟨1⟩
  have h2 : observed ⟨2⟩ = (residual ⟨2⟩ + residual ⟨0⟩) / 2 := fit ⟨2⟩
  have h : triangleEstimate observed = residual ⟨0⟩ := by
    unfold triangleEstimate
    linarith only [h0, h1, h2]
  rw [h, sub_self, abs_zero]

private theorem erased_fails : ¬ arena.{u,v}.Law erased.{u,v} := by
  intro h
  have hempty := h left.{u,v} right.{u,v} (fun _ => 0) triangleLoopless
    (fun _ => le_rfl) (IsBipartite.bot _) ⟨0⟩
  have hzero : (0 : ℝ) ∈ {radius : ℝ | ∃ estimate,
      Guarantees left.{u,v} right.{u,v} (fun _ => 0) ⟨0⟩ estimate radius} :=
    ⟨triangleEstimate, triangleGood⟩
  rw [hempty] at hzero
  exact hzero

private theorem dependence : ObservationalDependence signature.{u,v} actual.{u,v} := by
  intro _
  refine ⟨⟨Vertex.{u}, Edge.{v}, left⟩, right, pathRight, ?_⟩
  change endpointGraph left.{u,v} right.{u,v} ≠ endpointGraph left.{u,v} pathRight.{u,v}
  intro h
  have hadj : (endpointGraph left.{u,v} right.{u,v}).Adj ⟨1⟩ ⟨2⟩ :=
    ⟨⟨⟨1⟩, rfl⟩, by decide⟩
  rw [h] at hadj
  obtain ⟨⟨⟨e⟩, he⟩, _⟩ := hadj
  have hedge := Sym2.eq_iff.mp he
  fin_cases e <;> simp [left, pathRight, right] at hedge

def source : Registration arena.{u,v} (type_of% @indexed_ward_bipartite_risks_eq_empty.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@indexed_ward_bipartite_risks_eq_empty, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity _ _ _ erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@indexed_ward_bipartite_risks_eq_empty.{u,v}) (Realization signature.{u,v}) Unit Unit where
  unitName := `D5.S3.Geometry.Lorentz.WardGraphMinimax.indexed_ward_bipartite_risks_eq_empty.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax.BipartiteEndpoints.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨source.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p right => endpointGraph p.2.2 right) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.WardGraphMinimax
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.WardGraphMinimax.BipartiteEndpoints
