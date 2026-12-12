import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex

/-! The vertex-deletion budget in each conclusion, as a readout of the interior budget. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Combinatorics.Graph.RemovableMatching.CompleteJoin
open _root_.D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph
open scoped Finset

namespace Reg.D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex

universe u w
noncomputable section

private abbrev budgetSignature : Signature where
  Params := Unit
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def budgetReadout (f : ℕ → ℕ) : Realization budgetSignature :=
  realize budgetSignature (fun _ _ b => f b) (fun e => nomatch e)

private theorem budgetSensitivity (A : Arena) (hSignature : A.signature = budgetSignature)
    (actual bad : Realization A.signature) (hBad : ¬ A.Law bad) :
    Sensitivity A actual := by
  obtain ⟨S, law⟩ := A
  change S = budgetSignature at hSignature
  subst S
  constructor
  · intro role
    exact ⟨bad, fun other h => (h (Subsingleton.elim other role)).elim,
      funext (fun a => nomatch a), hBad⟩
  · exact fun a => nomatch a

private theorem budgetDependence {f : ℕ → ℕ} (h : f 0 ≠ f 1) :
    ObservationalDependence budgetSignature (budgetReadout f) :=
  fun _ => ⟨(), 0, 1, h⟩

private abbrev removeArena : Arena where
  signature := budgetSignature
  Law O := ∀ {V : Type u} {s b : ℕ} (H : SimpleGraph V) {M : Finset (Sym2 (V ⊕ PUnit.{w + 1}))},
    IsRemovableMatching (completeJoin H (⊥ : SimpleGraph PUnit.{w + 1})) M (s + 1) (b + 1) →
    ∃ I : Finset (Sym2 V), IsRemovableMatching H I s (O.readout () () b)

private abbrev addArena : Arena where
  signature := budgetSignature
  Law O := ∀ {V : Type u} {s b : ℕ} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {I : Finset (Sym2 V)}, IsRemovableMatching H I s b →
    ∀ v : V, (∀ e ∈ I, v ∉ e) → b + 2 ≤ H.degree v →
    ∃ M : Finset (Sym2 (V ⊕ PUnit.{w + 1})),
      IsRemovableMatching (completeJoin H (⊥ : SimpleGraph PUnit.{w + 1})) M (s + 1)
        (O.readout () () b)

private abbrev iffArena : Arena where
  signature := budgetSignature
  Law O := ∀ {V : Type u} {s b : ℕ} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj],
    2 * s + 1 ≤ Fintype.card V → (∀ v, b + 2 ≤ H.degree v) →
    ((∃ M : Finset (Sym2 (V ⊕ PUnit.{w + 1})),
      IsRemovableMatching (completeJoin H (⊥ : SimpleGraph PUnit.{w + 1})) M (s + 1)
        (O.readout () () b)) ↔
      ∃ I : Finset (Sym2 V), IsRemovableMatching H I s b)

private abbrev Triangle := ULift.{u} (Fin 3)

private theorem triangle_empty :
    IsRemovableMatching (⊤ : SimpleGraph Triangle.{u}) ∅ 0 0 := by
  refine ⟨by simp, Finset.card_empty, by simp, ?_⟩
  intro D hD
  have hEmpty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
  subst D
  simp

private theorem triangle_degree (v : Triangle.{u}) : 2 ≤ (⊤ : SimpleGraph Triangle.{u}).degree v := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl]
  simp [Triangle]

private theorem not_removable_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} {s b : ℕ} (hCard : Fintype.card V ≤ b) :
    ¬ IsRemovableMatching G M s b := by
  classical
  intro h
  obtain ⟨v, hv⟩ := (h.2.2.2 Finset.univ (by simpa using hCard)).nonempty
  exact hv (Finset.mem_univ v)

private theorem removeBudgetFails : ¬ removeArena.{u, w}.Law (budgetReadout fun _ => 4) := by
  intro h
  let H : SimpleGraph Triangle.{u} := ⊤
  let v : Triangle.{u} := ⟨0⟩
  obtain ⟨M, hM⟩ := add_universal_vertex.{u, w} H triangle_empty v (by simp) (triangle_degree v)
  obtain ⟨I, hI⟩ := h H hM
  exact not_removable_of_card_le (by decide : Fintype.card Triangle.{u} ≤ 4) hI

private theorem addBudgetFails : ¬ addArena.{u, w}.Law (budgetReadout fun _ => 4) := by
  intro h
  let H : SimpleGraph Triangle.{u} := ⊤
  let v : Triangle.{u} := ⟨0⟩
  obtain ⟨M, hM⟩ := h H triangle_empty v (by simp) (triangle_degree v)
  exact not_removable_of_card_le (by decide : Fintype.card (Triangle.{u} ⊕ PUnit.{w + 1}) ≤ 4) hM

private theorem iffBudgetFails : ¬ iffArena.{u, w}.Law (budgetReadout fun _ => 4) := by
  intro h
  let H : SimpleGraph Triangle.{u} := ⊤
  obtain ⟨M, hM⟩ := (h (s := 0) (b := 0) H (by decide) triangle_degree).mpr ⟨∅, triangle_empty⟩
  exact not_removable_of_card_le (by decide : Fintype.card (Triangle.{u} ⊕ PUnit.{w + 1}) ≤ 4) hM

def removeBudgetFamily : Registration removeArena.{u, w} (type_of% @remove_universal_vertex.{u, w}) where
  actual := budgetReadout id
  bridge := Iff.rfl
  variation := ⟨remove_universal_vertex, budgetReadout (fun _ => 4), removeBudgetFails.{u, w}⟩
  sensitivity := budgetSensitivity _ rfl _ _ removeBudgetFails.{u, w}
  dependence := budgetDependence (by decide)

def addBudgetFamily : Registration addArena.{u, w} (type_of% @add_universal_vertex.{u, w}) where
  actual := budgetReadout (· + 1)
  bridge := Iff.rfl
  variation := ⟨add_universal_vertex, budgetReadout (fun _ => 4), addBudgetFails.{u, w}⟩
  sensitivity := budgetSensitivity _ rfl _ _ addBudgetFails.{u, w}
  dependence := budgetDependence (by decide)

def iffBudgetFamily : Registration iffArena.{u, w}
    (type_of% @removable_matching_completeJoin_punit_iff.{u, w}) where
  actual := budgetReadout (· + 1)
  bridge := Iff.rfl
  variation :=
    ⟨removable_matching_completeJoin_punit_iff, budgetReadout (fun _ => 4), iffBudgetFails.{u, w}⟩
  sensitivity := budgetSensitivity _ rfl _ _ iffBudgetFails.{u, w}
  dependence := budgetDependence (by decide)

def removeBudgetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@remove_universal_vertex.{u, w}) (Realization budgetSignature) Unit Unit where
  unitName := .str ``remove_universal_vertex "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex.removeBudgetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨removeArena.{u, w}⟩
  objectArena := .source ⟨removeArena.{u, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source removeArena.{u, w} ⟨removeBudgetFamily.{u, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ b => b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def addBudgetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@add_universal_vertex.{u, w}) (Realization budgetSignature) Unit Unit where
  unitName := .str ``add_universal_vertex "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex.addBudgetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨addArena.{u, w}⟩
  objectArena := .source ⟨addArena.{u, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source addArena.{u, w} ⟨addBudgetFamily.{u, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ b => b + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def iffBudgetRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@removable_matching_completeJoin_punit_iff.{u, w})
    (Realization budgetSignature) Unit Unit where
  unitName := .str ``removable_matching_completeJoin_punit_iff "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex.iffBudgetFamily
  realizationSource := none
  generated := false
  arena := .source ⟨iffArena.{u, w}⟩
  objectArena := .source ⟨iffArena.{u, w}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source iffArena.{u, w} ⟨iffBudgetFamily.{u, w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize budgetSignature (fun _ _ b => b + 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.RemovableMatching.UniversalVertex
