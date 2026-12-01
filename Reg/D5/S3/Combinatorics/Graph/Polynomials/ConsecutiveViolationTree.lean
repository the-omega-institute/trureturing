import D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree
import Reg.Support.DependentFamily
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound readouts for the tree property and the independence number. -/

namespace Reg.D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree

open _root_.D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree
open _root_.D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationPolynomial
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph Finset

noncomputable section

private theorem noEdges_not_tree : ¬ (⊥ : SimpleGraph (Vertex 0 0)).IsTree := by
  let : Nontrivial (Vertex 0 0) := ⟨⟨none, some (.inl none), by simp⟩⟩
  exact fun h => not_connected_bot h.connected

private theorem noEdges_indepNum : 2 ≤ (⊥ : SimpleGraph (Vertex 0 0)).indepNum := by
  let s : Finset (Vertex 0 0) := {none, some (.inl none)}
  have hs : (⊥ : SimpleGraph (Vertex 0 0)).IsIndepSet s := by
    intro x hx y hy hxy hadj
    exact hadj
  have hc : s.card = 2 := by simp [s]
  simpa only [hc] using hs.card_le_indepNum

private theorem graphs_indepNum_ne :
    (graph 0 0).indepNum ≠ (⊥ : SimpleGraph (Vertex 0 0)).indepNum := by
  have h := (reflected_coefficients 0 0).1
  have h₂ := noEdges_indepNum
  omega

private theorem unit_sensitivity {A : Arena} (actual rejected : Realization A.signature)
    (hr : ¬ A.Law rejected) [Subsingleton A.signature.Role] [IsEmpty A.signature.Anchor] :
    Sensitivity A actual := by
  constructor
  · intro i
    refine ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim, ?_, hr⟩
    funext j
    exact isEmptyElim j
  · intro i
    exact isEmptyElim i

abbrev treeSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State p := SimpleGraph (Vertex p.1 p.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def treeActual : Realization treeSignature :=
  realize treeSignature (fun _ _ G => @decide G.IsTree (Classical.propDecidable _))
    (fun e => nomatch e)

private def treeRejected : Realization treeSignature :=
  realize treeSignature (fun _ _ _ => false) (fun e => nomatch e)

abbrev treeArena : Arena where
  signature := treeSignature
  Law O := ∀ l m : ℕ, O.readout () ⟨l, m⟩ (graph l m) = true

def treeFamily : Registration treeArena (type_of% @graph_isTree) where
  actual := treeActual
  bridge := by simp [treeActual, realize]
  variation := ⟨fun l m => @decide_eq_true _ (Classical.propDecidable _) (graph_isTree l m), treeRejected,
    fun h => Bool.noConfusion (h 0 0)⟩
  sensitivity := unit_sensitivity (A := treeArena) treeActual treeRejected (fun h => Bool.noConfusion (h 0 0))
  dependence := by
    intro i
    refine ⟨⟨0, 0⟩, graph 0 0, ⊥, ?_⟩
    change @decide (graph 0 0).IsTree (Classical.propDecidable _) ≠
      @decide (⊥ : SimpleGraph (Vertex 0 0)).IsTree (Classical.propDecidable _)
    simp [graph_isTree 0 0, noEdges_not_tree]

def treeRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@graph_isTree) (Realization treeSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree.graph_isTree.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree.treeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨treeArena⟩
  objectArena := .source ⟨treeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source treeArena ⟨treeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize treeSignature (fun _ _ G => @decide G.IsTree (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev reflectionSignature : Signature where
  Params := Σ _ : ℕ, ℕ
  State p := SimpleGraph (Vertex p.1 p.2)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def reflectionActual : Realization reflectionSignature :=
  realize reflectionSignature (fun _ _ G => G.indepNum) (fun e => nomatch e)

private def reflectionRejected : Realization reflectionSignature :=
  realize reflectionSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev reflectionArena : Arena where
  signature := reflectionSignature
  Law O := ∀ l m : ℕ,
    O.readout () ⟨l, m⟩ (graph l m) = l + 1 + 4 * m ∧
      ∀ r ≤ l + 1 + 4 * m,
        (reflectedPolynomial l m).coeff r =
          (((graph l m).indepSetFinset (l + 1 + 4 * m - r)).card : ℚ)

private theorem reflection_rejected : ¬ reflectionArena.Law reflectionRejected := by
  intro h
  have h0 : (0 : ℕ) = 0 + 1 + 4 * 0 := (h 0 0).1
  omega

def reflectionFamily : Registration reflectionArena (type_of% @reflected_coefficients) where
  actual := reflectionActual
  bridge := Iff.rfl
  variation := ⟨reflected_coefficients, reflectionRejected, reflection_rejected⟩
  sensitivity :=
    unit_sensitivity (A := reflectionArena) reflectionActual reflectionRejected reflection_rejected
  dependence := fun _ => ⟨⟨0, 0⟩, graph 0 0, ⊥, graphs_indepNum_ne⟩

def reflectionRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_coefficients) (Realization reflectionSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree.reflected_coefficients.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree.reflectionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨reflectionArena⟩
  objectArena := .source ⟨reflectionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source reflectionArena ⟨reflectionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize reflectionSignature (fun _ _ G => G.indepNum) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev resultSignature : Signature where
  Params := Type
  State V := SimpleGraph V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def resultActual : Realization resultSignature :=
  realize resultSignature (fun _ _ G => G.indepNum) (fun e => nomatch e)

private def resultRejected : Realization resultSignature :=
  realize resultSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev resultArena : Arena where
  signature := resultSignature
  Law O := ∀ K : ℕ, 0 < K →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsTree ∧ ∃ b : ℕ, 0 < b ∧ b + K - 1 < O.readout () V G ∧
        ∀ h : Fin K,
          ((G.indepSetFinset (b + h.val)).card)^2 <
            (G.indepSetFinset (b + h.val - 1)).card * (G.indepSetFinset (b + h.val + 1)).card

private theorem result_rejected : ¬ resultArena.Law resultRejected := by
  intro h
  obtain ⟨V, f, d, G, a, ht, b, hb, hi, hp⟩ := h 1 (by decide)
  change b + 1 - 1 < 0 at hi
  omega

def resultFamily : Registration resultArena (type_of% @exists_tree_consecutive_violations) where
  actual := resultActual
  bridge := Iff.rfl
  variation := ⟨exists_tree_consecutive_violations, resultRejected, result_rejected⟩
  sensitivity := unit_sensitivity (A := resultArena) resultActual resultRejected result_rejected
  dependence := fun _ => ⟨Vertex 0 0, graph 0 0, ⊥, graphs_indepNum_ne⟩

def resultRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_tree_consecutive_violations) (Realization resultSignature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree.exists_tree_consecutive_violations.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree.resultFamily
  realizationSource := none
  generated := false
  arena := .source ⟨resultArena⟩
  objectArena := .source ⟨resultArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source resultArena ⟨resultFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize resultSignature (fun _ _ G => G.indepNum) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg",
        "body", "arg", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms treeRegistration
#print axioms reflectionRegistration
#print axioms resultRegistration

end

end Reg.D5.S3.Combinatorics.Graph.Polynomials.ConsecutiveViolationTree
