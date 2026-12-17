import D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold

open _root_.D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev signature : Signature where
  Params := ℕ
  State s := ThreeColoring s
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ s := Vertex s → ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ s => @vertexDefect s) (fun e => nomatch e)

def zeroDefect : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ s : ℕ,
    (∀ d : ℕ, (∃ color : ThreeColoring s, ∀ v, R.readout () s color v ≤ d) ↔
      3 * s ≤ 4 * d) ∧
    (0 < s → IsGreatest
      {u : ℤ | ∃ color : ThreeColoring s, IsLeast (Set.range (allRebelUtility color)) u}
      (3 * (s : ℤ) - 2 * (((3 * s + 3) / 4 : ℕ) : ℤ)))

theorem sourceBridge : (type_of% (@exact_threshold_and_allRebel_utility)) ↔ arena.Law actual :=
  Iff.rfl

private theorem zeroDefect_fails : ¬ arena.Law zeroDefect := by
  intro h
  exact (by decide : ¬ 3 * (1 : ℕ) ≤ 4 * 0)
    (((h 1).1 0).mp ⟨fun _ => 0, fun _ => Nat.le_refl 0⟩)

private theorem defectProfiles_ne :
    ∃ x y : ThreeColoring 1, vertexDefect x ≠ vertexDefect y := by
  let v : Vertex 1 := (0, 0)
  let constant : ThreeColoring 1 := fun _ => 0
  let isolated : ThreeColoring 1 := fun w => if w = v then 0 else 1
  have hc : vertexDefect constant v = 3 := by
    unfold vertexDefect
    simp only [constant]
    exact SimpleGraph.degree_completeEquipartiteGraph v
  have hi : vertexDefect isolated v = 0 := by
    unfold vertexDefect
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hn, heq⟩ := Finset.mem_filter.mp hw
    have hne : w ≠ v := fun eq => by
      subst w
      exact (SimpleGraph.completeEquipartiteGraph_adj.mp
        (by simpa only [SimpleGraph.mem_neighborFinset] using hn)) rfl
    simp [isolated, hne] at heq
  refine ⟨constant, isolated, ?_⟩
  intro h
  have hv := congrFun h v
  rw [hc, hi] at hv
  omega

noncomputable def family : Registration arena (type_of% (@exact_threshold_and_allRebel_utility)) where
  actual := actual
  bridge := sourceBridge
  variation := ⟨exact_threshold_and_allRebel_utility, zeroDefect, zeroDefect_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroDefect, ?_, rfl, zeroDefect_fails⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := by
    intro _
    obtain ⟨x, y, h⟩ := defectProfiles_ne
    exact ⟨1, x, y, h⟩

noncomputable def registration :
    Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@exact_threshold_and_allRebel_utility) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold.exact_threshold_and_allRebel_utility.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s => @vertexDefect s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "fn", "arg", "body", "fn", "arg", "arg", "body", "body",
        "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms sourceBridge
#print axioms registration

end Reg.D5.S3.Combinatorics.Graph.Coloring.GotoSanoFourPartThreshold
