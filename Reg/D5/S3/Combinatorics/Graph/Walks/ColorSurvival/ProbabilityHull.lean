import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ProbabilityHull

namespace Reg.D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ProbabilityHull

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GrayJohnson WilliamsWalkPolytope LeanInformationAudit

noncomputable section

abbrev signature : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := Bool → ℚ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p z => @decide (Attainable p.1 p.2 z) (Classical.propDecidable _))
    (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {d t : ℕ}, 0 < d →
    ∃ vertices : Finset (Bool → ℚ),
      readout ℝ d t '' {x | Feasible x} =
        convexHull ℝ (ratCast '' (vertices : Set (Bool → ℚ))) ∧
      (∀ z : Bool → ℚ, R.readout () ⟨d, t⟩ z = true ↔
        ratCast z ∈ convexHull ℝ (ratCast '' (vertices : Set (Bool → ℚ)))) ∧
      (∀ y ∈ convexHull ℝ (ratCast '' (vertices : Set (Bool → ℚ))),
        ∀ c : Bool, 0 ≤ y c ∧ y c ≤ 1)

private theorem source_bridge :
    (type_of% (@probability_pairs_eq_rational_hull)) ↔ arena.Law actual := by
  simp only [arena, actual, realize, decide_eq_true_eq]

private abbrev testPair : Bool → ℚ :=
  probability (⊤ : SimpleGraph Bool) id 1 0

private theorem testPair_attainable : Attainable 1 0 testPair := by
  refine ⟨Bool, inferInstance, inferInstance, ⊤, id, ?_, ?_, rfl⟩
  · intro v
    suffices degreeOne : ∀ f : Fintype ((⊤ : SimpleGraph Bool).neighborSet v),
        @SimpleGraph.degree Bool ⊤ v f = 1 from degreeOne _
    intro f
    apply (@SimpleGraph.degree_eq_one_iff_existsUnique_adj Bool ⊤ v f).mpr
    refine ⟨!v, ?_, ?_⟩
    · cases v <;> simp [SimpleGraph.top_adj]
    · intro w hw
      cases v <;> cases w <;> simp_all [SimpleGraph.top_adj]
  · have hfalse : colourClass (id : Bool → Bool) false = {false} := by
      ext v
      simp [colourClass]
    have htrue : colourClass (id : Bool → Bool) true = {true} := by
      ext v
      simp [colourClass]
    unfold GrayJohnson.Balanced
    rw [hfalse, htrue]
    simp

private theorem two_not_attainable : ¬ Attainable 1 0 (fun _ => 2) := by
  intro h
  obtain ⟨_, _, membership, bounds⟩ := probability_pairs_eq_rational_hull
    (d := 1) (t := 0) Nat.zero_lt_one
  have hbound := (bounds _ ((membership _).mp h) false).2
  norm_num [ratCast] at hbound

def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, badImage, badMembership, _⟩ := h (d := 1) (t := 0) Nat.zero_lt_one
  obtain ⟨_, actualImage, actualMembership, _⟩ := probability_pairs_eq_rational_hull
    (d := 1) (t := 0) Nat.zero_lt_one
  have hmem := (actualMembership testPair).mp testPair_attainable
  rw [← actualImage, badImage] at hmem
  have impossible : false = true := (badMembership testPair).mpr hmem
  exact Bool.noConfusion impossible

def family : Registration arena (type_of% (@probability_pairs_eq_rational_hull)) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@probability_pairs_eq_rational_hull), rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro other hne
      have heq := @Subsingleton.elim Unit inferInstance other role
      exact (hne heq).elim
    · intro anchor
      exact nomatch anchor
  dependence := by
    intro role
    refine ⟨⟨1, 0⟩, testPair, fun _ => 2, ?_⟩
    simp [actual, realize, testPair_attainable, two_not_attainable]
    intro impossible
    exact Bool.noConfusion impossible

def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@probability_pairs_eq_rational_hull) (Realization signature) Type Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ProbabilityHull.membershipUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ProbabilityHull.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ p z => @decide (Attainable p.1 p.2 z) (Classical.propDecidable _))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ProbabilityHull
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "fn", "arg",
        "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms GrayJohnson.probability_pairs_eq_rational_hull
#print axioms family
#print axioms audit

end
end Reg.D5.S3.Combinatorics.Graph.Walks.ColorSurvival.ProbabilityHull
