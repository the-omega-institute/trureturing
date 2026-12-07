import D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source reconstructions and sensitivity for the directed pebble reduction. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction

open _root_.D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction
open _root_.D5.S3.Combinatorics.Graph.ArcSemigroup.PolynomialBound hiding result
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Relation Function

namespace Reverse

abbrev Params := (V : Type) × Fintype V

abbrev signature : Signature where
  Params := Params
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ p k => decide (k ≤ @Fintype.card p.1 p.2 ^ 2)) (fun a => nomatch a)

abbrev arena : Arena where
  signature := signature
  Law obs := ∀ {V L : Type} {G : Digraph V} [fv : Fintype V] [DecidableEq V],
    (∀ u v, ReflTransGen G.Adj u v) → ∀ {f g : L → V}, HoleStep G f g →
      ∃ k, Walk (HoleStep G) g f k ∧ obs.readout () ⟨V, fv⟩ k = true

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun a => nomatch a)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  let G : Digraph Bool := ⟨(· ≠ ·)⟩
  have strong (u v : Bool) : ReflTransGen G.Adj u v := by
    by_cases e : u = v
    · subst v
      exact .refl
    · exact .single e
  let f : Unit → Bool := fun _ => false
  let g : Unit → Bool := fun _ => true
  have move : HoleStep G f g :=
    ⟨false, true, by decide, ⟨(), rfl⟩, fun _ => by decide, rfl⟩
  obtain ⟨_, _, impossibility⟩ := @h Bool Unit G inferInstance inferInstance strong f g move
  cases impossibility

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨⟨Bool, inferInstance⟩, 0, 5, ?_⟩
  decide

private theorem source_bridge : (type_of% (@reverse_holeStep)) ↔ arena.Law actual := by
  unfold arena
  simp only [actual, realize, decide_eq_true_eq]

def bridge : Registration arena (type_of% (@reverse_holeStep)) where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@reverse_holeStep), rejected, rejected_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_fails⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext a
        exact nomatch a
    · intro a
      exact nomatch a
  dependence := dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reverse_holeStep) (Realization signature) Type Unit where
  unitName := .str
    `D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction.reverse_holeStep
    "__information_unit"
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction.Reverse.bridge
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨bridge⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature (fun _ p k => decide (k ≤ @Fintype.card p.1 p.2 ^ 2)) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reverse

namespace Directed

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Prop)

def actual : Realization signature :=
  realize signature (fun _ _ coefficient => PebbleBound coefficient) (fun a => nomatch a)

def arena : Arena where
  signature := signature
  Law obs := ∀ {C : ℕ}, UndirectedEqualOccupiedCubic C → obs.readout () () (C + 1)

theorem bridge : (type_of% (@pebbleBound_of_undirected)) ↔ arena.Law actual :=
  Iff.rfl

theorem positive : arena.Law actual :=
  bridge.mp (@pebbleBound_of_undirected)

/-- Any failing output intervention would require a witness for the cubic premise. -/
theorem rejected_requires_cubic {candidate : Realization signature}
    (rejected : ¬ arena.Law candidate) : ∃ C, UndirectedEqualOccupiedCubic C := by
  by_contra missing
  exact rejected (fun {C} cubic => (missing ⟨C, cubic⟩).elim)

end Directed

namespace Word

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => Prop)

def wordBound (coefficient : ℕ) : Prop :=
  ∃ exponent : ℕ, 0 < coefficient ∧ 0 < exponent ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (G : Digraph (Fin n)), (∀ v, ¬ G.Adj v v) →
      ∀ f : Fin n → Fin n, Generated G f →
        ∃ w : List (Arc G), w ≠ [] ∧ evalFrom G id w = f ∧ w.length ≤ coefficient * n ^ exponent

def actual : Realization signature :=
  realize signature (fun _ _ coefficient => wordBound coefficient) (fun a => nomatch a)

def arena : Arena where
  signature := signature
  Law obs := (∃ C : ℕ, UndirectedEqualOccupiedCubic C) →
    ∃ coefficient, obs.readout () () coefficient

theorem bridge : (type_of% (@result)) ↔ arena.Law actual :=
  Iff.rfl

theorem positive : arena.Law actual :=
  bridge.mp (@result)

/-- Rejection of an output intervention would prove the assumed source premise. -/
theorem rejected_requires_cubic {candidate : Realization signature}
    (rejected : ¬ arena.Law candidate) : ∃ C, UndirectedEqualOccupiedCubic C := by
  by_contra missing
  exact rejected (fun cubic => (missing cubic).elim)

end Word

end Reg.D5.S3.Combinatorics.Graph.ArcSemigroup.DirectedPebbleReduction
