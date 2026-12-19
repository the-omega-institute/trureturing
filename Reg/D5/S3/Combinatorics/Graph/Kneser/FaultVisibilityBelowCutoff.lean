import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Reg.Support.UniverseSingleReadout
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Cardinality readouts for the visibility maxima, path attainment and degree triples. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Edge n)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ X => X.card) (fun a => nomatch a)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun a => nomatch a)

abbrev mutualArena : Arena where
  signature := signature
  Law R := ∀ (k n : ℕ), 60 ≤ k → k + 9 ≤ n → n ≤ 2 * k + 5 →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), R.readout () n X = q ∧ MutualShortest X k}
      (n.choose 2 - k - 7)

abbrev outerArena : Arena where
  signature := signature
  Law R := ∀ (k n : ℕ), 60 ≤ k → k + 9 ≤ n → n ≤ 2 * k + 5 →
    IsGreatest {q : ℕ | ∃ X : Finset (Edge n), R.readout () n X = q ∧ OuterShortest X k}
      (n.choose 2 - k - 7)

private theorem rejected_law (visibility : (n : ℕ) → Finset (Edge n) → ℕ → Prop) :
    ¬ (∀ (k n : ℕ), 60 ≤ k → k + 9 ≤ n → n ≤ 2 * k + 5 →
      IsGreatest {q : ℕ | ∃ X : Finset (Edge n), rejected.readout () n X = q ∧ visibility n X k}
        (n.choose 2 - k - 7)) := by
  intro h
  obtain ⟨_, hcard, _⟩ := (h 60 69 (by decide) (by decide) (by decide)).1
  exact (by decide : (0 : ℕ) ≠ (69 : ℕ).choose 2 - 60 - 7) hcard

private theorem actual_depends : ObservationalDependence signature actual := by
  intro role
  cases role
  let e : Edge 69 := ⟨{0, 1}, by decide⟩
  refine ⟨69, ∅, {e}, ?_⟩
  simp [actual, realize]

def mutualSource : Registration mutualArena (type_of% (@mutual_below_cutoff_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_below_cutoff_exact, rejected, rejected_law @MutualShortest⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity mutualArena.Law
    actual rejected (rejected_law @MutualShortest)
  dependence := actual_depends

def mutualRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_below_cutoff_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_below_cutoff_exact "__information_unit"
  realizationName := ``mutualSource
  realizationSource := none
  generated := false
  arena := .source ⟨mutualArena⟩
  objectArena := .source ⟨mutualArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source mutualArena ⟨mutualSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def outerSource : Registration outerArena (type_of% (@outer_below_cutoff_exact)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_below_cutoff_exact, rejected, rejected_law @OuterShortest⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity outerArena.Law
    actual rejected (rejected_law @OuterShortest)
  dependence := actual_depends

def outerRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_below_cutoff_exact) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``outer_below_cutoff_exact "__information_unit"
  realizationName := ``outerSource
  realizationSource := none
  generated := false
  arena := .source ⟨outerArena⟩
  objectArena := .source ⟨outerArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source outerArena ⟨outerSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ X => X.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev pathArena : Arena where
  signature := signature
  Law R := ∀ {n k : ℕ}, k + 9 ≤ n →
    ∃ X : Finset (Edge n), R.readout () n X = n.choose 2 - k - 7 ∧
      TripleFeasible X 0 (commonNeighborCount n - (k + 1))

private theorem path_rejected : ¬ pathArena.Law rejected := by
  intro h
  obtain ⟨_, hcard, _⟩ := @h 13 4 (by decide)
  exact (by decide : (0 : ℕ) ≠ (13 : ℕ).choose 2 - 4 - 7) hcard

def pathSource : Registration pathArena (type_of% (@path_attainment)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@path_attainment, rejected, path_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity pathArena.Law
    actual rejected path_rejected
  dependence := actual_depends

def pathRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@path_attainment) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``path_attainment "__information_unit"
  realizationName := ``pathSource
  realizationSource := none
  generated := false
  arena := .source ⟨pathArena⟩
  objectArena := .source ⟨pathArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source pathArena ⟨pathSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace Triples

open DegreeTriple

universe u

-- The source selector captures the original graph's instance arguments as well as V and G.
private abbrev GraphParams :=
  Σ V : Type u, Σ _ : Fintype V, Σ _ : DecidableEq V,
    Σ G : SimpleGraph V, DecidableRel G.Adj

abbrev graphSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature GraphParams.{u}
    (fun p => Finset p.1) (fun _ => ℕ)

def touchingActual : Realization graphSignature.{u} :=
  realize graphSignature (fun _ p T => (@touching p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 T).card)
    (fun a => nomatch a)

def internalActual : Realization graphSignature.{u} :=
  realize graphSignature (fun _ p T => (@internal p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 T).card)
    (fun a => nomatch a)

private def constantReadout (q : ℕ) : Realization graphSignature.{u} :=
  realize graphSignature (fun _ _ _ => q) (fun a => nomatch a)

-- A seven-cycle satisfies the degree cap and the excess bound at equality.
private def cycle : SimpleGraph (ULift.{u} (Fin 7)) :=
  (SimpleGraph.cycleGraph 7).comap Equiv.ulift

private instance cycleDecidable : DecidableRel (cycle.{u}).Adj :=
  fun a b => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 7).Adj a.down b.down))

abbrev degreeTwoArena : Arena where
  signature := graphSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 2) → Fintype.card V + 7 ≤ 2 * G.edgeFinset.card →
      ∃ T : Finset V, T.card = 3 ∧ (internal G T).card = 0 ∧
        R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ T = 6

private theorem degree_two_rejected : ¬ degreeTwoArena.{u}.Law (constantReadout 0) := by
  intro h
  obtain ⟨_, _, _, hcount⟩ := h cycle.{u} (by decide) (by decide)
  exact (by decide : (0 : ℕ) ≠ 6) hcount

private theorem touching_depends : ObservationalDependence graphSignature.{u} touchingActual := by
  intro role
  cases role
  exact ⟨⟨ULift.{u} (Fin 7), inferInstance, inferInstance, cycle, inferInstance⟩,
    {ULift.up 0}, ∅, by decide⟩

def degreeTwoSource :
    Registration degreeTwoArena.{u} (type_of% (@exists_triple_of_max_degree_two.{u})) where
  actual := touchingActual
  bridge := Iff.rfl
  variation := ⟨@exists_triple_of_max_degree_two, constantReadout 0, degree_two_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity degreeTwoArena.Law
    touchingActual (constantReadout 0) degree_two_rejected
  dependence := touching_depends

def degreeTwoRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_triple_of_max_degree_two.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``exists_triple_of_max_degree_two "__information_unit"
  realizationName := ``degreeTwoSource
  realizationSource := none
  generated := false
  arena := .source ⟨degreeTwoArena⟩
  objectArena := .source ⟨degreeTwoArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source degreeTwoArena ⟨degreeTwoSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize graphSignature touchingActual.readout touchingActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "arg", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev touchingArena : Arena where
  signature := graphSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V}, a ≠ b → a ≠ c → b ≠ c → ¬ G.Adj a c → ¬ G.Adj b c →
      R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ {a, b, c} +
          (if G.Adj a b then 1 else 0) = G.degree a + G.degree b + G.degree c

private theorem touching_rejected : ¬ touchingArena.{u}.Law (constantReadout 0) := by
  intro h
  have hcount := h cycle.{u} (a := ULift.up 0) (b := ULift.up 2) (c := ULift.up 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : (0 : ℕ) ≠ 6) hcount

def touchingSource : Registration touchingArena.{u} (type_of% (@touching_triple.{u})) where
  actual := touchingActual
  bridge := Iff.rfl
  variation := ⟨@touching_triple, constantReadout 0, touching_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity touchingArena.Law
    touchingActual (constantReadout 0) touching_rejected
  dependence := touching_depends

def touchingRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@touching_triple.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``touching_triple "__information_unit"
  realizationName := ``touchingSource
  realizationSource := none
  generated := false
  arena := .source ⟨touchingArena⟩
  objectArena := .source ⟨touchingArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source touchingArena ⟨touchingSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize graphSignature touchingActual.readout touchingActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract the triple finset inside the cardinality observation.
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev internalArena : Arena where
  signature := graphSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V}, ¬ G.Adj a c → ¬ G.Adj b c →
      R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ {a, b, c} ≤ 1

private theorem internal_rejected : ¬ internalArena.{u}.Law (constantReadout 2) := by
  intro h
  have hcount := h cycle.{u} (a := ULift.up 0) (b := ULift.up 0) (c := ULift.up 0)
    (by decide) (by decide)
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hcount

private theorem internal_depends : ObservationalDependence graphSignature.{u} internalActual := by
  intro role
  cases role
  exact ⟨⟨ULift.{u} (Fin 7), inferInstance, inferInstance, cycle, inferInstance⟩,
    {ULift.up 0, ULift.up 1}, ∅, by decide⟩

def internalSource : Registration internalArena.{u} (type_of% (@internal_triple_le_one.{u})) where
  actual := internalActual
  bridge := Iff.rfl
  variation := ⟨@internal_triple_le_one, constantReadout 2, internal_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity internalArena.Law
    internalActual (constantReadout 2) internal_rejected
  dependence := internal_depends

def internalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@internal_triple_le_one.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``internal_triple_le_one "__information_unit"
  realizationName := ``internalSource
  realizationSource := none
  generated := false
  arena := .source ⟨internalArena⟩
  objectArena := .source ⟨internalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source internalArena ⟨internalSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize graphSignature internalActual.readout internalActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      -- Abstract the triple finset inside the cardinality observation.
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev degreeBoundsArena : Arena where
  signature := graphSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 →
      R.readout () ⟨V, inferInstance, inferInstance, G, inferInstance⟩ T ≤ 5) →
    (∀ {a b c : V}, a ≠ b → a ≠ c → b ≠ c → ¬G.Adj a c → ¬G.Adj b c →
      G.degree a + G.degree b + G.degree c ≤ 5 + (if G.Adj a b then 1 else 0)) ∧
    (G.edgeFinset.card + 3 ≤ Fintype.card V → ∀ v, G.degree v ≤ 5)

private theorem degree_bounds_rejected : ¬ degreeBoundsArena.{u}.Law (constantReadout 0) := by
  intro h
  obtain ⟨htriple, _⟩ := h cycle.{u} (fun _ _ _ => Nat.zero_le _)
  have hsum := htriple
    (a := ULift.up 0) (b := ULift.up 2) (c := ULift.up 4)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (by decide : ¬ (6 : ℕ) ≤ 5) hsum

def degreeBoundsSource :
    Registration degreeBoundsArena.{u} (type_of% (@degree_bounds_of_no_triple.{u})) where
  actual := touchingActual
  bridge := Iff.rfl
  variation := ⟨@degree_bounds_of_no_triple, constantReadout 0, degree_bounds_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity degreeBoundsArena.Law
    touchingActual (constantReadout 0) degree_bounds_rejected
  dependence := touching_depends

def degreeBoundsRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@degree_bounds_of_no_triple.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := Lean.Name.str ``degree_bounds_of_no_triple "__information_unit"
  realizationName := ``degreeBoundsSource
  realizationSource := none
  generated := false
  arena := .source ⟨degreeBoundsArena⟩
  objectArena := .source ⟨degreeBoundsArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source degreeBoundsArena ⟨degreeBoundsSource⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize graphSignature touchingActual.readout touchingActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "body", "body",
        "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Triples

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBelowCutoff
