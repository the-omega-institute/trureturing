import D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readouts for pair families, active triples, and the admissible fault count. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open _root_.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)
open LeanInformationAudit
open Finset

namespace pairMembership

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Fin n)) (fun n => Finset (Edge n))

def observe : (i : Unit) → (n : ℕ) → Finset (Fin n) → Finset (Edge n) :=
  fun _ _ T => pairs T

def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {T : Finset (Fin n)} {e : Edge n},
    e ∈ R.readout () n T ↔ e.val ⊆ T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let e : Edge 2 := ⟨{0, 1}, by decide⟩
  exact notMem_empty e ((h (T := univ) (e := e)).mpr (subset_univ _))

def family : Registration arena (type_of% (@mem_pairs)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mem_pairs, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    refine ⟨2, ∅, univ, ?_⟩
    intro h
    change pairs (∅ : Finset (Fin 2)) = pairs univ at h
    have hc := congrArg Finset.card h
    simp only [card_pairs] at hc
    change 0 = 1 at hc
    omega

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mem_pairs) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mem_pairs "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end pairMembership

namespace pairCardinality

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (ℕ) (fun n => Finset (Fin n)) (fun _ => ℕ)

def observe : (i : Unit) → (p : signature.Params) → signature.State p → signature.Output i p :=
  fun _ _ T => T.card.choose 2

def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (T : Finset (Fin n)),
    (pairs T).card = R.readout () n T

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h0 := h (Finset.univ : Finset (Fin 2))
  have h1 := card_pairs (Finset.univ : Finset (Fin 2))
  rw [h1] at h0
  change 1 = 0 at h0
  exact (by decide : ¬ (1 : ℕ) = 0) h0

def family : Registration arena (type_of% (@card_pairs)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_pairs, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨2, ∅, Finset.univ, by
      change (∅ : Finset (Fin 2)).card.choose 2 ≠ (Finset.univ : Finset (Fin 2)).card.choose 2
      decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_pairs) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``card_pairs "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end pairCardinality

/-- Understating the available middle vertices changes the residual budget.
This family distinguishes budgets zero and two for both triple thresholds. -/
private def threeEdges : Finset (Edge 6) :=
  {⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{3, 4}, by decide⟩}

private theorem threeEdges_feasible {threshold : ℕ} (ht : 1 ≤ threshold) :
    TripleFeasible threeEdges threshold 2 := by
  intro T _ hact
  obtain ⟨e, he⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < threshold) hact)
  obtain ⟨heX, heT⟩ := mem_filter.mp he
  have hproper : residual threeEdges T ⊂ threeEdges := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
    intro h
    have hem : e ∈ residual threeEdges T := h.symm ▸ heX
    have hd := (mem_filter.mp hem).2
    obtain ⟨v, hv⟩ := card_pos.mp (by rw [e.property]; decide)
    exact Finset.disjoint_left.mp hd hv (heT hv)
  have hcard := card_lt_card hproper
  have h3 : threeEdges.card = 3 := by decide
  omega

private theorem threeEdges_not_feasible {threshold : ℕ} (ht : threshold ≤ 2) :
    ¬ TripleFeasible threeEdges threshold 0 := by
  intro h
  have hactive : 2 ≤ (threeEdges.filter fun e => e.val ⊆ {0, 1, 2}).card := by decide
  have hbound := h {0, 1, 2} (by decide) (ht.trans hactive)
  change 1 ≤ 0 at hbound
  omega

namespace outerTripleLaw

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def observe : Unit → Unit → ℕ → ℕ :=
  fun _ _ n => commonNeighborCount n

def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 5 ≤ n → ∀ (X : Finset (Edge n)) {k r : ℕ},
    k + 1 + r = R.readout () () n → (OuterShortest X k ↔ TripleFeasible X 1 r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hkr : 0 + 1 + 2 = commonNeighborCount 6 := by decide
  have hpath := (outer_shortest_bridge (by decide) threeEdges hkr).mpr
    (threeEdges_feasible (by decide))
  have hfalse := (h (by decide) threeEdges (k := 0) (r := 0) (by decide)).mp hpath
  exact threeEdges_not_feasible (by decide) hfalse

def family : Registration arena (type_of% (@outer_shortest_bridge)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@outer_shortest_bridge, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), 5, 6, by change commonNeighborCount 5 ≠ commonNeighborCount 6; decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@outer_shortest_bridge) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``outer_shortest_bridge "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end outerTripleLaw

namespace mutualTripleLaw

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def observe : Unit → Unit → ℕ → ℕ :=
  fun _ _ n => commonNeighborCount n

def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 5 ≤ n → ∀ (X : Finset (Edge n)) {k r : ℕ},
    k + 1 + r = R.readout () () n → (MutualShortest X k ↔ TripleFeasible X 2 r)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hkr : 0 + 1 + 2 = commonNeighborCount 6 := by decide
  have hpath := (mutual_shortest_bridge (by decide) threeEdges hkr).mpr
    (threeEdges_feasible (by decide))
  have hfalse := (h (by decide) threeEdges (k := 0) (r := 0) (by decide)).mp hpath
  exact threeEdges_not_feasible (by decide) hfalse

def family : Registration arena (type_of% (@mutual_shortest_bridge)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@mutual_shortest_bridge, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), 5, 6, by change commonNeighborCount 5 ≠ commonNeighborCount 6; decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mutual_shortest_bridge) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``mutual_shortest_bridge "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end mutualTripleLaw

namespace parameters

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => ℕ)

def observe : (i : Unit) → (p : signature.Params) → signature.State p → signature.Output i p :=
  fun _ _ n => commonNeighborCount n

def actual : Realization signature :=
  realize signature observe (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n r : ℕ}, 7 ≤ n → 2 * r + 3 ≤ n →
    let k := commonNeighborCount n - 1 - r
    k + 1 + r = R.readout () () n ∧ 1 ≤ k ∧ n ≤ 2 * k + 5 ∧ k < commonNeighborCount n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have he := (h (n := 7) (r := 0) (by decide) (by decide)).1
  change 6 = 0 at he
  exact (by decide : ¬ (6 : ℕ) = 0) he

def family : Registration arena (type_of% (@high_fault_parameters)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@high_fault_parameters, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    exact ⟨(), 7, 8, by change commonNeighborCount 7 ≠ commonNeighborCount 8; decide⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@high_fault_parameters) (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``high_fault_parameters "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature observe (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end parameters

end Reg.D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
