import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression
import Reg.Support.DependentFamily

/-! Source-bound cost observations for the reduced prime-quotient programs. -/

namespace Reg.D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression

open _root_.D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.checkUnivs false

noncomputable section

universe u v

private abbrev Index := ULift.{u} Unit
private abbrev Factor := ULift.{v} Unit
private def quotient : SimpleGraph Index.{u} := ⊥
private def factors (_ : Index.{u}) : SimpleGraph Factor.{v} := ⊥
private instance : DecidableRel quotient.{u}.Adj := fun _ _ => isFalse id
private instance : ∀ i, DecidableRel (factors.{u, v} i).Adj := fun _ _ _ => isFalse id

private abbrev allSingleton (_ : Index.{u}) : Prop := True
private instance : DecidablePred allSingleton.{u} := fun _ => isTrue trivial
private instance : IsEmpty (Nontrivial allSingleton.{u}) := ⟨fun x => x.property trivial⟩
private instance : Unique (Singleton allSingleton.{u}) where
  default := ⟨ULift.up (), trivial⟩
  uniq x := Subtype.ext (Subsingleton.elim x.val _)

private theorem quotient_connected : quotient.{u}.Connected where
  preconnected a b := (Subsingleton.elim a b) ▸ SimpleGraph.Reachable.rfl

private theorem metric_feasible (m : Mask allSingleton.{u}) (x : Margins allSingleton.{u} 0) :
    metricFeasible quotient.{u} allSingleton.{u} m x :=
  fun _ _ _ => Nat.zero_le _

private theorem adjacency_feasible (m : Mask allSingleton.{u}) (x : Margins allSingleton.{u} 0) :
    feasible quotient.{u} allSingleton.{u} (.adjacency (fun _ => 0)) m x :=
  ⟨fun _ _ _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _⟩

private theorem singleton_cost (s : Bool) (x : Margins allSingleton.{u} 0) :
    assignmentCost allSingleton.{u} (fun _ => s)
      (childCost allSingleton.{u} factors.{u, v} (k := 0)) x = (s.toNat : ℕ∞) := by
  unfold assignmentCost
  have h : (∑ u : Nontrivial allSingleton.{u},
      childCost allSingleton.{u} factors.{u, v} (k := 0) u (x u true).val (x u false).val) = 0 :=
    Finset.sum_of_isEmpty _
  rw [h, add_zero]
  simp

namespace Budget

private abbrev Parameters :=
  Σ (I : Type u) (_finI : Fintype I) (T : I → Prop) (_decT : DecidablePred T) (k : ℕ)
    (V : I → Type v) (H : ∀ i, SimpleGraph (V i))
    (_decV : ∀ i, DecidableEq (V i)) (_decH : ∀ i, DecidableRel (H i).Adj), Margins T k

private abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := Mask p.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ∞
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (p : Parameters.{u, v}) (m : Mask p.2.2.1) : ℕ∞ :=
  let ⟨I, finI, T, decT, k, V, H, decV, decH, x⟩ := p
  @assignmentCost I finI T decT k m (@childCost I T k V H decV decH) x

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p m => observe p m) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  let x : Margins allSingleton.{u} 0 := fun _ _ => 0
  refine ⟨⟨Index.{u}, inferInstance, allSingleton.{u}, inferInstance, 0, fun _ => Factor.{v},
    factors.{u, v}, fun _ => inferInstance, inferInstance, x⟩, (fun _ => false), (fun _ => true), ?_⟩
  change assignmentCost allSingleton.{u} (fun _ => false)
      (childCost allSingleton.{u} factors.{u, v} (k := 0)) x ≠
    assignmentCost allSingleton.{u} (fun _ => true)
      (childCost allSingleton.{u} factors.{u, v} (k := 0)) x
  rw [singleton_cost, singleton_cost]
  decide

namespace Adjacency

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} [finI : Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (T : I → Prop) [decT : DecidablePred T] {k : ℕ} (m : Mask T)
    {V : I → Type v} (H : ∀ i, SimpleGraph (V i)) [decV : ∀ i, DecidableEq (V i)]
    [decH : ∀ i, DecidableRel (H i).Adj] (target : Bool → Fin (k + 1)) (B : ℕ),
    (∃ x : Margins T k, feasible G T (.adjacency target) m x ∧
      R.readout () ⟨I, finI, T, decT, k, V, H, decV, decH, x⟩ m ≤ (B : ℕ∞)) ↔
    (∃ y : Coordinates T k, feasible G T (.adjacency target) m (extend G T (.adjacency target) m y) ∧
      assignmentCost T m (childCost T H (k := k)) (extend G T (.adjacency target) m y) ≤ (B : ℕ∞))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have law := h quotient.{u} allSingleton.{u} (k := 0) (fun _ => false) factors.{u, v}
    (fun _ => 0) 0
  obtain ⟨_, _, impossible⟩ := law.mpr ⟨fun _ => 0, adjacency_feasible _ _, by
    rw [singleton_cost]
    decide⟩
  exact (by decide : ¬ (⊤ : ℕ∞) ≤ (0 : ℕ∞)) impossible

def family : Registration arena.{u, v} (type_of% @adjacency_budget_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjacency_budget_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjacency_budget_iff.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression.adjacency_budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression.Budget.Adjacency.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p m => observe p m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression
    definition := none
    coordinates := #[0, 5, 7, 9, 10, 15]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Adjacency

namespace Metric

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} [finI : Fintype I] [DecidableEq I] (G : SimpleGraph I)
    [DecidableRel G.Adj] (T : I → Prop) [decT : DecidablePred T] {k : ℕ} (m : Mask T)
    {V : I → Type v} (H : ∀ i, SimpleGraph (V i)) [decV : ∀ i, DecidableEq (V i)]
    [decH : ∀ i, DecidableRel (H i).Adj] (_hc : G.Connected) (B : ℕ),
    (∃ x : Margins T k, metricFeasible G T m x ∧
      R.readout () ⟨I, finI, T, decT, k, V, H, decV, decH, x⟩ m ≤ (B : ℕ∞)) ↔
    (∃ y : Coordinates T k, metricFeasible G T m (extend G T (.metric : Program k) m y) ∧
      assignmentCost T m (childCost T H (k := k)) (extend G T (.metric : Program k) m y) ≤ (B : ℕ∞))

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have law := h quotient.{u} allSingleton.{u} (k := 0) (fun _ => false) factors.{u, v}
    quotient_connected 0
  obtain ⟨_, _, impossible⟩ := law.mpr ⟨fun _ => 0, metric_feasible _ _, by
    rw [singleton_cost]
    decide⟩
  exact (by decide : ¬ (⊤ : ℕ∞) ≤ (0 : ℕ∞)) impossible

def family : Registration arena.{u, v} (type_of% @metric_budget_iff.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@metric_budget_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@metric_budget_iff.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression.metric_budget_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression.Budget.Metric.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p m => observe p m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression
    definition := none
    coordinates := #[0, 5, 7, 9, 10, 15]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "fn", "arg", "arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Metric

end Budget

private theorem infimum_singleton_cost {A : Type*} (x : A) (s : Bool)
    (cost : A → ℕ∞) (h : ∀ a, cost a = (s.toNat : ℕ∞)) :
    (⨅ a, cost a) = (s.toNat : ℕ∞) :=
  le_antisymm ((iInf_le cost x).trans_eq (h x)) (le_iInf fun a => (h a).ge)

namespace OptimumAdjacency

private abbrev Parameters :=
  Σ (I : Type u) (_finI : Fintype I) (_decI : DecidableEq I) (G : SimpleGraph I)
    (_decG : DecidableRel G.Adj) (T : I → Prop) (_decT : DecidablePred T) (k : ℕ)
    (V : I → Type v) (H : ∀ i, SimpleGraph (V i))
    (_decV : ∀ i, DecidableEq (V i))
    (_decH : ∀ i, DecidableRel (H i).Adj), Bool → Fin (k + 1)

private abbrev signature : Signature where
  Params := Parameters.{u, v}
  State p := Mask p.2.2.2.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ∞
  Anchor := Empty
  finiteAnchor := inferInstance

private def observe (p : Parameters.{u, v}) (m : Mask p.2.2.2.2.2.1) : ℕ∞ :=
  let ⟨I, finI, decI, G, decG, T, decT, k, V, H, decV, decH, target⟩ := p
  @fullOptimum I finI decI G decG T decT k (.adjacency target) m
    (@childCost I T k V H decV decH)

private def actual : Realization signature.{u, v} :=
  realize signature (fun _ p m => observe p m) (fun e => nomatch e)

private def rejected : Realization signature.{u, v} :=
  realize signature (fun _ _ _ => ⊤) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u, v}
  Law R := ∀ {I : Type u} [finI : Fintype I] [decI : DecidableEq I] (G : SimpleGraph I)
    [decG : DecidableRel G.Adj] (T : I → Prop) [decT : DecidablePred T] {k : ℕ} (m : Mask T)
    {V : I → Type v} (H : ∀ i, SimpleGraph (V i)) [decV : ∀ i, DecidableEq (V i)]
    [decH : ∀ i, DecidableRel (H i).Adj] (target : Bool → Fin (k + 1)),
    R.readout () ⟨I, finI, decI, G, decG, T, decT, k, V, H, decV, decH, target⟩ m =
      normalizedOptimum G T (.adjacency target) m (childCost T H (k := k))

private theorem singleton_readout (s : Bool) :
    observe ⟨Index.{u}, inferInstance, inferInstance, quotient.{u},
      inferInstance, allSingleton.{u}, inferInstance, 0, fun _ => Factor.{v}, factors.{u, v},
      fun _ => inferInstance, inferInstance, fun _ => 0⟩ (fun _ => s) = (s.toNat : ℕ∞) := by
  unfold observe
  unfold fullOptimum
  exact infimum_singleton_cost ⟨fun _ _ => 0, adjacency_feasible _ _⟩ s _ fun x =>
    singleton_cost s x.val

private theorem dependence : ObservationalDependence signature.{u, v} actual := by
  intro _
  refine ⟨⟨Index.{u}, inferInstance, inferInstance, quotient.{u},
      inferInstance, allSingleton.{u}, inferInstance, 0, fun _ => Factor.{v}, factors.{u, v},
      fun _ => inferInstance, inferInstance, fun _ => 0⟩, (fun _ => false), (fun _ => true), ?_⟩
  simp only [actual, realize, singleton_readout]
  decide

private theorem rejected_law : ¬ arena.{u, v}.Law rejected := by
  intro h
  have law := h quotient.{u} allSingleton.{u} (k := 0) (fun _ => false) factors.{u, v}
    (fun _ => 0)
  change (⊤ : ℕ∞) = normalizedOptimum quotient.{u} allSingleton.{u}
    (.adjacency (fun _ => (0 : Fin 1))) (fun _ => false)
    (childCost allSingleton.{u} factors.{u, v}) at law
  rw [← adjacency_optimum_eq] at law
  exact (by decide : (⊤ : ℕ∞) ≠ ((false.toNat : ℕ) : ℕ∞)) (law.trans (singleton_readout false))

def family : Registration arena.{u, v} (type_of% @adjacency_optimum_eq.{u, v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adjacency_optimum_eq, rejected, rejected_law⟩
  sensitivity := ⟨fun role => ⟨rejected, fun other h => (h (Subsingleton.elim other role)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@adjacency_optimum_eq.{u, v}) (Realization signature.{u, v}) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression.adjacency_optimum_eq.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression.OptimumAdjacency.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p m => observe p m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression
    definition := none
    coordinates := #[0, 3, 5, 7, 9, 10, 13]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OptimumAdjacency

end

end Reg.D5.S3.Combinatorics.Graph.Distances.PrimeQuotientMarginCompression
