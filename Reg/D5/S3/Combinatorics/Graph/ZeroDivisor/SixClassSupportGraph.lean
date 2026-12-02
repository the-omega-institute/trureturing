import D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Tactic.NormNum

/-! Source-bound observations of the graph's supports and maximal independent sets. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph

open _root_.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev Weights := Σ _ : ℕ, Σ _ : ℕ, ℕ

private abbrev vertex (p : Weights) := Vertex p.1 p.2.1 p.2.2

private abbrev graph (p : Weights) := H p.1 p.2.1 p.2.2

private abbrev fixture : Weights := ⟨1, 1, 2⟩

private def single : vertex fixture := Sum.inr ⟨0, ⟨0, by decide⟩⟩

private def secondSingle : vertex fixture := Sum.inr ⟨1, ⟨0, by decide⟩⟩

private abbrev observation (State Output : Weights → Type) : Signature where
  Params := Weights
  State := State
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := Output
  Anchor := Empty
  finiteAnchor := inferInstance

private abbrev pairParameters (Output : Type) : Signature where
  Params := Σ _ : ℕ, ℕ
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Output
  Anchor := Empty
  finiteAnchor := inferInstance

namespace Adjacency

private abbrev signature := observation vertex (fun _ => Finset (Fin 3))

private def actual : Realization signature :=
  realize signature (fun _ _ x => support x) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b c : ℕ} (u v : Vertex a b c),
    (H a b c).Adj u v ↔ Disjoint (R.readout () ⟨a, b, c⟩ u) (support v)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  apply (graph fixture).irrefl (v := single)
  apply (h single single).mpr
  change Disjoint (∅ : Finset (Fin 3)) (support single)
  simp

def evidence : Registration arena (type_of% @adj_iff_disjoint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@adj_iff_disjoint, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨fixture, single, secondSingle, ?_⟩
    change support single ≠ support secondSingle
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@adj_iff_disjoint) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.adj_iff_disjoint.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.Adjacency.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => support x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Adjacency

namespace MaximalSets

private abbrev signature := observation (fun _ => Fin 3) (fun p => Set (vertex p))

private def actual : Realization signature :=
  realize signature (fun _ p i => starVertices p.1 p.2.1 p.2.2 i) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b c : ℕ} (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c) (T : Set (Vertex a b c)),
    Maximal (H a b c).IsIndepSet T ↔ T = pairVertices a b c ∨ ∃ i, T = R.readout () ⟨a, b, c⟩ i

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hm := (maximal_independent_iff (by decide) (by decide) (by decide) (starVertices 1 1 2 0)).mpr
    (Or.inr ⟨0, rfl⟩)
  have hs : single ∈ starVertices 1 1 2 0 := rfl
  rcases (h (by decide) (by decide) (by decide) _).mp hm with he | ⟨i, he⟩
  · have hPair : single ∈ pairVertices 1 1 2 := he ▸ hs
    obtain ⟨_, hEq⟩ := hPair
    exact Sum.inl_ne_inr hEq
  · change starVertices 1 1 2 0 = (∅ : Set (Vertex 1 1 2)) at he
    have hEmpty : single ∈ (∅ : Set (Vertex 1 1 2)) := he ▸ hs
    exact hEmpty

def evidence : Registration arena (type_of% @maximal_independent_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@maximal_independent_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨fixture, 0, 1, ?_⟩
    intro h
    have hs : single ∈ starVertices 1 1 2 0 := rfl
    change starVertices 1 1 2 0 = starVertices 1 1 2 1 at h
    have ht : single ∈ starVertices 1 1 2 1 := h ▸ hs
    exact (by decide : (0 : Fin 3) ≠ 1) ht

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@maximal_independent_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.maximal_independent_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.MaximalSets.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p i => starVertices p.1 p.2.1 p.2.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg", "arg", "body", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MaximalSets

namespace Claw

private abbrev embedding (p : Weights) := SimpleGraph.starGraph (0 : Fin 4) ↪g graph p

private abbrev signature := observation embedding (fun _ => Fin 4 → Finset (Fin 3))

private def actual : Realization signature :=
  realize signature (fun _ _ e => clawSupports e) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => ∅) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (a b c : ℕ) (_ha : 1 ≤ a) (_hab : a ≤ b) (_hbc : b ≤ c)
    (_hne : (a, b, c) ≠ (1, 1, 1)),
    ∃ e : SimpleGraph.starGraph (0 : Fin 4) ↪g H a b c,
      R.readout () ⟨a, b, c⟩ e = ![{1}, {0}, {0, 2}, {0, 2}]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hProfile⟩ := h 1 1 2 (by decide) (by decide) (by decide) (by decide)
  exact (by decide : (∅ : Finset (Fin 3)) ≠ {1}) (congrFun hProfile 0)

private def swapLeaves :
    SimpleGraph.starGraph (0 : Fin 4) ↪g SimpleGraph.starGraph (0 : Fin 4) where
  toEmbedding := (Equiv.swap (1 : Fin 4) 2).toEmbedding
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

def evidence : Registration arena (type_of% @induced_claw) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@induced_claw, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    obtain ⟨e, hProfile⟩ := induced_claw 1 1 2 (by decide) (by decide) (by decide) (by decide)
    refine ⟨fixture, e, e.comp swapLeaves, ?_⟩
    intro h
    have hs : swapLeaves 1 = 2 := by decide
    have he : clawSupports e 1 = clawSupports e (swapLeaves 1) := congrFun h 1
    rw [hs, hProfile] at he
    exact (by decide : ({0} : Finset (Fin 3)) ≠ {0, 2}) he

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@induced_claw) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.induced_claw.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.Claw.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ e => clawSupports e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Claw

namespace DominationPolynomial

private abbrev signature := pairParameters (Polynomial ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p a => independentDominationPolynomial (H a p.1 p.2))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0 : Polynomial ℕ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {b c a : ℕ} (_ha : 0 < a) (_hb : 0 < b) (_hc : 0 < c),
    R.readout () ⟨b, c⟩ a =
      Polynomial.X ^ (a * b + a * c + b * c) + Polynomial.X ^ (a + a * b + a * c) +
        Polynomial.X ^ (b + a * b + b * c) + Polynomial.X ^ (c + a * c + b * c)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h := h (a := 1) (b := 1) (c := 1) (by decide) (by decide) (by decide)
  have h := congrArg (fun f : Polynomial ℕ => f.coeff 3) h
  change (0 : ℕ) = ((Polynomial.X : Polynomial ℕ) ^ 3 + Polynomial.X ^ 3 +
    Polynomial.X ^ 3 + Polynomial.X ^ 3).coeff 3 at h
  norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow] at h

def evidence : Registration arena (type_of% @independent_domination_polynomial) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@independent_domination_polynomial, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨1, 1⟩, 1, 2, ?_⟩
    intro h
    change independentDominationPolynomial (H 1 1 1) =
      independentDominationPolynomial (H 2 1 1) at h
    rw [independent_domination_polynomial (by decide) (by decide) (by decide),
      independent_domination_polynomial (by decide) (by decide) (by decide)] at h
    have h := congrArg (fun f : Polynomial ℕ => f.coeff 3) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow] at h

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@independent_domination_polynomial) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.independent_domination_polynomial.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.DominationPolynomial.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p a => independentDominationPolynomial (H a p.1 p.2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end DominationPolynomial

namespace WellCovered

private abbrev signature := observation (fun p => Set (vertex p)) (fun _ => ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ T => T.ncard) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {a b c : ℕ} (_ha : 0 < a) (_hab : a ≤ b) (_hbc : b ≤ c),
      (∀ T U : Set (Vertex a b c), Maximal (H a b c).IsIndepSet T →
        Maximal (H a b c).IsIndepSet U → R.readout () ⟨a, b, c⟩ T = U.ncard) ↔
        a = 1 ∧ b = 1 ∧ c = 1

private theorem pair_ncard_pos : 0 < (pairVertices 1 1 1).ncard := by
  apply (Set.ncard_pos).mpr
  exact ⟨Sum.inl ⟨0, ⟨0, by decide⟩⟩, ⟨_, rfl⟩⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h := (h (a := 1) (b := 1) (c := 1) (by decide) le_rfl le_rfl).mpr ⟨rfl, rfl, rfl⟩
  have hm : Maximal (H 1 1 1).IsIndepSet (pairVertices 1 1 1) :=
    (maximal_independent_iff (by decide) (by decide) (by decide) _).mpr (Or.inl rfl)
  exact (Nat.ne_of_gt pair_ncard_pos) (h _ _ hm hm).symm

def evidence : Registration arena (type_of% @well_covered_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@well_covered_iff, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨1, 1, 1⟩, pairVertices 1 1 1, ∅, ?_⟩
    change (pairVertices 1 1 1).ncard ≠ (∅ : Set (Vertex 1 1 1)).ncard
    simpa only [Set.ncard_empty] using Nat.ne_of_gt pair_ncard_pos

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@well_covered_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.well_covered_iff.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.WellCovered.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ T => T.ncard) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end WellCovered

namespace PrimeShape

private abbrev signature := pairParameters (Polynomial ℕ)

private def actual : Realization signature :=
  realize signature (fun _ p a => independentDominationPolynomial (H (a - 1) (p.1 - 1) (p.2 - 1)))
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (0 : Polynomial ℕ)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {q r p : ℕ} (_hp : p.Prime) (_hq : q.Prime) (_hr : r.Prime)
      (_hpq : p < q) (_hqr : q < r),
    let D := R.readout () ⟨q, r⟩ p
    ¬ coeffUnimodal D ∧
      (coeffWeakLogConcave D ↔
        (r - 1) + 2 ≠ (p - 1) * (q - 1) ∧
          (p - 1) * (q - 1) + 2 ≠ r - 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h := h (p := 2) (q := 3) (r := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  apply h.1
  change coeffUnimodal (0 : Polynomial ℕ)
  exact ⟨0, Nat.zero_le _, by simp, by simp⟩

def evidence : Registration arena (type_of% @prime_triple_independent_domination_shape) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@prime_triple_independent_domination_shape, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j h => (h (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := by
    intro _
    refine ⟨⟨5, 7⟩, 2, 3, ?_⟩
    intro h
    change independentDominationPolynomial (H 1 4 6) =
      independentDominationPolynomial (H 2 4 6) at h
    rw [independent_domination_polynomial (by decide) (by decide) (by decide),
      independent_domination_polynomial (by decide) (by decide) (by decide)] at h
    have h := congrArg (fun f : Polynomial ℕ => f.coeff 11) h
    norm_num [Polynomial.coeff_add, Polynomial.coeff_X_pow] at h

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@prime_triple_independent_domination_shape) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.prime_triple_independent_domination_shape.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph.PrimeShape.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p a => independentDominationPolynomial (H (a - 1) (p.1 - 1) (p.2 - 1))) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PrimeShape

end

end Reg.D5.S3.Combinatorics.Graph.ZeroDivisor.SixClassSupportGraph
