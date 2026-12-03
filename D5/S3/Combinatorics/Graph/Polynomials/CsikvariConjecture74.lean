/- GID: D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Maps]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.claim; result=D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.result; claim=D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.claim
   digest: A two-edge matching refutes Csikvári's permutation Tutte minimum. -/

/-
proof_shape: result: content
escape_witness: Comparing the exact permutation means of the leaf path and the two-edge matching.
admission_basis: open-problem-resolution (#38972, Refuted)
Direct frozen dependencies: none (pinned Mathlib only)
-/

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Csikvári's Conjecture 7.4

Péter Csikvári, *Around the Merino–Welsh conjecture: Improving Jackson's inequality*,
arXiv:2502.19196v2, Definition 2.1 and Conjecture 7.4 (p. 23).
-/

namespace D5.S3.Combinatorics.Graph.Polynomials.CsikvariConjecture74

open scoped BigOperators

/-- The two parts are the false and true fibers of `side`. Every edge crosses the parts. -/
private def IsBipartition {V : Type*} (G : SimpleGraph V) (side : V → Bool) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → side v ≠ side w

private def activeCount {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) (part : Bool)
    (rank : V ≃ Fin n) : ℕ :=
  (Finset.univ.filter fun v => side v = part ∧
    ∀ w, G.Adj v w → rank w < rank v).card

local instance {n : ℕ} : Fintype (Equiv.Perm (Fin n)) := fintypePerm

/-- Definition 2.1 evaluated in the rationals. As `π` ranges over all permutations,
`label.trans π` ranges over every bijection from the vertices to the ranks exactly once.
The monomials use natural powers, so a part with zero active vertices contributes `1`
even when its evaluation base is `0`. -/
private def permutationTutte {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool)
    (label : V ≃ Fin n) (x y : ℚ) : ℚ :=
  (∑ π : Equiv.Perm (Fin n),
    x ^ activeCount G side false (label.trans π) *
    y ^ activeCount G side true (label.trans π)) / (n.factorial : ℚ)

private theorem activeCount_relabel {V W : Type*} [Fintype V] [Fintype W]
    {n : ℕ} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sideV : V → Bool) (sideW : W → Bool) (e : V ≃ W)
    (adj : ∀ v w, G.Adj v w ↔ H.Adj (e v) (e w))
    (side : ∀ v, sideV v = sideW (e v)) (part : Bool)
    (rankV : V ≃ Fin n) (rankW : W ≃ Fin n) (rank : ∀ v, rankV v = rankW (e v)) :
    activeCount G sideV part rankV = activeCount H sideW part rankW := by
  unfold activeCount
  apply Finset.card_bijective e e.bijective
  intro v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, side, rank, adj]
  exact and_congr_right (fun _ =>
    (e.surjective.forall (p := fun w => H.Adj (e v) w → rankW w < rankW (e v))).symm)

/-- A relabeling preserving edges and the bipartition preserves every evaluation. The initial
labels on the two graphs can be chosen independently. -/
private theorem permutationTutte_relabel {V W : Type*} [Fintype V] [Fintype W]
    {n : ℕ} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sideV : V → Bool) (sideW : W → Bool) (e : V ≃ W)
    (adj : ∀ v w, G.Adj v w ↔ H.Adj (e v) (e w))
    (side : ∀ v, sideV v = sideW (e v))
    (labelV : V ≃ Fin n) (labelW : W ≃ Fin n) (x y : ℚ) :
    permutationTutte G sideV labelV x y = permutationTutte H sideW labelW x y := by
  let shift := labelW.symm.trans (e.symm.trans labelV)
  let orders := Equiv.equivCongr shift.symm (Equiv.refl (Fin n))
  unfold permutationTutte
  congr 1
  refine Fintype.sum_equiv orders _ _ (fun π => ?_)
  have count (part : Bool) :=
    activeCount_relabel G H sideV sideW e adj side part (labelV.trans π)
      (labelW.trans (orders π)) (by intro v; simp [orders, shift, Equiv.equivCongr])
  rw [count false, count true]

private noncomputable def objective {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) (side : V → Bool) (label : V ≃ Fin n) : ℚ :=
  letI : DecidableRel G.Adj := fun v w => Classical.propDecidable (G.Adj v w)
  permutationTutte G side label 2 0 * permutationTutte G side label 0 2

private theorem objective_eq {V : Type*} [Fintype V] {n : ℕ}
    (G : SimpleGraph V) [d : DecidableRel G.Adj] (side : V → Bool) (label : V ≃ Fin n) :
    objective G side label = permutationTutte G side label 2 0 *
      permutationTutte G side label 0 2 := by
  have h : (fun v w => Classical.propDecidable (G.Adj v w)) = d := Subsingleton.elim _ _
  unfold objective
  rw [h]

private def leafAdj {V : Type*} (G : SimpleGraph V) : V ⊕ V → V ⊕ V → Prop
  | .inl v, .inl w => G.Adj v w
  | .inl v, .inr w => v = w
  | .inr v, .inl w => v = w
  | .inr _, .inr _ => False

/-- Keep all old edges and attach one new leaf to each original vertex. -/
private def attachLeaves {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj := leafAdj G
  symm := by
    constructor
    intro v w h
    cases v <;> cases w
    · exact h.symm
    · exact Eq.symm h
    · exact Eq.symm h
    · exact h
  loopless := by
    constructor
    intro v
    cases v with
    | inl v => exact G.irrefl
    | inr _ => exact id

private instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (attachLeaves G).Adj :=
  fun v w => match v, w with
    | .inl v, .inl w => inferInstanceAs (Decidable (G.Adj v w))
    | .inl v, .inr w => inferInstanceAs (Decidable (v = w))
    | .inr v, .inl w => inferInstanceAs (Decidable (v = w))
    | .inr _, .inr _ => inferInstanceAs (Decidable False)

private def leafSide {V : Type*} (side : V → Bool) : V ⊕ V → Bool
  | .inl v => side v
  | .inr v => !(side v)

private theorem leafBipartition {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (h : IsBipartition G side) : IsBipartition (attachLeaves G) (leafSide side) := by
  intro v w hvw
  cases v <;> cases w
  · exact h hvw
  · exact (show _ from hvw) ▸ (by simp [leafSide])
  · exact (show _ from hvw) ▸ (by simp [leafSide])
  · exact False.elim hvw

private theorem leafNoIsolated {V : Type*} (G : SimpleGraph V) :
    ∀ v, ∃ w, (attachLeaves G).Adj v w
  | .inl v => ⟨.inr v, rfl⟩
  | .inr v => ⟨.inl v, rfl⟩

private abbrev Core (k : ℕ) := Fin k ⊕ Fin k

private abbrev Vertex (k : ℕ) := Core k ⊕ Core k

private def coreSide {k : ℕ} : Core k → Bool
  | .inl _ => false
  | .inr _ => true

/-- The old copies of the two core parts retain their sides and the leaves switch sides. -/
private def proposedSide (k : ℕ) : Vertex k → Bool := leafSide coreSide

/-- The proposed graph is precisely the leaf attachment of the complete bipartite core. -/
private def proposed (k : ℕ) : SimpleGraph (Vertex k) :=
  attachLeaves (completeBipartiteGraph (Fin k) (Fin k))

private instance (k : ℕ) : DecidableRel (proposed k).Adj :=
  letI : DecidableRel (completeBipartiteGraph (Fin k) (Fin k)).Adj :=
    fun v w => inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))
  inferInstanceAs (DecidableRel (attachLeaves (completeBipartiteGraph (Fin k) (Fin k))).Adj)

private def vertexLabel (k : ℕ) : Vertex k ≃ Fin (4 * k) :=
  ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by omega))

/-- The leaf attachment of two vertices with empty adjacency has precisely two disjoint edges. -/
private def twoEdges : SimpleGraph (Vertex 1) := attachLeaves (⊥ : SimpleGraph (Core 1))

private instance : DecidableRel twoEdges.Adj :=
  inferInstanceAs (DecidableRel (attachLeaves (⊥ : SimpleGraph (Core 1))).Adj)

private theorem twoEdgesBipartite : IsBipartition twoEdges (proposedSide 1) := by
  apply leafBipartition
  intro _ _ h
  exact False.elim h

/-- The original comparison is with every bipartite graph on `4 * k` vertices with no isolates.
The two fibers of `side` specify the comparison graph's bipartition. -/
def claim : Prop :=
  ∀ k : ℕ,
    ∀ (G : SimpleGraph (Fin (4 * k))) (side : Fin (4 * k) → Bool),
      IsBipartition G side →
      (∀ v, ∃ w, G.Adj v w) →
      objective (proposed k) (proposedSide k) (vertexLabel k) ≤
        objective G side (Equiv.refl _)

private theorem proposedFactors :
    permutationTutte (proposed 1) (proposedSide 1) (vertexLabel 1) 2 0 = 7 / 6 ∧
    permutationTutte (proposed 1) (proposedSide 1) (vertexLabel 1) 0 2 = 7 / 6 := by
  decide +kernel

private theorem twoEdgesFactors :
    permutationTutte twoEdges (proposedSide 1) (vertexLabel 1) 2 0 = 1 ∧
    permutationTutte twoEdges (proposedSide 1) (vertexLabel 1) 0 2 = 1 := by
  decide +kernel

theorem result : ¬ claim := by
  intro h
  let label := vertexLabel 1
  let matching := twoEdges.comap label.symm
  let matchingSide := proposedSide 1 ∘ label.symm
  have bipartite : IsBipartition matching matchingSide := fun _ _ edge =>
    twoEdgesBipartite edge
  have noIsolates : ∀ v, ∃ w, matching.Adj v w := by
    intro v
    obtain ⟨w, hw⟩ := leafNoIsolated (⊥ : SimpleGraph (Core 1)) (label.symm v)
    exact ⟨label w, by simpa [matching, twoEdges] using hw⟩
  have relabel (x y : ℚ) : permutationTutte twoEdges (proposedSide 1) label x y =
      permutationTutte matching matchingSide (Equiv.refl _) x y :=
    permutationTutte_relabel twoEdges matching _ _ label
      (by simp [matching]) (by simp [matchingSide]) label (Equiv.refl _) x y
  have bound := h 1 matching matchingSide bipartite noIsolates
  rw [objective_eq, objective_eq, ← relabel, ← relabel,
    proposedFactors.1, proposedFactors.2, twoEdgesFactors.1, twoEdgesFactors.2] at bound
  exact (by decide +kernel : ¬ (7 / 6 : ℚ) * (7 / 6) ≤ 1 * 1) bound

end D5.S3.Combinatorics.Graph.Polynomials.CsikvariConjecture74
