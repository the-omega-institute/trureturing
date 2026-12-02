/- GID: D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/GraphModel
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/GraphModel
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Finite weighted graph models and their entropy cone predicates. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card

/-! Finite weighted graph models, cut entropies and holographic extreme rays. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

/-- Finite weighted graph with a surjective partial boundary labeling. -/
public structure GraphModel (N : ℕ) where
  numVerts : ℕ
  w : Fin numVerts → Fin numVerts → ℝ
  nonneg : ∀ u v, 0 ≤ w u v
  symm : ∀ u v, w u v = w v u
  diag : ∀ u, w u u = 0
  label : Fin numVerts → Option (Fin (N + 1))
  appears : ∀ p, ∃ v, label v = some p

/-- The capacity of the cut with side `A`. -/
@[expose] public def cutCost {N : ℕ} (G : GraphModel N) (A : Finset (Fin G.numVerts)) : ℝ :=
  ∑ u ∈ A, ∑ v ∈ Aᶜ, G.w u v

@[expose] public def cutFeasible {N : ℕ} (G : GraphModel N)
    (X : Finset (Fin (N + 1))) (A : Finset (Fin G.numVerts)) : Prop :=
  ∀ v p, G.label v = some p → (v ∈ A ↔ p ∈ X)

@[expose] public noncomputable def feasible {N : ℕ} (G : GraphModel N) (X : Finset (Fin (N + 1))) :
    Finset (Finset (Fin G.numVerts)) := by
  classical
  exact Finset.univ.filter (cutFeasible G X)

private theorem mem_feasible {N : ℕ} {G : GraphModel N} {X : Finset (Fin (N + 1))}
    {A : Finset (Fin G.numVerts)} : A ∈ feasible G X ↔ cutFeasible G X A := by
  simp [feasible]

private theorem feasible_nonempty {N : ℕ} (G : GraphModel N) (X : Finset (Fin (N + 1))) :
    (feasible G X).Nonempty := by
  refine ⟨Finset.univ.filter (fun v => ∃ p ∈ X, G.label v = some p), mem_feasible.mpr ?_⟩
  intro v p hp
  simp [hp]

/-- The minimum cost among cuts that respect all boundary labels. -/
@[expose] public noncomputable def entropy {N : ℕ} (G : GraphModel N)
    (X : Finset (Fin (N + 1))) : ℝ :=
  (feasible G X).inf' (by exact feasible_nonempty G X) (cutCost G)

@[expose] public def support {N : ℕ} (G : GraphModel N) : SimpleGraph (Fin G.numVerts) where
  Adj u v := 0 < G.w u v
  symm := ⟨fun {u v} h => by simpa only [G.symm v u] using h⟩
  loopless := ⟨fun u => by simp [G.diag]⟩

/-- The positive-capacity edges are contained in a tree on the same vertices. -/
@[expose] public def IsTreeModel {N : ℕ} (G : GraphModel N) : Prop :=
  ∃ T : SimpleGraph (Fin G.numVerts), T.IsTree ∧ support G ≤ T

/-- A vector arises as the entropy of a finite graph model. -/
@[expose] public def IsHolographicVector (N : ℕ) (S : Finset (Fin (N + 1)) → ℝ) : Prop :=
  ∃ G : GraphModel N, ∀ X, entropy G X = S X

/-- Every nonempty proper coalition has strictly positive entropy. -/
@[expose] public def IsNowhereZero (N : ℕ) (S : Finset (Fin (N + 1)) → ℝ) : Prop :=
  ∀ X, X.Nonempty → X ≠ Finset.univ → 0 < S X

/-- Every decomposition into holographic vectors is along the same ray. -/
@[expose] public def IsExtremeRayHEC (N : ℕ) (S : Finset (Fin (N + 1)) → ℝ) : Prop :=
  IsHolographicVector N S ∧
    ∀ S₁ S₂, IsHolographicVector N S₁ → IsHolographicVector N S₂ →
      (∀ X, S X = S₁ X + S₂ X) →
      ∃ c₁ ≥ 0, ∃ c₂ ≥ 0, (∀ X, S₁ X = c₁ * S X) ∧ (∀ X, S₂ X = c₂ * S X)

end D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
