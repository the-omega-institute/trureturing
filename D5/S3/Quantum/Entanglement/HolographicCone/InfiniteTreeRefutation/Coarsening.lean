/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Coarsening
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Coarsening
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Surjective boundary recoloring preserves finite tree models. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel

/-! Surjective boundary recoloring preserves finite tree models. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
open scoped BigOperators

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

/-- Recoloring changes only the partial boundary labels. -/
noncomputable abbrev recolor {M N : ℕ} (G : GraphModel M)
    (φ : Fin (M + 1) → Fin (N + 1)) (hφ : Function.Surjective φ) : GraphModel N where
  numVerts := G.numVerts
  w := G.w
  nonneg := G.nonneg
  symm := G.symm
  diag := G.diag
  label v := (G.label v).map φ
  appears p := by
    obtain ⟨q, rfl⟩ := hφ p
    obtain ⟨v, hv⟩ := G.appears q
    exact ⟨v, by simp [hv]⟩

/-- The exact inverse image of a coalition under the color quotient. -/
def pullbackCoalition {M N : ℕ} (φ : Fin (M + 1) → Fin (N + 1))
    (X : Finset (Fin (N + 1))) : Finset (Fin (M + 1)) :=
  Finset.univ.filter fun p => φ p ∈ X

theorem recolor_feasible {M N : ℕ} (G : GraphModel M)
    (φ : Fin (M + 1) → Fin (N + 1)) (hφ : Function.Surjective φ)
    (X : Finset (Fin (N + 1))) (A : Finset (Fin G.numVerts)) :
    cutFeasible (recolor G φ hφ) X A ↔ cutFeasible G (pullbackCoalition φ X) A := by
  constructor
  · intro h v p hp
    have he : (recolor G φ hφ).label v = some (φ p) := by simp [hp]
    simpa only [pullbackCoalition, Finset.mem_filter, Finset.mem_univ, true_and] using h v (φ p) he
  · intro h v p hp
    change (G.label v).map φ = some p at hp
    cases hv : G.label v with
    | none => simp [hv] at hp
    | some q =>
      have he : φ q = p := by simpa [hv] using hp
      subst p
      have hq := h v q hv
      simpa only [pullbackCoalition, Finset.mem_filter, Finset.mem_univ, true_and] using hq

/-- Coarsening preserves every cut value and hence its exact minimum. -/
theorem entropy_recolor {M N : ℕ} (G : GraphModel M)
    (φ : Fin (M + 1) → Fin (N + 1)) (hφ : Function.Surjective φ)
    (X : Finset (Fin (N + 1))) :
    entropy (recolor G φ hφ) X = entropy G (pullbackCoalition φ X) := by
  have hf : feasible (recolor G φ hφ) X = feasible G (pullbackCoalition φ X) := by
    ext A
    simpa only [feasible, Finset.mem_filter, Finset.mem_univ, true_and] using
      recolor_feasible G φ hφ X A
  unfold entropy
  simp only [hf]
  rfl

/-- The same witnessing tree works after every surjective color quotient. -/
theorem tree_recolor {M N : ℕ} (G : GraphModel M)
    (φ : Fin (M + 1) → Fin (N + 1)) (hφ : Function.Surjective φ)
    (ht : IsTreeModel G) : IsTreeModel (recolor G φ hφ) := ht

/-- Any non-tree coarse vector obstructs every vector mapping to it. -/
theorem no_tree_of_coarsening {M N : ℕ}
    (φ : Fin (M + 1) → Fin (N + 1)) (hφ : Function.Surjective φ)
    (S : Finset (Fin (M + 1)) → ℝ) (R : Finset (Fin (N + 1)) → ℝ)
    (hR : ∀ X, S (pullbackCoalition φ X) = R X)
    (hn : ¬ ∃ G : GraphModel N, IsTreeModel G ∧ ∀ X, entropy G X = R X) :
    ¬ ∃ G : GraphModel M, IsTreeModel G ∧ ∀ X, entropy G X = S X := by
  rintro ⟨G, ht, hG⟩
  apply hn
  refine ⟨recolor G φ hφ, tree_recolor G φ hφ ht, ?_⟩
  intro X
  rw [entropy_recolor, hG, hR]

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
