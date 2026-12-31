/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/MinCutSubspace
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/MinCutSubspace
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: The original C4 assertion about min-cut subspaces is refuted at every party number at least six. -/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteGraphRealization
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.MinCutCell

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.MinCutCell
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteGraphRealization

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Scaling
import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CutTheory

/-! Strict min-cut subspaces and the tree conjecture. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

public section

/-- The S-cell of a topological colored graph and its exact min-cut structure:
all positive-support-preserving weights with precisely the same minimizing cuts. -/
def minCutSCell {N : ℕ} (G : GraphModel N) : Set (Finset (Fin (N + 1)) → ℝ) :=
  { S | ∃ W : Weighting G, SameMinCutCell G W ∧ entropy W.graph = S }

/-- The original min-cut subspace definition: the linear span of the S-cell. -/
noncomputable def minCutSubspace {N : ℕ} (G : GraphModel N) :
    Submodule ℝ (Finset (Fin (N + 1)) → ℝ) := Submodule.span ℝ (minCutSCell G)

/-- C4 at N parties: every topological graph and realizable min-cut structure
has the same min-cut subspace as a finite graph with tree topology. -/
def TreeMinCutSubspaceConjecture (N : ℕ) : Prop :=
  ∀ G : GraphModel N, ∃ T : GraphModel N, IsTreeModel T ∧ minCutSubspace T = minCutSubspace G

theorem entropy_mem_minCutSubspace {N : ℕ} (G : GraphModel N) :
    entropy G ∈ minCutSubspace G := by
  apply Submodule.subset_span
  exact ⟨Weighting.original G,sameMinCutCell_original G,rfl⟩

/-- For a genuine holographic extreme ray, its entire min-cut subspace is its line. -/
theorem extreme_minCutSubspace {N : ℕ} (G : GraphModel N)
    (he : IsExtremeRayHEC N (entropy G)) :
    minCutSubspace G = Submodule.span ℝ {entropy G} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro S ⟨W,hw,rfl⟩
    obtain ⟨c,_,hc⟩ := sameCell_entropy_on_ray G W hw he
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c,funext fun X => (hc X).symm⟩
  · apply Submodule.span_le.mpr
    intro S hS
    have heq : S = entropy G := Set.mem_singleton_iff.mp hS
    subst S
    exact entropy_mem_minCutSubspace G

/-- A nonzero coordinate in the span must occur in at least one S-cell vector. -/
theorem exists_SCell_nonzero {N : ℕ} (G : GraphModel N)
    (S : Finset (Fin (N + 1)) → ℝ) (hS : S ∈ minCutSubspace G)
    (X : Finset (Fin (N + 1))) (hX : S X ≠ 0) :
    ∃ R ∈ minCutSCell G, R X ≠ 0 := by
  classical
  by_contra h
  have hz : ∀ R ∈ minCutSCell G, R X = 0 := by simpa only [not_exists,not_and,not_not] using h
  have hs : S X = 0 := by
    clear hX
    change S ∈ Submodule.span ℝ (minCutSCell G) at hS
    induction hS using Submodule.span_induction with
    | mem R hR => exact hz R hR
    | zero => rfl
    | add R T _ _ hr ht => simp only [Pi.add_apply,hr,ht,add_zero]
    | smul c R _ hr => simp only [Pi.smul_apply,smul_eq_mul,hr,mul_zero]
  exact hX hs

/-- A tree with the same min-cut subspace as a nowhere-zero extreme ray
would realize that ray after positive rescaling of an S-cell representative. -/
theorem tree_sameSubspace_realizes {N : ℕ} (G T : GraphModel N)
    (he : IsExtremeRayHEC N (entropy G)) (hp : ∃ X, 0 < entropy G X)
    (ht : IsTreeModel T) (hs : minCutSubspace T = minCutSubspace G) :
    HasFiniteTreeRealization N (entropy G) := by
  obtain ⟨X,hX⟩ := hp
  have hm : entropy G ∈ minCutSubspace T := by rw [hs]; exact entropy_mem_minCutSubspace G
  obtain ⟨R,hR,hrX⟩ := exists_SCell_nonzero T (entropy G) hm X (ne_of_gt hX)
  have hline : R ∈ Submodule.span ℝ {entropy G} := by
    rw [← extreme_minCutSubspace G he,← hs]
    exact Submodule.subset_span hR
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hline
  obtain ⟨W,hw,hWR⟩ := hR
  have hpos : 0 < R X := by
    have hn : 0 ≤ R X := by rw [← hWR]; exact entropy_nonneg X
    exact lt_of_le_of_ne hn (Ne.symm hrX)
  have hcX : c * entropy G X = R X := congrFun hc X
  have hcpos : 0 < c := by
    by_contra h
    have hh : c * entropy G X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hX.le
    linarith only [hcX,hpos,hh]
  have htree : IsTreeModel W.graph := by
    obtain ⟨K,hK,hsub⟩ := ht
    exact ⟨K,hK,by rw [hw.1]; exact hsub⟩
  refine ⟨scaleGraph W.graph c⁻¹ (inv_pos.mpr hcpos).le,tree_scale _ _ _ htree,?_⟩
  intro Y
  rw [entropy_scale,hWR,← hc]
  change c⁻¹ * (c * entropy G Y) = entropy G Y
  rw [← mul_assoc,inv_mul_cancel₀ (ne_of_gt hcpos),one_mul]

/-- A finite graph extreme ray without a tree refutes the original C4 subspace
assertion, rather than merely its special case C3. -/
theorem extreme_no_tree_refutes_C4 {N : ℕ} (G : GraphModel N)
    (he : IsExtremeRayHEC N (entropy G)) (hp : ∃ X, 0 < entropy G X)
    (hn : ¬ HasFiniteTreeRealization N (entropy G)) :
    ¬ TreeMinCutSubspaceConjecture N := by
  intro h
  obtain ⟨T,ht,hs⟩ := h G
  exact hn (tree_sameSubspace_realizes G T he hp ht hs)

end
end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
