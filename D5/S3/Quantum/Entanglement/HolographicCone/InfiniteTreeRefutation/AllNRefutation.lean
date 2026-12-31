/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/AllNRefutation
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/AllNRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Finite graph extreme rays without tree or forest realizations for every N at least six. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.TripleGraphLift
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.ColorProfileTransfer
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteGraphRealization
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteGraphRealization
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteScope
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.FiniteScope
public import D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.MinCutSubspace
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.MinCutSubspace

/-! Finite graph extreme rays without tree or forest realizations for every N at least six. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.longLine.maxLineLength 140

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation


/-- The invariant carries a genuine finite graph and the full SAC rigidity. -/
structure InductiveWitness (N : ℕ) where
  graph : GraphModel N
  vertex : Fin graph.numVerts
  unique : ∀ v, graph.label v = some (Fin.last N) ↔ v = vertex
  positive : IsNowhereZero N (entropy graph)
  rigid : CoarseRigid (coarseProfile (entropy graph))
  no_tree : ¬ HasFiniteTreeRealization N (entropy graph)

noncomputable def six_witness : InductiveWitness 6 :=
  ⟨six_seed,10,six_seed_unique,six_seed_positive,six_seed_rigid,six_seed_no_tree⟩

noncomputable def seven_witness : InductiveWitness 7 :=
  ⟨seven_seed,11,seven_seed_unique,seven_seed_positive,seven_seed_rigid,seven_seed_no_tree⟩

theorem last_singleton_proper {N : ℕ} (h : 1 ≤ N) :
    ({Fin.last N} : Finset (Fin (N+1))) ≠ Finset.univ := by
  intro he
  have hc := congrArg Finset.card he
  simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Three-leaf splitting advances the unchanged invariant by two parties. -/
noncomputable def InductiveWitness.step {N : ℕ} (W : InductiveWitness N) (hN : 1 ≤ N) :
    InductiveWitness (N+2) := by
  have hw : 0 < entropy W.graph {Fin.last N} :=
    W.positive _ (Finset.singleton_nonempty _) (last_singleton_proper hN)
  have hew : coarseProfile (entropy W.graph) ∅ true = entropy W.graph {Fin.last N} := by simp [coarseProfile]
  let G' := tripleSplitGraph W.graph W.vertex W.unique hw
  have hs := coarseProfile_sac (entropy_fullSAC W.graph)
  have hw' : 0 < coarseProfile (entropy W.graph) ∅ true := by simpa [coarseProfile] using hw
  refine ⟨G', Fin.natAdd W.graph.numVerts (2 : Fin 3), ?_, ?_, ?_, ?_⟩
  · exact tripleSplitGraph_unique_last W.graph W.vertex W.unique hw
  · apply triplePositive_nowhereZero (N := N)
    change TriplePositive (splitProfile (entropy (tripleSplitGraph W.graph W.vertex W.unique hw)))
    rw [tripleSplitGraph_profile, ← hew]
    exact triple_positive _ hs (coarseProfile_positive W.positive) hw'
  · apply fullRigid_coarseRigid
    apply tripleRigid_fullRigid (N := N)
    change TripleRigid (splitProfile (entropy (tripleSplitGraph W.graph W.vertex W.unique hw)))
    rw [tripleSplitGraph_profile, ← hew]
    exact triple_preserves_rigidity _ hs W.rigid
  · exact tripleSplitGraph_no_tree W.graph W.vertex W.unique hw W.no_tree

/-- Both parities start from proved finite graphs; each step is the graph functor. -/
theorem all_N_ge_6_witness : ∀ N : ℕ, 6 ≤ N → Nonempty (InductiveWitness N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h6 : N = 6
    · subst N; exact ⟨six_witness⟩
    by_cases h7 : N = 7
    · subst N; exact ⟨seven_witness⟩
    have hn : 6 ≤ N-2 := by omega
    obtain ⟨W⟩ := ih (N-2) (by omega) hn
    have he : N-2+2 = N := by omega
    exact he ▸ ⟨W.step (by omega)⟩

/-- A graph-model statement, retaining the original HEC definition verbatim. -/
public theorem all_N_ge_6_graphModel_extreme_ray_no_tree : ∀ N : ℕ, 6 ≤ N →
    ∃ G : GraphModel N, IsNowhereZero N (entropy G) ∧
      IsExtremeRayHEC N (entropy G) ∧ ¬ HasFiniteTreeRealization N (entropy G) := by
  intro N hN
  obtain ⟨W⟩ := all_N_ge_6_witness N hN
  exact ⟨W.graph,W.positive,coarseRigid_extreme W.graph W.rigid,W.no_tree⟩

/-- Every N≥6 has a nowhere-zero holographic extreme ray with no finite tree.
The extra boundary color is the purifier, exactly as in the established model. -/
public theorem all_N_ge_6_extreme_ray_no_tree : ∀ N : ℕ, 6 ≤ N →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : HolographicGraph N V),
      (∀ A : Finset (Fin (N+1)), A.Nonempty → A ≠ Finset.univ → 0 < entropy G A) ∧
      IsExtremeRayHEC N (entropy G) ∧ ¬ HasFiniteTreeRealization N (entropy G) := by
  intro N hN
  obtain ⟨G,hp,he,hn⟩ := all_N_ge_6_graphModel_extreme_ray_no_tree N hN
  exact ⟨Fin G.numVerts,inferInstance,inferInstance,HolographicGraph.ofModel G,hp,he,hn⟩

/-- Disconnected finite forests and zero-capacity tree topologies are excluded. -/
public theorem all_N_ge_6_extreme_ray_no_forest : ∀ N : ℕ, 6 ≤ N →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : HolographicGraph N V),
      IsNowhereZero N (entropy G) ∧ IsExtremeRayHEC N (entropy G) ∧
      ¬ HasFiniteForestRealization N (entropy G) := by
  intro N hN
  obtain ⟨V,fi,de,G,hp,he,hn⟩ := all_N_ge_6_extreme_ray_no_tree N hN
  exact ⟨V,fi,de,G,hp,he,fun hf => hn ((finiteForest_iff_finiteTree _).mp hf)⟩

/-- The published unweakened C3 tree assertion is false at every N≥6. -/
public theorem all_N_ge_6_refutation : ∀ N : ℕ, 6 ≤ N → ¬ TreeTopologyConjecture N := by
  intro N hN h
  obtain ⟨G,hp,he,hn⟩ := all_N_ge_6_graphModel_extreme_ray_no_tree N hN
  exact hn (h (entropy G) hp he)

public theorem all_N_ge_6_C3_refutation : ∀ N : ℕ, 6 ≤ N → ¬ TreeTopologyConjecture N :=
  all_N_ge_6_refutation

/-- C4 uses equality of the actual spans of the complete min-cut S-cells. -/
public theorem all_N_ge_6_C4_refutation : ∀ N : ℕ, 6 ≤ N →
    ¬ TreeMinCutSubspaceConjecture N := by
  intro N hN
  obtain ⟨W⟩ := all_N_ge_6_witness N hN
  apply extreme_no_tree_refutes_C4 W.graph (coarseRigid_extreme W.graph W.rigid)
  · exact ⟨{Fin.last N},W.positive _ (Finset.singleton_nonempty _)
      (last_singleton_proper (by omega))⟩
  · exact W.no_tree

/-- The stronger conjecture allowing all finite positive-support forests. -/
public def ForestTopologyConjecture (N : ℕ) : Prop :=
  ∀ S : Finset (Fin (N+1)) → ℝ, IsNowhereZero N S → IsExtremeRayHEC N S →
    HasFiniteForestRealization N S

public theorem all_N_ge_6_forest_refutation : ∀ N : ℕ, 6 ≤ N → ¬ ForestTopologyConjecture N := by
  intro N hN h
  obtain ⟨V,fi,de,G,hp,he,hn⟩ := all_N_ge_6_extreme_ray_no_forest N hN
  exact hn (h (entropy G) hp he)

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation
