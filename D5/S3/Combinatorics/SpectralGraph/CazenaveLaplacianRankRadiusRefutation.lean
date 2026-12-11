/- GID: D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.claim; result=D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.result; claim=D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.claim
   digest: A depth-four 27-ary tree refutes Cazenave Table 1 row 38. -/

import D5.S3.Combinatorics.SpectralGraph.CazenaveRandicRadiusRefutation
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
The ordinary Laplacian of the shared labeled tree has a one-dimensional kernel.
-/

open Matrix Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.SpectralGraph.CazenaveLaplacianRankRadiusRefutation

open CazenaveRandicSpectralBound (adjEig)

open CazenaveRandicRadiusRefutation (finTree finTree_properties)

/-- Real matrix rank of the ordinary, unnormalized Laplacian. -/
noncomputable def lapRank {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (G.lapMatrix ℝ).rank

/-- Table 1 row 38 on the labeled vertex types used by the source's Lean corpus. -/
def claim : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 2))) [DecidableRel G.Adj],
    G.Connected →
      (lapRank G : ℝ) ≤ (adjEig G 0) ^ (2 + G.radius.toNat)

private theorem finTree_rank (hc : finTree.Connected) : lapRank finTree = 551880 := by
  classical
  let : Subsingleton finTree.ConnectedComponent :=
    hc.preconnected.subsingleton_connectedComponent
  have hker := finTree.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
  have hone : Fintype.card finTree.ConnectedComponent = 1 :=
    Fintype.card_eq_one_of_forall_eq (i := finTree.connectedComponentMk 0)
      (fun _ => Subsingleton.elim _ _)
  rw [hone] at hker
  have hr := (finTree.lapMatrix ℝ).toLin'.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← hker] at hr
  change Module.finrank ℝ (finTree.lapMatrix ℝ).toLin'.range = _
  omega

/-- The labeled word tree refutes Table 1 row 38 (#2547129). -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨htree, hradius, heig⟩ := finTree_properties
  have hm := h 551879 finTree htree.connected
  rw [finTree_rank htree.connected, heig, hradius] at hm
  exact (not_le_of_gt (show (9 : ℝ)^6 < 551880 by norm_num)) hm

end D5.S3.Combinatorics.SpectralGraph.CazenaveLaplacianRankRadiusRefutation
