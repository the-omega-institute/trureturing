/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaReversalWitness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Construct a connected eight-vertex graph with two degree classes and all three correlations equal to minus one. -/

import D5.S3.Combinatorics.Graph.Betweenness.BoundedGeodesics
import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal

open SimpleGraph Finset MostafaBoundedGeodesics MostafaPerfectReversal MostafaFiniteRank

namespace MostafaReversalWitness

/-- Vertices 0–2 form the triangle, 3–5 are their matched independent vertices,
and 6–7 form an edge and are joined to the independent vertices. -/
private def witnessAdj (a b : Fin 8) : Prop :=
  a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ a.val + 3 = b.val ∧ a.val < 3 ∨
    b.val + 3 = a.val ∧ b.val < 3 ∨
    3 ≤ a.val ∧ 3 ≤ b.val ∧ (6 ≤ a.val ∨ 6 ≤ b.val))

private instance : DecidableRel witnessAdj := fun a b => by
  unfold witnessAdj
  infer_instance

def graph : SimpleGraph (Fin 8) where
  Adj := witnessAdj
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := inferInstanceAs (DecidableRel witnessAdj)

private theorem graph_connected : graph.Connected := by
  have h : ∀ t : Fin 8, (firstWalkLength graph 0 t).isSome = true := by decide +kernel
  refine (connected_iff_exists_forall_reachable (G := graph)).mpr ⟨0, fun t => ?_⟩
  have ht := h t
  rw [firstWalkLength_eq] at ht
  split at ht
  · assumption
  · contradiction

private def degrees (v : Fin 8) : ℕ := if v.val < 6 then 3 else 4
private def scores (v : Fin 8) : ℚ := if v.val < 6 then 2 else 3 / 2

private theorem graph_degree : (fun v => graph.degree v) = degrees := by
  funext v
  exact (by decide +kernel : ∀ w, graph.degree w = degrees w) v

private theorem graph_score : MostafaSpearmanGraph.betweenness graph = scores := by
  funext v
  rw [← score_eq_betweenness]
  exact (by decide +kernel : ∀ w, score graph w = scores w) v

private theorem graph_reverses : Reverses graph := by
  have hc : concordant degrees scores = 0 := by decide +kernel
  have hd : discordant degrees scores = 12 := by decide +kernel
  have ht : scoreTies degrees scores = 0 := by decide +kernel
  have hu : degreeTies degrees scores = 0 := by decide +kernel
  have hdd : rankDot degrees degrees = 24 := by decide +kernel
  have hbb : rankDot scores scores = 24 := by decide +kernel
  have hdb : rankDot degrees scores = -24 := by decide +kernel
  have htau : tauDenominator degrees scores = 12 := by
    unfold tauDenominator
    rw [hc, hd, ht, hu]
    norm_num
  have hrho : spearmanDenominator degrees scores = 24 := by
    unfold spearmanDenominator
    rw [hdd, hbb]
    norm_num
  unfold Reverses
  rw [graph_degree, graph_score]
  refine ⟨by decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [gamma, tauB, spearman, hc, hd, htau, hrho, hdb]

/-- The witness attains the source correlations and gives their exact native vertex scores. -/
theorem witness :
    graph.Connected ∧ Reverses graph ∧
      ∀ v : Fin 8, graph.degree v = (if v.val < 6 then 3 else 4) ∧
        MostafaSpearmanGraph.betweenness graph v = (if v.val < 6 then 2 else 3 / 2) :=
  ⟨graph_connected, graph_reverses, fun v =>
    ⟨congrFun graph_degree v, congrFun graph_score v⟩⟩

end MostafaReversalWitness
