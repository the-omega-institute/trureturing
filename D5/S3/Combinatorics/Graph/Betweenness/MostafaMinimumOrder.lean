/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaMinimumOrder
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Determine the attained minimum order in Mostafa's Problem 4 for two degree values. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaSmallGraphs
import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal

/-! The exact minimum combines the catalogued lower bound with a construction
on eight vertices. The construction is the concrete input to the bounded
geodesic checker, with its finite checks used in the attainment proof. -/

open SimpleGraph MostafaPerfectReversal MostafaBoundedGeodesics MostafaFiniteRank

namespace MostafaMinimumOrder

/-- Match the triangle on 0–2 to the independent triple on 3–5, and join
that triple to both endpoints of the edge on 6–7. -/
def attainmentAdj (a b : Fin 8) : Prop :=
  a ≠ b ∧ ((a.val < 3 ∧ b.val < 3) ∨ a.val + 3 = b.val ∧ a.val < 3 ∨
    b.val + 3 = a.val ∧ b.val < 3 ∨
    3 ≤ a.val ∧ 3 ≤ b.val ∧ (6 ≤ a.val ∨ 6 ≤ b.val))

instance : DecidableRel attainmentAdj := fun a b => by
  unfold attainmentAdj
  infer_instance

/-- The concrete input to the geodesic checker in the attainment proof. -/
def attainmentGraph : SimpleGraph (Fin 8) where
  Adj := attainmentAdj
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel attainmentGraph.Adj := inferInstanceAs (DecidableRel attainmentAdj)

/-- The native minimum-order graph is connected and attains all three perfect reversals. -/
theorem attainment_graph_connected_reverses :
    attainmentGraph.Connected ∧ Reverses attainmentGraph := by
  have hreach : ∀ t : Fin 8, (firstWalkLength attainmentGraph 0 t).isSome = true := by
    decide +kernel
  have hconn : attainmentGraph.Connected := by
    refine (connected_iff_exists_forall_reachable (G := attainmentGraph)).mpr ⟨0, fun t => ?_⟩
    have ht := hreach t
    rw [firstWalkLength_eq] at ht
    split at ht
    · assumption
    · contradiction
  let degrees (v : Fin 8) : ℕ := if v.val < 6 then 3 else 4
  let scores (v : Fin 8) : ℚ := if v.val < 6 then 2 else 3 / 2
  have hdegree : (fun v => attainmentGraph.degree v) = degrees := by
    have h : ∀ v, attainmentGraph.degree v = degrees v := by
      dsimp only [degrees]
      decide +kernel
    exact funext h
  have hscore : MostafaSpearmanGraph.betweenness attainmentGraph = scores := by
    have h : ∀ v, score attainmentGraph v = scores v := by
      dsimp only [scores]
      decide +kernel
    exact funext fun v => (score_eq_betweenness attainmentGraph v).symm.trans (h v)
  have hc : concordant degrees scores = 0 := by dsimp only [degrees, scores]; decide +kernel
  have hd : discordant degrees scores = 12 := by dsimp only [degrees, scores]; decide +kernel
  have ht : scoreTies degrees scores = 0 := by dsimp only [degrees, scores]; decide +kernel
  have hu : degreeTies degrees scores = 0 := by dsimp only [degrees, scores]; decide +kernel
  have hdd : rankDot degrees degrees = 24 := by dsimp only [degrees]; decide +kernel
  have hbb : rankDot scores scores = 24 := by dsimp only [scores]; decide +kernel
  have hdb : rankDot degrees scores = -24 := by dsimp only [degrees, scores]; decide +kernel
  have htau : tauDenominator degrees scores = 12 := by
    unfold tauDenominator
    rw [hc, hd, ht, hu]
    norm_num
  have hrho : spearmanDenominator degrees scores = 24 := by
    unfold spearmanDenominator
    rw [hdd, hbb]
    norm_num
  have hreverse : Reverses attainmentGraph := by
    unfold Reverses
    rw [hdegree, hscore]
    refine ⟨by dsimp only [degrees]; decide +kernel, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [gamma, tauB, spearman, hc, hd, htau, hrho, hdb]
  exact ⟨hconn, hreverse⟩

/-- The minimum order is eight for connected graphs with two degree values and
all three nondegenerate source correlations equal to minus one. -/
theorem minimum_order :
    (∀ {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → Reverses G → 8 ≤ Fintype.card V) ∧
    (∃ G : SimpleGraph (Fin 8),
      letI := Classical.decRel G.Adj
      G.Connected ∧ Reverses G) := by
  constructor
  · intro V _ _ G _ hG h
    by_contra! hn
    obtain ⟨x, y, hd, hb⟩ := MostafaSmallGraphs.exists_nondiscordant G hG hn h.1
    exact (not_lt_of_ge hb) (strict_cross_class _ _ h.2.2.1 h.2.2.2.2.2.1 hd)
  · obtain ⟨hconn, hreverse⟩ := attainment_graph_connected_reverses
    refine ⟨attainmentGraph, hconn, ?_⟩
    have he : Classical.decRel attainmentGraph.Adj =
        (inferInstance : DecidableRel attainmentGraph.Adj) :=
      Subsingleton.elim _ _
    exact he.symm ▸ hreverse

end MostafaMinimumOrder
