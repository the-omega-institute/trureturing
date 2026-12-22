/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaCoverExact
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Relate the finite cover check to the strict candidate inequality. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaCover

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic MostafaSubdivision

namespace MostafaLeaf

set_option maxHeartbeats 1000000 in
theorem finiteGuard_candidate {k : ℕ} {c : Code k (k+1)} (hg : finiteGuard c) :
    Candidate c := by
  let := codeOrder c
  have hscore : MostafaBoundedGeodesics.score c.graph =
      MostafaSpearmanGraph.betweenness c.graph :=
    funext (MostafaBoundedGeodesics.score_eq_betweenness c.graph)
  unfold finiteGuard at hg
  rw [hscore] at hg
  obtain ⟨hreach,hn,hn',hk,hcore,hint,hnd,hdiag,hdis,hlen,hr⟩ := hg
  have hconn : c.graph.Connected := by
    refine { preconnected := ?_, nonempty := Fintype.card_pos_iff.mp (by omega) }
    intro s t
    by_contra h
    have he := hreach s t
    rw [MostafaBoundedGeodesics.firstWalkLength_eq, ite_eq_right h] at he
    exact Bool.noConfusion he
  exact ⟨hconn,hn,hn',hk,hcore,hint,fun i => ⟨hnd i,hdiag i⟩,
    fun i j hij => List.disjoint_left.mpr (hdis i j hij),hlen,hr⟩

/-- The existing guard tests exactly the original candidate restrictions. -/
theorem finiteGuard_iff_candidate {k : ℕ} {c : Code k (k+1)} :
    finiteGuard c ↔ Candidate c :=
  ⟨finiteGuard_candidate, candidate_guard⟩

set_option maxHeartbeats 1000000 in
theorem coverCheck_iff :
    coverCheck = true ↔ ∀ k (c : Code k (k+1)), Candidate c →
      4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  constructor
  · exact strict_candidates_of_coverCheck
  · intro h
    apply List.all_eq_true.mpr
    intro k _
    apply List.all_eq_true.mpr
    intro c _
    by_cases hg : finiteGuard c
    · have hp := h k.val c (finiteGuard_candidate hg)
      have hguard : decide (finiteGuard c) = true := decide_eq_true hg
      simp only [checkCode,hguard,Bool.not_true,Bool.false_or,decide_eq_true_eq]
      exact hp
    · simp [checkCode,hg]

end MostafaLeaf
