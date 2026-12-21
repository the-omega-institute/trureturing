/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Assemble the arbitrary-graph bound from four representative score lists. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.ScoreTransfer
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbitUse
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.ProblemThree

open SimpleGraph MostafaSubdivision MostafaLeaf MostafaLeafless
open MostafaPerfectReversal MostafaSpearmanGraph

namespace MostafaFinal

/-- Strict score obligations on connected decodings of the supplied keys. -/
def ScoresOn (k : ℕ) (keys : List (List ℕ)) : Prop :=
  ∀ c ∈ keys.filterMap (decodeKey k), c.graph.Connected →
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c

theorem scoresOn_perm {k : ℕ} {a b : List (List ℕ)} (h : a.Perm b) :
    ScoresOn k a ↔ ScoresOn k b := by
  unfold ScoresOn
  constructor
  · intro hs c hc
    exact hs c ((h.filterMap (decodeKey k)).mem_iff.mpr hc)
  · intro hs c hc
    exact hs c ((h.filterMap (decodeKey k)).mem_iff.mp hc)

set_option maxRecDepth 32768 in
theorem orbitCover3_tail_explicit :
    (orbitCover 3).tail = explicitOrbitKeys3.tail.filterMap (decodeKey 3) := by
  rw [orbitCover3_explicit]
  rfl

theorem orbitCover3_cons :
    orbitCover 3 = representative :: (explicitOrbitKeys3.tail.filterMap (decodeKey 3)) := by
  cases h : orbitCover 3 with
  | nil =>
    have hh := orbitCoverThree_head
    simp [h] at hh
  | cons c cs =>
    have hc : c = representative := by simpa [h] using orbitCoverThree_head
    have hs : cs = explicitOrbitKeys3.tail.filterMap (decodeKey 3) := by
      simpa only [h, List.tail_cons] using orbitCover3_tail_explicit
    rw [hc, hs]

theorem strict_residual3_of_scores (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (c : Code 3 4) (hc : Candidate c) (hm : c ∈ residualCoreCover 3) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  obtain ⟨r, hr, hrc, ⟨e⟩⟩ := candidate_has_orbitCover hc hm
  rw [orbitCover3_cons] at hr
  rcases List.mem_cons.mp hr with h | h
  · subst r
    exact strict_of_iso hrc e (fastCheckCode_sound connected_sample hrc)
  · exact strict_of_iso hrc e (h3 r h hrc.1)

theorem strict_residual5_of_scores (h5 : ScoresOn 5 explicitOrbitKeys5)
    (c : Code 5 6) (hc : Candidate c) (hm : c ∈ residualCoreCover 5) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  obtain ⟨r, hr, hrc, ⟨e⟩⟩ := candidate_has_orbitCover hc hm
  rw [orbitCover5_explicit] at hr
  exact strict_of_iso hrc e (h5 r hr hrc.1)

set_option maxHeartbeats 1000000 in
theorem coverCheck_of_four_scores
    (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (h4 : ScoresOn 4 packedInputKeys4)
    (h5 : ScoresOn 5 explicitOrbitKeys5)
    (h6 : ScoresOn 6 packedInputKeys6) :
    coverCheck = true := by
  apply coverCheck_iff.mpr
  intro k c hc
  obtain ⟨r, hr, hrc, ⟨e⟩⟩ := candidate_has_cover hc
  apply strict_of_iso hrc e
  by_cases hs : skipCode r = true
  · exact fastCheckCode_sound (fastCheckCode_of_skipCode r hs) hrc
  have hm : r ∈ residualCoreCover k := by
    rw [residualCoreCover_eq_filter]
    exact List.mem_filter.mpr ⟨hr, by simp [hs]⟩
  have hk : k ≤ 6 := hc.2.2.2.1
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk' with h | h | h | h | h | h | h <;> subst k
  · exact fastCheckCode_sound (List.all_eq_true.mp start_zero r hr) hrc
  · exact fastCheckCode_sound (List.all_eq_true.mp start_one r hr) hrc
  · exact fastCheckCode_sound (List.all_eq_true.mp start_two r hr) hrc
  · exact strict_residual3_of_scores h3 r hrc hm
  · exact strict_residual4_of_scores r hm hrc.1 h4
  · exact strict_residual5_of_scores h5 r hrc hm
  · exact strict_residual6_of_scores r hm hrc.1 h6

/-- Full endpoint, conditional only on the four explicit representative score lists. -/
theorem mostafa_problem_3_of_four_scores
    (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (h4 : ScoresOn 4 packedInputKeys4)
    (h5 : ScoresOn 5 explicitOrbitKeys5)
    (h6 : ScoresOn 6 packedInputKeys6) :
    ∀ n : ℕ, 10 ≤ n →
      let D := canonicalBarbell n
      let bound := (10 - (n : ℝ)) / ((n : ℝ) - 2)
      let dD := fun v => D.degree v
      let bD := betweenness D
      D.Connected ∧ D.edgeFinset.card = n + 1 ∧
        (∃ u v, MostafaBarbell.TriangleBarbell D u v) ∧
        0 < (concordant dD bD : ℝ) + discordant dD bD ∧
        gamma dD bD = bound ∧
        ∀ (V : Type u) [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj],
          Fintype.card V = n → G.Connected → G.edgeFinset.card = n + 1 →
          let d := fun v => G.degree v
          let b := betweenness G
          0 < (concordant d b : ℝ) + discordant d b ∧
            bound ≤ gamma d b ∧
            (gamma d b = bound ↔ Nonempty (G ≃g D)) ∧
            ((∃ v, G.degree v = 1) → bound < gamma d b) :=
  MostafaProblem3.mostafa_problem_3 (coverCheck_of_four_scores h3 h4 h5 h6)

end MostafaFinal
