/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/FinalCore
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Assemble the arbitrary-graph bound from four representative score lists. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.ScoreTransfer
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.ScorePredicate
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbitUse
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.ProblemThree
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaOrbitScoresK6
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.Orbit5Full

open SimpleGraph MostafaSubdivision MostafaLeaf MostafaLeafless
open MostafaPerfectReversal MostafaSpearmanGraph MostafaK4Gap MostafaOrbitScores

namespace MostafaFinal

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem strict_residual3_of_scores (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (c : Code 3 4) (hc : Candidate c) (hm : c ∈ residualCoreCover 3) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  obtain ⟨r, hr, hrc, ⟨e⟩⟩ := candidate_has_orbitCover hc hm
  have hkeys : orbitKeys 3 = explicitOrbitKeys3 := by decide +kernel
  have hdecode : decodeKey 3 (serialCode representative) = some representative :=
    decodeKey_serial representative (by decide) (by decide +kernel)
  have hcons : explicitOrbitKeys3.filterMap (decodeKey 3) =
      representative :: (explicitOrbitKeys3.tail.filterMap (decodeKey 3)) := by
    change (serialCode representative :: explicitOrbitKeys3.tail).filterMap (decodeKey 3) = _
    rw [List.filterMap_cons, hdecode] <;> rfl
  rw [orbitCover, hkeys, hcons] at hr
  rcases List.mem_cons.mp hr with h | h
  · subst r
    exact strict_of_iso hrc e (fastCheckCode_sound mostafaConnectedSample hrc)
  · exact strict_of_iso hrc e (h3 r h hrc.1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem strict_residual5_of_scores (h5 : ScoresOn 5 explicitOrbitKeys5)
    (c : Code 5 6) (hc : Candidate c) (hm : c ∈ residualCoreCover 5) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  obtain ⟨r, hr, hrc, ⟨e⟩⟩ := candidate_has_orbitCover hc hm
  have hkeys : orbitKeys 5 = explicitOrbitKeys5 := by decide +kernel
  rw [orbitCover, hkeys] at hr
  exact strict_of_iso hrc e (h5 r hr hrc.1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem coverCheck_of_residual_scores
    (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (h4 : ScoresOn 4 exportedKeys4)
    (h5 : ∀ r : Code 5 6, Candidate r → r ∈ residualCoreCover 5 →
      4 * codeD r < (Fintype.card r.Vertex - 6) * codeC r)
    (h6 : ScoresOn 6 exportedKeys6) :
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
  · exact fastCheckCode_sound (List.all_eq_true.mp mostafaStartZero r hr) hrc
  · exact fastCheckCode_sound (List.all_eq_true.mp mostafaStartOne r hr) hrc
  · exact fastCheckCode_sound (List.all_eq_true.mp mostafaStartTwo r hr) hrc
  · exact strict_residual3_of_scores h3 r hrc hm
  · have hperm : exportedKeys4.Perm packedInputKeys4 := by
      let keyLE (a b : List Nat) : Bool := !(b.lex a)
      have heq : exportedKeys4.mergeSort keyLE = packedInputKeys4.mergeSort keyLE := by
        apply beq_iff_eq.mp
        set_option cbv.maxSteps 1000000 in
        cbv
      have hp := List.mergeSort_perm packedInputKeys4 keyLE
      rw [← heq] at hp
      exact (List.mergeSort_perm exportedKeys4 keyLE).symm.trans hp
    exact strict_residual4_of_scores r hm hrc.1 ((scoresOn_perm hperm).mp h4)
  · exact h5 r hrc hm
  · have hperm : exportedKeys6.Perm packedInputKeys6 := by
      let keyLE (a b : List Nat) : Bool := !(b.lex a)
      have heq : exportedKeys6.mergeSort keyLE = packedInputKeys6.mergeSort keyLE := by
        apply beq_iff_eq.mp
        set_option cbv.maxSteps 1000000 in
        cbv
      have hp := List.mergeSort_perm packedInputKeys6 keyLE
      rw [← heq] at hp
      exact (List.mergeSort_perm exportedKeys6 keyLE).symm.trans hp
    exact strict_residual6_of_scores r hm hrc.1 ((scoresOn_perm hperm).mp h6)

theorem coverCheck_of_four_scores
    (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (h4 : ScoresOn 4 exportedKeys4)
    (h5 : ScoresOn 5 explicitOrbitKeys5)
    (h6 : ScoresOn 6 exportedKeys6) :
    coverCheck = true :=
  coverCheck_of_residual_scores h3 h4 (strict_residual5_of_scores h5) h6

/-- The frozen five-core refutation discharges the residual branch of the cover check. -/
theorem coverCheck_of_three_scores
    (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (h4 : ScoresOn 4 exportedKeys4)
    (h6 : ScoresOn 6 exportedKeys6) :
    coverCheck = true := by
  refine coverCheck_of_residual_scores h3 h4 ?_ h6
  intro r hrc hm
  by_contra hbad
  exact _root_.Orbit5Full.result ⟨r, hrc, hm, hbad⟩

/-- Full endpoint, conditional only on the four explicit representative score lists. -/
theorem mostafa_problem_3_of_four_scores
    (h3 : ScoresOn 3 explicitOrbitKeys3.tail)
    (h4 : ScoresOn 4 exportedKeys4)
    (h5 : ScoresOn 5 explicitOrbitKeys5)
    (h6 : ScoresOn 6 exportedKeys6) :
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
