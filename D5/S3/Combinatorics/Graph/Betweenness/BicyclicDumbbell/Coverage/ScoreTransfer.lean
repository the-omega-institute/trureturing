/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transfer strict pair-count inequalities from covered representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.InputCoverage

open SimpleGraph MostafaSubdivision MostafaPerfectReversal

namespace MostafaLeaf

theorem strict_of_covered {k : ℕ} {keys : List (List ℕ)} {c : Code k (k+1)}
    (hcov : Covered keys c) (hconn : c.graph.Connected)
    (hscore : ∀ r ∈ keys.filterMap (decodeKey k), r.graph.Connected →
      4 * codeD r < (Fintype.card r.Vertex - 6) * codeC r) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  obtain ⟨r,hr,⟨e⟩⟩ := hcov
  have hrc := e.connected_iff.mpr hconn
  have hs := hscore r hr hrc
  let := codeOrder c
  let := codeOrder r
  have he := counts_iso e hrc
  rw [codeC_native,codeD_native,Fintype.card_congr e.toEquiv,he.1,he.2] at hs
  simpa only [codeC_native,codeD_native] using hs

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem strict_residual4_of_scores (c : Code 4 5)
    (hc : c ∈ residualCoreCover 4) (hconn : c.graph.Connected)
    (hscore : ∀ r ∈ packedInputKeys4.filterMap (decodeKey 4), r.graph.Connected →
      4 * codeD r < (Fintype.card r.Vertex - 6) * codeC r) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c :=
  strict_of_covered (replayMostafaCoverage4Input c hc) hconn hscore

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem strict_residual6_of_scores (c : Code 6 7)
    (hc : c ∈ residualCoreCover 6) (hconn : c.graph.Connected)
    (hscore : ∀ r ∈ packedInputKeys6.filterMap (decodeKey 6), r.graph.Connected →
      4 * codeD r < (Fintype.card r.Vertex - 6) * codeC r) :
    4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c :=
  strict_of_covered (replayMostafaCoverage6Input c hc) hconn hscore

end MostafaLeaf
