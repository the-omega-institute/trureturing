/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaRemaining
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Reduce the residual certificate to four core orders. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaResidualCover
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.SampleTransfer

open MostafaLeaf MostafaSubdivision

namespace MostafaLeaf

/-- Replay the distinguished residual head computation at its consumers. -/
macro "mostafaResidualThreeHead" : term =>
  `(show (residualCoreCover 3).head? = some representative from by
      have h : ((residualCoreCover 3).head?).map serial = some (serial representative) := by
        decide +kernel
      cases hs : (residualCoreCover 3).head? with
      | none => simp [hs] at h
      | some c =>
        have he : serial c = serial representative := by simpa [hs] using h
        exact congrArg some (serial_injective he))

def remainingCoreCheck : Bool :=
  (residualCoreCover 3).tail.all fastCheckCode &&
  (residualCoreCover 4).all fastCheckCode &&
  (residualCoreCover 5).all fastCheckCode &&
  (residualCoreCover 6).all fastCheckCode

private theorem finRange_all_seven (p : Fin 7 → Bool) :
    (List.finRange 7).all p = (p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6) := by
  have hlist : List.finRange 7 = [0,1,2,3,4,5,6] := by decide
  rw [hlist]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem remainingCoreCheck_eq : remainingCoreCheck = coverCheck := by
  rw [← residualCoreCheck_eq]
  have h3 : (residualCoreCover 3).all fastCheckCode =
      (residualCoreCover 3).tail.all fastCheckCode := by
    have hh := mostafaResidualThreeHead
    cases hs : residualCoreCover 3 with
    | nil => simp [hs] at hh
    | cons hd tl =>
      have he : hd = representative := by simpa [hs] using hh
      have hsamp : fastCheckCode representative = true := mostafaConnectedSample
      simp [he, hsamp]
  have h0 : (residualCoreCover 0).all fastCheckCode = true := by
    rw [all_residualCoreCover]
    exact mostafaStartZero
  have h1 : (residualCoreCover 1).all fastCheckCode = true := by
    rw [all_residualCoreCover]
    exact mostafaStartOne
  have h2 : (residualCoreCover 2).all fastCheckCode = true := by
    rw [all_residualCoreCover]
    exact mostafaStartTwo
  unfold residualCoreCheck
  rw [finRange_all_seven]
  change remainingCoreCheck =
    ((residualCoreCover 0).all fastCheckCode &&
     (residualCoreCover 1).all fastCheckCode &&
     (residualCoreCover 2).all fastCheckCode &&
     (residualCoreCover 3).all fastCheckCode &&
     (residualCoreCover 4).all fastCheckCode &&
     (residualCoreCover 5).all fastCheckCode &&
     (residualCoreCover 6).all fastCheckCode)
  rw [h0,h1,h2,h3]
  simp only [remainingCoreCheck, Bool.true_and]

theorem remainingCoreCheck_iff :
    remainingCoreCheck = true ↔ ∀ k (c : Code k (k+1)), Candidate c →
      4 * codeD c < (Fintype.card c.Vertex - 6) * codeC c := by
  rw [remainingCoreCheck_eq, coverCheck_iff]

end MostafaLeaf
