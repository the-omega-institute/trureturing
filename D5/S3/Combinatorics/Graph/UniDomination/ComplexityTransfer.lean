/- GID: D5/S3/Combinatorics/Graph/UniDomination/ComplexityTransfer
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complexity Transfer for the binary uni-domination reduction. -/

import D5.S3.Combinatorics.Graph.UniDomination.EncodedPadding
import D5.S0.Computability.BinaryMachine.Reductions

namespace GraphDomination45946

/-- Polynomial implementation of the concrete verifier is sufficient for NP membership. -/
theorem thresholdLanguage_inNP_of_verifier (a d : ℕ) (M : Complexity.Machine)
    (hpoly : Complexity.PolynomialTimeMachine M)
    (hverify : ∀ word cert : List Bool,
      Complexity.Accepts M (Complexity.pairWords word cert) ↔ verifyWord a d word cert = true) :
    Complexity.InNP (thresholdLanguage a d) := by
  refine ⟨M, 1, 1, hpoly, ?_⟩
  intro word
  rw [verifyWord_sound_and_complete]
  constructor
  · rintro ⟨cert, hlen, haccept⟩
    refine ⟨cert, ?_, (hverify word cert).mpr haccept⟩
    rw [Complexity.powerBound_eq]
    simpa using hlen.trans (Nat.le_succ _)
  · rintro ⟨cert, _, haccept⟩
    have h := (hverify word cert).mp haccept
    exact ⟨cert, verifyWord_accepted_length a d word cert h, h⟩

end GraphDomination45946
