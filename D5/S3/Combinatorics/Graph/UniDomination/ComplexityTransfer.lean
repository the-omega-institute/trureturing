import D5.S3.Combinatorics.Graph.UniDomination.EncodedPadding
import D5.S0.Computability.BinaryMachine.Reductions

namespace GraphDomination45946

theorem padWord_polyRed (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    (hpoly : Complexity.PolyTime (padWord a d hd h₁ h₄)) :
    Complexity.PolyRed (thresholdLanguage 4 1) (thresholdLanguage a d) :=
  ⟨padWord a d hd h₁ h₄, hpoly, padWord_correct a d hd h₁ h₄⟩

theorem thresholdLanguage_npHard_of_source (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    (hsource : Complexity.NPHard (thresholdLanguage 4 1))
    (hpoly : Complexity.PolyTime (padWord a d hd h₁ h₄)) :
    Complexity.NPHard (thresholdLanguage a d) :=
  Complexity.NPHard.of_reduction hsource (padWord_polyRed a d hd h₁ h₄ hpoly)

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

theorem thresholdLanguage_npComplete_of_source_and_verifier (a d : ℕ) (hd : 0 < d)
    (h₁ : 1 < (a : ℚ) / d) (h₄ : (a : ℚ) / d < 4)
    (hsource : Complexity.NPHard (thresholdLanguage 4 1))
    (hpad : Complexity.PolyTime (padWord a d hd h₁ h₄))
    (M : Complexity.Machine) (hpoly : Complexity.PolynomialTimeMachine M)
    (hverify : ∀ word cert : List Bool,
      Complexity.Accepts M (Complexity.pairWords word cert) ↔ verifyWord a d word cert = true) :
    Complexity.NPComplete (thresholdLanguage a d) :=
  Complexity.NPComplete.of_reduction hsource (padWord_polyRed a d hd h₁ h₄ hpad)
    (thresholdLanguage_inNP_of_verifier a d M hpoly hverify)

#print axioms padWord_polyRed
#print axioms thresholdLanguage_inNP_of_verifier
#print axioms thresholdLanguage_npHard_of_source
#print axioms thresholdLanguage_npComplete_of_source_and_verifier

end GraphDomination45946
