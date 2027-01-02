/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite all_representatives_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/All.all_representatives_checked
   digest: Exact all_representatives_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H2.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H3.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H4.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K2.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K4.All

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

/-- All ten literal representatives, with no additional finite-check premise. -/
theorem all_representatives_checked :
    DirectBlockAssembly.checkRepresentatives Quartic.Generated.directData
      DirectBlockAssembly.literalH DirectBlockAssembly.literalK = true := by
  unfold DirectBlockAssembly.checkRepresentatives
  apply Quartic.allFin_complete
  intro r
  fin_cases r
  · change (DirectBlockAssembly.checkRepresentative
        Quartic.Generated.directData.holoGrams[0]! IntegerResidualGenerated.H0 &&
        DirectBlockAssembly.checkRepresentative
          Quartic.Generated.directData.mixedGrams[0]! IntegerResidualGenerated.K0) = true
    simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using
      And.intro H0_representative_checked K0_representative_checked
  · change (DirectBlockAssembly.checkRepresentative
        Quartic.Generated.directData.holoGrams[1]! IntegerResidualGenerated.H1 &&
        DirectBlockAssembly.checkRepresentative
          Quartic.Generated.directData.mixedGrams[1]! IntegerResidualGenerated.K1) = true
    simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using
      And.intro H1_representative_checked K1_representative_checked
  · change (DirectBlockAssembly.checkRepresentative
        Quartic.Generated.directData.holoGrams[2]! IntegerResidualGenerated.H2 &&
        DirectBlockAssembly.checkRepresentative
          Quartic.Generated.directData.mixedGrams[2]! IntegerResidualGenerated.K2) = true
    simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using
      And.intro H2_representative_checked K2_representative_checked
  · change (DirectBlockAssembly.checkRepresentative
        Quartic.Generated.directData.holoGrams[3]! IntegerResidualGenerated.H3 &&
        DirectBlockAssembly.checkRepresentative
          Quartic.Generated.directData.mixedGrams[3]! IntegerResidualGenerated.K3) = true
    simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using
      And.intro H3_representative_checked K3_representative_checked
  · change (DirectBlockAssembly.checkRepresentative
        Quartic.Generated.directData.holoGrams[4]! IntegerResidualGenerated.H4 &&
        DirectBlockAssembly.checkRepresentative
          Quartic.Generated.directData.mixedGrams[4]! IntegerResidualGenerated.K4) = true
    simpa only [Bool.and_eq_true_eq_eq_true_and_eq_true] using
      And.intro H4_representative_checked K4_representative_checked

theorem all_representatives_sound :
    DirectBlockAssembly.SoundRepresentatives Quartic.Generated.directData
      DirectBlockAssembly.literalH DirectBlockAssembly.literalK :=
  DirectBlockAssembly.checkRepresentatives_sound _ _ _ all_representatives_checked

end PauliDirectGramDraft.FiniteResidualCertificates
