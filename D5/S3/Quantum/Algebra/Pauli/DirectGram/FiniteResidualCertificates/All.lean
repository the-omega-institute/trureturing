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
  · exact Bool.and_eq_true.mpr ⟨H0_representative_checked, K0_representative_checked⟩
  · exact Bool.and_eq_true.mpr ⟨H1_representative_checked, K1_representative_checked⟩
  · exact Bool.and_eq_true.mpr ⟨H2_representative_checked, K2_representative_checked⟩
  · exact Bool.and_eq_true.mpr ⟨H3_representative_checked, K3_representative_checked⟩
  · exact Bool.and_eq_true.mpr ⟨H4_representative_checked, K4_representative_checked⟩

theorem all_representatives_sound :
    DirectBlockAssembly.SoundRepresentatives Quartic.Generated.directData
      DirectBlockAssembly.literalH DirectBlockAssembly.literalK :=
  DirectBlockAssembly.checkRepresentatives_sound _ _ _ all_representatives_checked

end PauliDirectGramDraft.FiniteResidualCertificates
