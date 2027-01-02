/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K4/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K4_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K4/All.K4_representative_checked
   digest: Exact K4_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K4.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K4.Rows000

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K4_entries : ∀ i j, IntegerResidualGenerated.K4.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact K4_entry_i000
  · exact K4_entry_i001
  · exact K4_entry_i002
  · exact K4_entry_i003
  · exact K4_entry_i004
  · exact K4_entry_i005

theorem K4_symmetric : IntegerResidualGenerated.K4.Symmetric := by
  intro i
  fin_cases i
  · exact K4_symmetric_i000
  · exact K4_symmetric_i001
  · exact K4_symmetric_i002
  · exact K4_symmetric_i003
  · exact K4_symmetric_i004
  · exact K4_symmetric_i005

theorem K4_rows : ∀ i, IntegerResidualGenerated.K4.RowDominates i := by
  intro i
  fin_cases i
  · exact K4_dominates_i000
  · exact K4_dominates_i001
  · exact K4_dominates_i002
  · exact K4_dominates_i003
  · exact K4_dominates_i004
  · exact K4_dominates_i005

theorem K4_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.mixedGrams[4]!) IntegerResidualGenerated.K4 := by
  exact {
    compatible := K4_residual_compatible
    arrays := ⟨K4_gram_extent, K4_factor_extent, K4_residual_extent⟩
    scales := K4_scale_valid
    entries := K4_entries
    symmetric := K4_symmetric
    rows := K4_rows
  }

theorem K4_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.mixedGrams[4]!) IntegerResidualGenerated.K4 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨K4_representative_sound.compatible,
    K4_representative_sound.scales,
    K4_representative_sound.arrays.1,
    K4_representative_sound.arrays.2.1,
    K4_representative_sound.arrays.2.2,
    K4_representative_sound.entries,
    K4_representative_sound.symmetric,
    K4_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
