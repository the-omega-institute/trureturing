/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H3/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H3_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H3/All.H3_representative_checked
   digest: Exact H3_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H3.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H3.Rows000

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H3_entries : ∀ i j, IntegerResidualGenerated.H3.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact H3_entry_i000
  · exact H3_entry_i001
  · exact H3_entry_i002
  · exact H3_entry_i003
  · exact H3_entry_i004
  · exact H3_entry_i005
  · exact H3_entry_i006
  · exact H3_entry_i007
  · exact H3_entry_i008

theorem H3_symmetric : IntegerResidualGenerated.H3.Symmetric := by
  intro i
  fin_cases i
  · exact H3_symmetric_i000
  · exact H3_symmetric_i001
  · exact H3_symmetric_i002
  · exact H3_symmetric_i003
  · exact H3_symmetric_i004
  · exact H3_symmetric_i005
  · exact H3_symmetric_i006
  · exact H3_symmetric_i007
  · exact H3_symmetric_i008

theorem H3_rows : ∀ i, IntegerResidualGenerated.H3.RowDominates i := by
  intro i
  fin_cases i
  · exact H3_dominates_i000
  · exact H3_dominates_i001
  · exact H3_dominates_i002
  · exact H3_dominates_i003
  · exact H3_dominates_i004
  · exact H3_dominates_i005
  · exact H3_dominates_i006
  · exact H3_dominates_i007
  · exact H3_dominates_i008

theorem H3_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.holoGrams[3]!) IntegerResidualGenerated.H3 := by
  exact {
    compatible := H3_residual_compatible
    arrays := ⟨H3_gram_extent, H3_factor_extent, H3_residual_extent⟩
    scales := H3_scale_valid
    entries := H3_entries
    symmetric := H3_symmetric
    rows := H3_rows
  }

theorem H3_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.holoGrams[3]!) IntegerResidualGenerated.H3 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨H3_representative_sound.compatible,
    H3_representative_sound.scales,
    H3_representative_sound.arrays.1,
    H3_representative_sound.arrays.2.1,
    H3_representative_sound.arrays.2.2,
    H3_representative_sound.entries,
    H3_representative_sound.symmetric,
    H3_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
