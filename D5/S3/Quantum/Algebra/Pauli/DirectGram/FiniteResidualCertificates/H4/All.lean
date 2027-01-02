/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H4/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H4_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H4/All.H4_representative_checked
   digest: Exact H4_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H4.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H4.Rows000

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H4_entries : ∀ i j, IntegerResidualGenerated.H4.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact H4_entry_i000
  · exact H4_entry_i001
  · exact H4_entry_i002

theorem H4_symmetric : IntegerResidualGenerated.H4.Symmetric := by
  intro i
  fin_cases i
  · exact H4_symmetric_i000
  · exact H4_symmetric_i001
  · exact H4_symmetric_i002

theorem H4_rows : ∀ i, IntegerResidualGenerated.H4.RowDominates i := by
  intro i
  fin_cases i
  · exact H4_dominates_i000
  · exact H4_dominates_i001
  · exact H4_dominates_i002

theorem H4_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.holoGrams[4]!) IntegerResidualGenerated.H4 := by
  exact {
    compatible := H4_residual_compatible
    arrays := ⟨H4_gram_extent, H4_factor_extent, H4_residual_extent⟩
    scales := H4_scale_valid
    entries := H4_entries
    symmetric := H4_symmetric
    rows := H4_rows
  }

theorem H4_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.holoGrams[4]!) IntegerResidualGenerated.H4 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨H4_representative_sound.compatible,
    H4_representative_sound.scales,
    H4_representative_sound.arrays.1,
    H4_representative_sound.arrays.2.1,
    H4_representative_sound.arrays.2.2,
    H4_representative_sound.entries,
    H4_representative_sound.symmetric,
    H4_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
