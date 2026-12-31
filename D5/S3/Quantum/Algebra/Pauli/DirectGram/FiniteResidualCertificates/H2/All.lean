/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H2/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H2_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H2/All.H2_representative_checked
   digest: Exact H2_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H2.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H2.Rows000

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H2_entries : ∀ i j, IntegerResidualGenerated.H2.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact H2_entry_i000
  · exact H2_entry_i001
  · exact H2_entry_i002
  · exact H2_entry_i003
  · exact H2_entry_i004
  · exact H2_entry_i005
  · exact H2_entry_i006
  · exact H2_entry_i007
  · exact H2_entry_i008
  · exact H2_entry_i009
  · exact H2_entry_i010
  · exact H2_entry_i011
  · exact H2_entry_i012
  · exact H2_entry_i013

theorem H2_symmetric : IntegerResidualGenerated.H2.Symmetric := by
  intro i
  fin_cases i
  · exact H2_symmetric_i000
  · exact H2_symmetric_i001
  · exact H2_symmetric_i002
  · exact H2_symmetric_i003
  · exact H2_symmetric_i004
  · exact H2_symmetric_i005
  · exact H2_symmetric_i006
  · exact H2_symmetric_i007
  · exact H2_symmetric_i008
  · exact H2_symmetric_i009
  · exact H2_symmetric_i010
  · exact H2_symmetric_i011
  · exact H2_symmetric_i012
  · exact H2_symmetric_i013

theorem H2_rows : ∀ i, IntegerResidualGenerated.H2.RowDominates i := by
  intro i
  fin_cases i
  · exact H2_dominates_i000
  · exact H2_dominates_i001
  · exact H2_dominates_i002
  · exact H2_dominates_i003
  · exact H2_dominates_i004
  · exact H2_dominates_i005
  · exact H2_dominates_i006
  · exact H2_dominates_i007
  · exact H2_dominates_i008
  · exact H2_dominates_i009
  · exact H2_dominates_i010
  · exact H2_dominates_i011
  · exact H2_dominates_i012
  · exact H2_dominates_i013

theorem H2_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.holoGrams[2]!) IntegerResidualGenerated.H2 := by
  exact {
    compatible := H2_residual_compatible
    arrays := ⟨H2_gram_extent, H2_factor_extent, H2_residual_extent⟩
    scales := H2_scale_valid
    entries := H2_entries
    symmetric := H2_symmetric
    rows := H2_rows
  }

theorem H2_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.holoGrams[2]!) IntegerResidualGenerated.H2 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨H2_representative_sound.compatible,
    H2_representative_sound.scales,
    H2_representative_sound.arrays.1,
    H2_representative_sound.arrays.2.1,
    H2_representative_sound.arrays.2.2,
    H2_representative_sound.entries,
    H2_representative_sound.symmetric,
    H2_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
