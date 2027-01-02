/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H1_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H1/All.H1_representative_checked
   digest: Exact H1_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H1.Rows016

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem H1_entries : ∀ i j, IntegerResidualGenerated.H1.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact H1_entry_i000
  · exact H1_entry_i001
  · exact H1_entry_i002
  · exact H1_entry_i003
  · exact H1_entry_i004
  · exact H1_entry_i005
  · exact H1_entry_i006
  · exact H1_entry_i007
  · exact H1_entry_i008
  · exact H1_entry_i009
  · exact H1_entry_i010
  · exact H1_entry_i011
  · exact H1_entry_i012
  · exact H1_entry_i013
  · exact H1_entry_i014
  · exact H1_entry_i015
  · exact H1_entry_i016
  · exact H1_entry_i017
  · exact H1_entry_i018
  · exact H1_entry_i019

theorem H1_symmetric : IntegerResidualGenerated.H1.Symmetric := by
  intro i
  fin_cases i
  · exact H1_symmetric_i000
  · exact H1_symmetric_i001
  · exact H1_symmetric_i002
  · exact H1_symmetric_i003
  · exact H1_symmetric_i004
  · exact H1_symmetric_i005
  · exact H1_symmetric_i006
  · exact H1_symmetric_i007
  · exact H1_symmetric_i008
  · exact H1_symmetric_i009
  · exact H1_symmetric_i010
  · exact H1_symmetric_i011
  · exact H1_symmetric_i012
  · exact H1_symmetric_i013
  · exact H1_symmetric_i014
  · exact H1_symmetric_i015
  · exact H1_symmetric_i016
  · exact H1_symmetric_i017
  · exact H1_symmetric_i018
  · exact H1_symmetric_i019

theorem H1_rows : ∀ i, IntegerResidualGenerated.H1.RowDominates i := by
  intro i
  fin_cases i
  · exact H1_dominates_i000
  · exact H1_dominates_i001
  · exact H1_dominates_i002
  · exact H1_dominates_i003
  · exact H1_dominates_i004
  · exact H1_dominates_i005
  · exact H1_dominates_i006
  · exact H1_dominates_i007
  · exact H1_dominates_i008
  · exact H1_dominates_i009
  · exact H1_dominates_i010
  · exact H1_dominates_i011
  · exact H1_dominates_i012
  · exact H1_dominates_i013
  · exact H1_dominates_i014
  · exact H1_dominates_i015
  · exact H1_dominates_i016
  · exact H1_dominates_i017
  · exact H1_dominates_i018
  · exact H1_dominates_i019

theorem H1_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.holoGrams[1]!) IntegerResidualGenerated.H1 := by
  exact {
    compatible := H1_residual_compatible
    arrays := ⟨H1_gram_extent, H1_factor_extent, H1_residual_extent⟩
    scales := H1_scale_valid
    entries := H1_entries
    symmetric := H1_symmetric
    rows := H1_rows
  }

theorem H1_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.holoGrams[1]!) IntegerResidualGenerated.H1 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨H1_representative_sound.compatible,
    H1_representative_sound.scales,
    H1_representative_sound.arrays.1,
    H1_representative_sound.arrays.2.1,
    H1_representative_sound.arrays.2.2,
    H1_representative_sound.entries,
    H1_representative_sound.symmetric,
    H1_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
