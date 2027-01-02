/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K3_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K3/All.K3_representative_checked
   digest: Exact K3_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K3.Rows016

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K3_entries : ∀ i j, IntegerResidualGenerated.K3.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact K3_entry_i000
  · exact K3_entry_i001
  · exact K3_entry_i002
  · exact K3_entry_i003
  · exact K3_entry_i004
  · exact K3_entry_i005
  · exact K3_entry_i006
  · exact K3_entry_i007
  · exact K3_entry_i008
  · exact K3_entry_i009
  · exact K3_entry_i010
  · exact K3_entry_i011
  · exact K3_entry_i012
  · exact K3_entry_i013
  · exact K3_entry_i014
  · exact K3_entry_i015
  · exact K3_entry_i016
  · exact K3_entry_i017

theorem K3_symmetric : IntegerResidualGenerated.K3.Symmetric := by
  intro i
  fin_cases i
  · exact K3_symmetric_i000
  · exact K3_symmetric_i001
  · exact K3_symmetric_i002
  · exact K3_symmetric_i003
  · exact K3_symmetric_i004
  · exact K3_symmetric_i005
  · exact K3_symmetric_i006
  · exact K3_symmetric_i007
  · exact K3_symmetric_i008
  · exact K3_symmetric_i009
  · exact K3_symmetric_i010
  · exact K3_symmetric_i011
  · exact K3_symmetric_i012
  · exact K3_symmetric_i013
  · exact K3_symmetric_i014
  · exact K3_symmetric_i015
  · exact K3_symmetric_i016
  · exact K3_symmetric_i017

theorem K3_rows : ∀ i, IntegerResidualGenerated.K3.RowDominates i := by
  intro i
  fin_cases i
  · exact K3_dominates_i000
  · exact K3_dominates_i001
  · exact K3_dominates_i002
  · exact K3_dominates_i003
  · exact K3_dominates_i004
  · exact K3_dominates_i005
  · exact K3_dominates_i006
  · exact K3_dominates_i007
  · exact K3_dominates_i008
  · exact K3_dominates_i009
  · exact K3_dominates_i010
  · exact K3_dominates_i011
  · exact K3_dominates_i012
  · exact K3_dominates_i013
  · exact K3_dominates_i014
  · exact K3_dominates_i015
  · exact K3_dominates_i016
  · exact K3_dominates_i017

theorem K3_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.mixedGrams[3]!) IntegerResidualGenerated.K3 := by
  exact {
    compatible := K3_residual_compatible
    arrays := ⟨K3_gram_extent, K3_factor_extent, K3_residual_extent⟩
    scales := K3_scale_valid
    entries := K3_entries
    symmetric := K3_symmetric
    rows := K3_rows
  }

theorem K3_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.mixedGrams[3]!) IntegerResidualGenerated.K3 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨K3_representative_sound.compatible,
    K3_representative_sound.scales,
    K3_representative_sound.arrays.1,
    K3_representative_sound.arrays.2.1,
    K3_representative_sound.arrays.2.2,
    K3_representative_sound.entries,
    K3_representative_sound.symmetric,
    K3_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
