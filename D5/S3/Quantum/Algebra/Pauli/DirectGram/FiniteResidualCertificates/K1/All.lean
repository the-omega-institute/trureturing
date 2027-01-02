/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K1_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/All.K1_representative_checked
   digest: Exact K1_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.Rows016
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.Rows032

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K1_entries : ∀ i j, IntegerResidualGenerated.K1.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact K1_entry_i000
  · exact K1_entry_i001
  · exact K1_entry_i002
  · exact K1_entry_i003
  · exact K1_entry_i004
  · exact K1_entry_i005
  · exact K1_entry_i006
  · exact K1_entry_i007
  · exact K1_entry_i008
  · exact K1_entry_i009
  · exact K1_entry_i010
  · exact K1_entry_i011
  · exact K1_entry_i012
  · exact K1_entry_i013
  · exact K1_entry_i014
  · exact K1_entry_i015
  · exact K1_entry_i016
  · exact K1_entry_i017
  · exact K1_entry_i018
  · exact K1_entry_i019
  · exact K1_entry_i020
  · exact K1_entry_i021
  · exact K1_entry_i022
  · exact K1_entry_i023
  · exact K1_entry_i024
  · exact K1_entry_i025
  · exact K1_entry_i026
  · exact K1_entry_i027
  · exact K1_entry_i028
  · exact K1_entry_i029
  · exact K1_entry_i030
  · exact K1_entry_i031
  · exact K1_entry_i032
  · exact K1_entry_i033
  · exact K1_entry_i034
  · exact K1_entry_i035
  · exact K1_entry_i036
  · exact K1_entry_i037
  · exact K1_entry_i038
  · exact K1_entry_i039

theorem K1_symmetric : IntegerResidualGenerated.K1.Symmetric := by
  intro i
  fin_cases i
  · exact K1_symmetric_i000
  · exact K1_symmetric_i001
  · exact K1_symmetric_i002
  · exact K1_symmetric_i003
  · exact K1_symmetric_i004
  · exact K1_symmetric_i005
  · exact K1_symmetric_i006
  · exact K1_symmetric_i007
  · exact K1_symmetric_i008
  · exact K1_symmetric_i009
  · exact K1_symmetric_i010
  · exact K1_symmetric_i011
  · exact K1_symmetric_i012
  · exact K1_symmetric_i013
  · exact K1_symmetric_i014
  · exact K1_symmetric_i015
  · exact K1_symmetric_i016
  · exact K1_symmetric_i017
  · exact K1_symmetric_i018
  · exact K1_symmetric_i019
  · exact K1_symmetric_i020
  · exact K1_symmetric_i021
  · exact K1_symmetric_i022
  · exact K1_symmetric_i023
  · exact K1_symmetric_i024
  · exact K1_symmetric_i025
  · exact K1_symmetric_i026
  · exact K1_symmetric_i027
  · exact K1_symmetric_i028
  · exact K1_symmetric_i029
  · exact K1_symmetric_i030
  · exact K1_symmetric_i031
  · exact K1_symmetric_i032
  · exact K1_symmetric_i033
  · exact K1_symmetric_i034
  · exact K1_symmetric_i035
  · exact K1_symmetric_i036
  · exact K1_symmetric_i037
  · exact K1_symmetric_i038
  · exact K1_symmetric_i039

theorem K1_rows : ∀ i, IntegerResidualGenerated.K1.RowDominates i := by
  intro i
  fin_cases i
  · exact K1_dominates_i000
  · exact K1_dominates_i001
  · exact K1_dominates_i002
  · exact K1_dominates_i003
  · exact K1_dominates_i004
  · exact K1_dominates_i005
  · exact K1_dominates_i006
  · exact K1_dominates_i007
  · exact K1_dominates_i008
  · exact K1_dominates_i009
  · exact K1_dominates_i010
  · exact K1_dominates_i011
  · exact K1_dominates_i012
  · exact K1_dominates_i013
  · exact K1_dominates_i014
  · exact K1_dominates_i015
  · exact K1_dominates_i016
  · exact K1_dominates_i017
  · exact K1_dominates_i018
  · exact K1_dominates_i019
  · exact K1_dominates_i020
  · exact K1_dominates_i021
  · exact K1_dominates_i022
  · exact K1_dominates_i023
  · exact K1_dominates_i024
  · exact K1_dominates_i025
  · exact K1_dominates_i026
  · exact K1_dominates_i027
  · exact K1_dominates_i028
  · exact K1_dominates_i029
  · exact K1_dominates_i030
  · exact K1_dominates_i031
  · exact K1_dominates_i032
  · exact K1_dominates_i033
  · exact K1_dominates_i034
  · exact K1_dominates_i035
  · exact K1_dominates_i036
  · exact K1_dominates_i037
  · exact K1_dominates_i038
  · exact K1_dominates_i039

theorem K1_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.mixedGrams[1]!) IntegerResidualGenerated.K1 := by
  exact {
    compatible := K1_residual_compatible
    arrays := ⟨K1_gram_extent, K1_factor_extent, K1_residual_extent⟩
    scales := K1_scale_valid
    entries := K1_entries
    symmetric := K1_symmetric
    rows := K1_rows
  }

theorem K1_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.mixedGrams[1]!) IntegerResidualGenerated.K1 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨K1_representative_sound.compatible,
    K1_representative_sound.scales,
    K1_representative_sound.arrays.1,
    K1_representative_sound.arrays.2.1,
    K1_representative_sound.arrays.2.2,
    K1_representative_sound.entries,
    K1_representative_sound.symmetric,
    K1_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
