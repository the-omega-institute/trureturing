/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K2/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite K2_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K2/All.K2_representative_checked
   digest: Exact K2_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K2.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K2.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K2.Rows016

/- Generated closed proof source; elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.FiniteResidualCertificates

theorem K2_entries : ∀ i j, IntegerResidualGenerated.K2.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact K2_entry_i000
  · exact K2_entry_i001
  · exact K2_entry_i002
  · exact K2_entry_i003
  · exact K2_entry_i004
  · exact K2_entry_i005
  · exact K2_entry_i006
  · exact K2_entry_i007
  · exact K2_entry_i008
  · exact K2_entry_i009
  · exact K2_entry_i010
  · exact K2_entry_i011
  · exact K2_entry_i012
  · exact K2_entry_i013
  · exact K2_entry_i014
  · exact K2_entry_i015
  · exact K2_entry_i016
  · exact K2_entry_i017
  · exact K2_entry_i018
  · exact K2_entry_i019
  · exact K2_entry_i020
  · exact K2_entry_i021
  · exact K2_entry_i022
  · exact K2_entry_i023
  · exact K2_entry_i024
  · exact K2_entry_i025
  · exact K2_entry_i026
  · exact K2_entry_i027

theorem K2_symmetric : IntegerResidualGenerated.K2.Symmetric := by
  intro i
  fin_cases i
  · exact K2_symmetric_i000
  · exact K2_symmetric_i001
  · exact K2_symmetric_i002
  · exact K2_symmetric_i003
  · exact K2_symmetric_i004
  · exact K2_symmetric_i005
  · exact K2_symmetric_i006
  · exact K2_symmetric_i007
  · exact K2_symmetric_i008
  · exact K2_symmetric_i009
  · exact K2_symmetric_i010
  · exact K2_symmetric_i011
  · exact K2_symmetric_i012
  · exact K2_symmetric_i013
  · exact K2_symmetric_i014
  · exact K2_symmetric_i015
  · exact K2_symmetric_i016
  · exact K2_symmetric_i017
  · exact K2_symmetric_i018
  · exact K2_symmetric_i019
  · exact K2_symmetric_i020
  · exact K2_symmetric_i021
  · exact K2_symmetric_i022
  · exact K2_symmetric_i023
  · exact K2_symmetric_i024
  · exact K2_symmetric_i025
  · exact K2_symmetric_i026
  · exact K2_symmetric_i027

theorem K2_rows : ∀ i, IntegerResidualGenerated.K2.RowDominates i := by
  intro i
  fin_cases i
  · exact K2_dominates_i000
  · exact K2_dominates_i001
  · exact K2_dominates_i002
  · exact K2_dominates_i003
  · exact K2_dominates_i004
  · exact K2_dominates_i005
  · exact K2_dominates_i006
  · exact K2_dominates_i007
  · exact K2_dominates_i008
  · exact K2_dominates_i009
  · exact K2_dominates_i010
  · exact K2_dominates_i011
  · exact K2_dominates_i012
  · exact K2_dominates_i013
  · exact K2_dominates_i014
  · exact K2_dominates_i015
  · exact K2_dominates_i016
  · exact K2_dominates_i017
  · exact K2_dominates_i018
  · exact K2_dominates_i019
  · exact K2_dominates_i020
  · exact K2_dominates_i021
  · exact K2_dominates_i022
  · exact K2_dominates_i023
  · exact K2_dominates_i024
  · exact K2_dominates_i025
  · exact K2_dominates_i026
  · exact K2_dominates_i027

theorem K2_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.mixedGrams[2]!) IntegerResidualGenerated.K2 := by
  exact {
    compatible := K2_residual_compatible
    arrays := ⟨K2_gram_extent, K2_factor_extent, K2_residual_extent⟩
    scales := K2_scale_valid
    entries := K2_entries
    symmetric := K2_symmetric
    rows := K2_rows
  }

theorem K2_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.mixedGrams[2]!) IntegerResidualGenerated.K2 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨K2_representative_sound.compatible,
    K2_representative_sound.scales,
    K2_representative_sound.arrays.1,
    K2_representative_sound.arrays.2.1,
    K2_representative_sound.arrays.2.2,
    K2_representative_sound.entries,
    K2_representative_sound.symmetric,
    K2_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
