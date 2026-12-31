/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/All
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite H0_representative_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/All.H0_representative_checked
   digest: Exact H0_representative_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Metadata
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Rows000
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Rows016
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Rows032
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Rows048
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Rows064

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem H0_entries : ∀ i j, IntegerResidualGenerated.H0.EntryIdentity i j := by
  intro i
  fin_cases i
  · exact H0_entry_i000
  · exact H0_entry_i001
  · exact H0_entry_i002
  · exact H0_entry_i003
  · exact H0_entry_i004
  · exact H0_entry_i005
  · exact H0_entry_i006
  · exact H0_entry_i007
  · exact H0_entry_i008
  · exact H0_entry_i009
  · exact H0_entry_i010
  · exact H0_entry_i011
  · exact H0_entry_i012
  · exact H0_entry_i013
  · exact H0_entry_i014
  · exact H0_entry_i015
  · exact H0_entry_i016
  · exact H0_entry_i017
  · exact H0_entry_i018
  · exact H0_entry_i019
  · exact H0_entry_i020
  · exact H0_entry_i021
  · exact H0_entry_i022
  · exact H0_entry_i023
  · exact H0_entry_i024
  · exact H0_entry_i025
  · exact H0_entry_i026
  · exact H0_entry_i027
  · exact H0_entry_i028
  · exact H0_entry_i029
  · exact H0_entry_i030
  · exact H0_entry_i031
  · exact H0_entry_i032
  · exact H0_entry_i033
  · exact H0_entry_i034
  · exact H0_entry_i035
  · exact H0_entry_i036
  · exact H0_entry_i037
  · exact H0_entry_i038
  · exact H0_entry_i039
  · exact H0_entry_i040
  · exact H0_entry_i041
  · exact H0_entry_i042
  · exact H0_entry_i043
  · exact H0_entry_i044
  · exact H0_entry_i045
  · exact H0_entry_i046
  · exact H0_entry_i047
  · exact H0_entry_i048
  · exact H0_entry_i049
  · exact H0_entry_i050
  · exact H0_entry_i051
  · exact H0_entry_i052
  · exact H0_entry_i053
  · exact H0_entry_i054
  · exact H0_entry_i055
  · exact H0_entry_i056
  · exact H0_entry_i057
  · exact H0_entry_i058
  · exact H0_entry_i059
  · exact H0_entry_i060
  · exact H0_entry_i061
  · exact H0_entry_i062
  · exact H0_entry_i063
  · exact H0_entry_i064
  · exact H0_entry_i065
  · exact H0_entry_i066

theorem H0_symmetric : IntegerResidualGenerated.H0.Symmetric := by
  intro i
  fin_cases i
  · exact H0_symmetric_i000
  · exact H0_symmetric_i001
  · exact H0_symmetric_i002
  · exact H0_symmetric_i003
  · exact H0_symmetric_i004
  · exact H0_symmetric_i005
  · exact H0_symmetric_i006
  · exact H0_symmetric_i007
  · exact H0_symmetric_i008
  · exact H0_symmetric_i009
  · exact H0_symmetric_i010
  · exact H0_symmetric_i011
  · exact H0_symmetric_i012
  · exact H0_symmetric_i013
  · exact H0_symmetric_i014
  · exact H0_symmetric_i015
  · exact H0_symmetric_i016
  · exact H0_symmetric_i017
  · exact H0_symmetric_i018
  · exact H0_symmetric_i019
  · exact H0_symmetric_i020
  · exact H0_symmetric_i021
  · exact H0_symmetric_i022
  · exact H0_symmetric_i023
  · exact H0_symmetric_i024
  · exact H0_symmetric_i025
  · exact H0_symmetric_i026
  · exact H0_symmetric_i027
  · exact H0_symmetric_i028
  · exact H0_symmetric_i029
  · exact H0_symmetric_i030
  · exact H0_symmetric_i031
  · exact H0_symmetric_i032
  · exact H0_symmetric_i033
  · exact H0_symmetric_i034
  · exact H0_symmetric_i035
  · exact H0_symmetric_i036
  · exact H0_symmetric_i037
  · exact H0_symmetric_i038
  · exact H0_symmetric_i039
  · exact H0_symmetric_i040
  · exact H0_symmetric_i041
  · exact H0_symmetric_i042
  · exact H0_symmetric_i043
  · exact H0_symmetric_i044
  · exact H0_symmetric_i045
  · exact H0_symmetric_i046
  · exact H0_symmetric_i047
  · exact H0_symmetric_i048
  · exact H0_symmetric_i049
  · exact H0_symmetric_i050
  · exact H0_symmetric_i051
  · exact H0_symmetric_i052
  · exact H0_symmetric_i053
  · exact H0_symmetric_i054
  · exact H0_symmetric_i055
  · exact H0_symmetric_i056
  · exact H0_symmetric_i057
  · exact H0_symmetric_i058
  · exact H0_symmetric_i059
  · exact H0_symmetric_i060
  · exact H0_symmetric_i061
  · exact H0_symmetric_i062
  · exact H0_symmetric_i063
  · exact H0_symmetric_i064
  · exact H0_symmetric_i065
  · exact H0_symmetric_i066

theorem H0_rows : ∀ i, IntegerResidualGenerated.H0.RowDominates i := by
  intro i
  fin_cases i
  · exact H0_dominates_i000
  · exact H0_dominates_i001
  · exact H0_dominates_i002
  · exact H0_dominates_i003
  · exact H0_dominates_i004
  · exact H0_dominates_i005
  · exact H0_dominates_i006
  · exact H0_dominates_i007
  · exact H0_dominates_i008
  · exact H0_dominates_i009
  · exact H0_dominates_i010
  · exact H0_dominates_i011
  · exact H0_dominates_i012
  · exact H0_dominates_i013
  · exact H0_dominates_i014
  · exact H0_dominates_i015
  · exact H0_dominates_i016
  · exact H0_dominates_i017
  · exact H0_dominates_i018
  · exact H0_dominates_i019
  · exact H0_dominates_i020
  · exact H0_dominates_i021
  · exact H0_dominates_i022
  · exact H0_dominates_i023
  · exact H0_dominates_i024
  · exact H0_dominates_i025
  · exact H0_dominates_i026
  · exact H0_dominates_i027
  · exact H0_dominates_i028
  · exact H0_dominates_i029
  · exact H0_dominates_i030
  · exact H0_dominates_i031
  · exact H0_dominates_i032
  · exact H0_dominates_i033
  · exact H0_dominates_i034
  · exact H0_dominates_i035
  · exact H0_dominates_i036
  · exact H0_dominates_i037
  · exact H0_dominates_i038
  · exact H0_dominates_i039
  · exact H0_dominates_i040
  · exact H0_dominates_i041
  · exact H0_dominates_i042
  · exact H0_dominates_i043
  · exact H0_dominates_i044
  · exact H0_dominates_i045
  · exact H0_dominates_i046
  · exact H0_dominates_i047
  · exact H0_dominates_i048
  · exact H0_dominates_i049
  · exact H0_dominates_i050
  · exact H0_dominates_i051
  · exact H0_dominates_i052
  · exact H0_dominates_i053
  · exact H0_dominates_i054
  · exact H0_dominates_i055
  · exact H0_dominates_i056
  · exact H0_dominates_i057
  · exact H0_dominates_i058
  · exact H0_dominates_i059
  · exact H0_dominates_i060
  · exact H0_dominates_i061
  · exact H0_dominates_i062
  · exact H0_dominates_i063
  · exact H0_dominates_i064
  · exact H0_dominates_i065
  · exact H0_dominates_i066

theorem H0_representative_sound :
    DirectBlockAssembly.RepresentativeSound
      (Quartic.Generated.directData.holoGrams[0]!) IntegerResidualGenerated.H0 := by
  exact {
    compatible := H0_residual_compatible
    arrays := ⟨H0_gram_extent, H0_factor_extent, H0_residual_extent⟩
    scales := H0_scale_valid
    entries := H0_entries
    symmetric := H0_symmetric
    rows := H0_rows
  }

theorem H0_representative_checked :
    DirectBlockAssembly.checkRepresentative
      (Quartic.Generated.directData.holoGrams[0]!) IntegerResidualGenerated.H0 = true := by
  unfold DirectBlockAssembly.checkRepresentative
  apply decide_eq_true
  exact ⟨H0_representative_sound.compatible,
    H0_representative_sound.scales,
    H0_representative_sound.arrays.1,
    H0_representative_sound.arrays.2.1,
    H0_representative_sound.arrays.2.2,
    H0_representative_sound.entries,
    H0_representative_sound.symmetric,
    H0_representative_sound.rows⟩

end PauliDirectGramDraft.FiniteResidualCertificates
