/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row08Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_08_56 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row08Part02.full_entry_08_56
   digest: Exact full_entry_08_56 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_08_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 56 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 56
    fullFactorRow08 fullFactorRow56 full_factor_row08_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_08_56 :
    IntegerResidualGenerated.H0.EntryIdentity 8 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 56
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 56) (full_residual_row08_query 56)
    complete_dot_08_56 (by decide +kernel)

theorem complete_dot_08_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481449826709 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 57
    fullFactorRow08 fullFactorRow57 full_factor_row08_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_08_57 :
    IntegerResidualGenerated.H0.EntryIdentity 8 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 57
    215649548603409804 514193482491 112481449826709
    (full_gram_row08_query 57) (full_residual_row08_query 57)
    complete_dot_08_57 (by decide +kernel)

theorem complete_dot_08_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 58 k) = (-94683514088880) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 58
    fullFactorRow08 fullFactorRow58 full_factor_row08_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_08_58 :
    IntegerResidualGenerated.H0.EntryIdentity 8 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 58
    (-181527332438635040) (-4543920215120) (-94683514088880)
    (full_gram_row08_query 58) (full_residual_row08_query 58)
    complete_dot_08_58 (by decide +kernel)

theorem complete_dot_08_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 59 k) = (-94683505459447) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 59
    fullFactorRow08 fullFactorRow59 full_factor_row08_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_08_59 :
    IntegerResidualGenerated.H0.EntryIdentity 8 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 59
    (-181527332438635040) (-21088277792153) (-94683505459447)
    (full_gram_row08_query 59) (full_residual_row08_query 59)
    complete_dot_08_59 (by decide +kernel)

theorem complete_dot_08_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 60 k) = (-94683512323584) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 60
    fullFactorRow08 fullFactorRow60 full_factor_row08_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_08_60 :
    IntegerResidualGenerated.H0.EntryIdentity 8 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 60
    (-181527332438635040) (-7928347471616) (-94683512323584)
    (full_gram_row08_query 60) (full_residual_row08_query 60)
    complete_dot_08_60 (by decide +kernel)

theorem complete_dot_08_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 61 k) = 18031318838455 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 61
    fullFactorRow08 fullFactorRow61 full_factor_row08_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_08_61 :
    IntegerResidualGenerated.H0.EntryIdentity 8 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 61
    34569671460686817 8952282052545 18031318838455
    (full_gram_row08_query 61) (full_residual_row08_query 61)
    complete_dot_08_61 (by decide +kernel)

theorem complete_dot_08_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 62 k) = (-70623363954798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 62
    fullFactorRow08 fullFactorRow62 full_factor_row08_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_08_62 :
    IntegerResidualGenerated.H0.EntryIdentity 8 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 62
    (-135399175439062260) 8558440420398 (-70623363954798)
    (full_gram_row08_query 62) (full_residual_row08_query 62)
    complete_dot_08_62 (by decide +kernel)

theorem complete_dot_08_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 63 k) = 18031326631026 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 63
    fullFactorRow08 fullFactorRow63 full_factor_row08_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_08_63 :
    IntegerResidualGenerated.H0.EntryIdentity 8 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 63
    34569671460686817 (-5987642861226) 18031326631026
    (full_gram_row08_query 63) (full_residual_row08_query 63)
    complete_dot_08_63 (by decide +kernel)

theorem complete_dot_08_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 64 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 64
    fullFactorRow08 fullFactorRow64 full_factor_row08_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_08_64 :
    IntegerResidualGenerated.H0.EntryIdentity 8 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 64
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 64) (full_residual_row08_query 64)
    complete_dot_08_64 (by decide +kernel)

theorem complete_dot_08_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 65 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 65
    fullFactorRow08 factorRow65 full_factor_row08_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_08_65 :
    IntegerResidualGenerated.H0.EntryIdentity 8 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 65
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 65) (full_residual_row08_query 65)
    complete_dot_08_65 (by decide +kernel)

theorem complete_dot_08_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 8 k * IntegerResidualGenerated.H0.cnum 66 k) = (-94683521604957) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 8 66
    fullFactorRow08 factorRow66 full_factor_row08_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_08_66 :
    IntegerResidualGenerated.H0.EntryIdentity 8 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 8 66
    (-181527332438635040) 9865910125357 (-94683521604957)
    (full_gram_row08_query 66) (full_residual_row08_query 66)
    complete_dot_08_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
