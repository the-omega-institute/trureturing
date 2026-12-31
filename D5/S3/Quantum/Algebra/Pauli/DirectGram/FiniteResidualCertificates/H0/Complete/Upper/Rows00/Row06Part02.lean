/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row06Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_06_54 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row06Part02.full_entry_06_54
   digest: Exact full_entry_06_54 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_06_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 54
    fullFactorRow06 fullFactorRow54 full_factor_row06_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_06_54 :
    IntegerResidualGenerated.H0.EntryIdentity 6 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 54
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 54) (full_residual_row06_query 54)
    complete_dot_06_54 (by decide +kernel)

theorem complete_dot_06_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 55
    fullFactorRow06 fullFactorRow55 full_factor_row06_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_06_55 :
    IntegerResidualGenerated.H0.EntryIdentity 6 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 55
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 55) (full_residual_row06_query 55)
    complete_dot_06_55 (by decide +kernel)

theorem complete_dot_06_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 56
    fullFactorRow06 fullFactorRow56 full_factor_row06_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_06_56 :
    IntegerResidualGenerated.H0.EntryIdentity 6 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 56
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 56) (full_residual_row06_query 56)
    complete_dot_06_56 (by decide +kernel)

theorem complete_dot_06_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683520664003) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 57
    fullFactorRow06 fullFactorRow57 full_factor_row06_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_06_57 :
    IntegerResidualGenerated.H0.EntryIdentity 6 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 57
    (-181527332438635040) 8061912175603 (-94683520664003)
    (full_gram_row06_query 57) (full_residual_row06_query 57)
    complete_dot_06_57 (by decide +kernel)

theorem complete_dot_06_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 58 k) = 984641448470 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 58
    fullFactorRow06 fullFactorRow58 full_factor_row06_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_06_58 :
    IntegerResidualGenerated.H0.EntryIdentity 6 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 58
    1887770547152490 14977504357530 984641448470
    (full_gram_row06_query 58) (full_residual_row06_query 58)
    complete_dot_06_58 (by decide +kernel)

theorem complete_dot_06_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 59 k) = (-45535405500717) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 59
    fullFactorRow06 fullFactorRow59 full_factor_row06_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_06_59 :
    IntegerResidualGenerated.H0.EntryIdentity 6 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 59
    (-87300526805747190) (-1844367056883) (-45535405500717)
    (full_gram_row06_query 59) (full_residual_row06_query 59)
    complete_dot_06_59 (by decide +kernel)

theorem complete_dot_06_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 60 k) = 984649606963 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 60
    fullFactorRow06 fullFactorRow60 full_factor_row06_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_06_60 :
    IntegerResidualGenerated.H0.EntryIdentity 6 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 60
    1887770547152490 (-663966580563) 984649606963
    (full_gram_row06_query 60) (full_residual_row06_query 60)
    complete_dot_06_60 (by decide +kernel)

theorem complete_dot_06_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 61 k) = (-45535398893885) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 61
    fullFactorRow06 fullFactorRow61 full_factor_row06_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_06_61 :
    IntegerResidualGenerated.H0.EntryIdentity 6 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 61
    (-87300526805747190) (-14510991974115) (-45535398893885)
    (full_gram_row06_query 61) (full_residual_row06_query 61)
    complete_dot_06_61 (by decide +kernel)

theorem complete_dot_06_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 62 k) = 984647864991 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 62
    fullFactorRow06 fullFactorRow62 full_factor_row06_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_06_62 :
    IntegerResidualGenerated.H0.EntryIdentity 6 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 62
    1887770547152490 2675743879809 984647864991
    (full_gram_row06_query 62) (full_residual_row06_query 62)
    complete_dot_06_62 (by decide +kernel)

theorem complete_dot_06_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 63 k) = 984647864991 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 63
    fullFactorRow06 fullFactorRow63 full_factor_row06_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_06_63 :
    IntegerResidualGenerated.H0.EntryIdentity 6 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 63
    1887770547152490 2675743879809 984647864991
    (full_gram_row06_query 63) (full_residual_row06_query 63)
    complete_dot_06_63 (by decide +kernel)

theorem complete_dot_06_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 64
    fullFactorRow06 fullFactorRow64 full_factor_row06_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_06_64 :
    IntegerResidualGenerated.H0.EntryIdentity 6 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 64
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 64) (full_residual_row06_query 64)
    complete_dot_06_64 (by decide +kernel)

theorem complete_dot_06_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 65
    fullFactorRow06 factorRow65 full_factor_row06_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_06_65 :
    IntegerResidualGenerated.H0.EntryIdentity 6 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 65
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 65) (full_residual_row06_query 65)
    complete_dot_06_65 (by decide +kernel)

theorem complete_dot_06_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 66
    fullFactorRow06 factorRow66 full_factor_row06_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_06_66 :
    IntegerResidualGenerated.H0.EntryIdentity 6 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 66
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 66) (full_residual_row06_query 66)
    complete_dot_06_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
