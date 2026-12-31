/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row07Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_07_55 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row07Part02.full_entry_07_55
   digest: Exact full_entry_07_55 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row07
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_07_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 55
    fullFactorRow07 fullFactorRow55 full_factor_row07_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_07_55 :
    IntegerResidualGenerated.H0.EntryIdentity 7 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 55
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 55) (full_residual_row07_query 55)
    complete_dot_07_55 (by decide +kernel)

theorem complete_dot_07_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 56
    fullFactorRow07 fullFactorRow56 full_factor_row07_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_07_56 :
    IntegerResidualGenerated.H0.EntryIdentity 7 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 56
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 56) (full_residual_row07_query 56)
    complete_dot_07_56 (by decide +kernel)

theorem complete_dot_07_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683521063689) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 57
    fullFactorRow07 fullFactorRow57 full_factor_row07_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_07_57 :
    IntegerResidualGenerated.H0.EntryIdentity 7 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 57
    (-181527332438635040) 8828190574489 (-94683521063689)
    (full_gram_row07_query 57) (full_residual_row07_query 57)
    complete_dot_07_57 (by decide +kernel)

theorem complete_dot_07_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 58 k) = 984645199793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 58
    fullFactorRow07 fullFactorRow58 full_factor_row07_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_07_58 :
    IntegerResidualGenerated.H0.EntryIdentity 7 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 58
    1887770547152490 7785464150607 984645199793
    (full_gram_row07_query 58) (full_residual_row07_query 58)
    complete_dot_07_58 (by decide +kernel)

theorem complete_dot_07_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 59 k) = 984648801444 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 59
    fullFactorRow07 fullFactorRow59 full_factor_row07_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_07_59 :
    IntegerResidualGenerated.H0.EntryIdentity 7 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 59
    1887770547152490 880375251756 984648801444
    (full_gram_row07_query 59) (full_residual_row07_query 59)
    complete_dot_07_59 (by decide +kernel)

theorem complete_dot_07_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 60 k) = (-45535395695406) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 60
    fullFactorRow07 fullFactorRow60 full_factor_row07_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_07_60 :
    IntegerResidualGenerated.H0.EntryIdentity 7 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 60
    (-87300526805747190) (-20643119111394) (-45535395695406)
    (full_gram_row07_query 60) (full_residual_row07_query 60)
    complete_dot_07_60 (by decide +kernel)

theorem complete_dot_07_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 61 k) = (-45535390056052) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 61
    fullFactorRow07 fullFactorRow61 full_factor_row07_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_07_61 :
    IntegerResidualGenerated.H0.EntryIdentity 7 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 61
    (-87300526805747190) (-31454894239548) (-45535390056052)
    (full_gram_row07_query 61) (full_residual_row07_query 61)
    complete_dot_07_61 (by decide +kernel)

theorem complete_dot_07_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 62 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 62
    fullFactorRow07 fullFactorRow62 full_factor_row07_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_07_62 :
    IntegerResidualGenerated.H0.EntryIdentity 7 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 62
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 62) (full_residual_row07_query 62)
    complete_dot_07_62 (by decide +kernel)

theorem complete_dot_07_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 63 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 63
    fullFactorRow07 fullFactorRow63 full_factor_row07_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_07_63 :
    IntegerResidualGenerated.H0.EntryIdentity 7 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 63
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 63) (full_residual_row07_query 63)
    complete_dot_07_63 (by decide +kernel)

theorem complete_dot_07_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 64
    fullFactorRow07 fullFactorRow64 full_factor_row07_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_07_64 :
    IntegerResidualGenerated.H0.EntryIdentity 7 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 64
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 64) (full_residual_row07_query 64)
    complete_dot_07_64 (by decide +kernel)

theorem complete_dot_07_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 65
    fullFactorRow07 factorRow65 full_factor_row07_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_07_65 :
    IntegerResidualGenerated.H0.EntryIdentity 7 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 65
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 65) (full_residual_row07_query 65)
    complete_dot_07_65 (by decide +kernel)

theorem complete_dot_07_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723906109814) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 66
    fullFactorRow07 factorRow66 full_factor_row07_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_07_66 :
    IntegerResidualGenerated.H0.EntryIdentity 7 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 66
    (-150929568841545780) (-17323904269386) (-78723906109814)
    (full_gram_row07_query 66) (full_residual_row07_query 66)
    complete_dot_07_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
