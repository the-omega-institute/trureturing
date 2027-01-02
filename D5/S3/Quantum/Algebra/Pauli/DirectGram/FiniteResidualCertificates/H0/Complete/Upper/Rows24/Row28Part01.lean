/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row28Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_28_52 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row28Part01.full_entry_28_52
   digest: Exact full_entry_28_52 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row53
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_28_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 52 k) = (-45535398977383) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 52
    fullFactorRow28 fullFactorRow52 full_factor_row28_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_28_52 :
    IntegerResidualGenerated.H0.EntryIdentity 28 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 52
    (-87300526805747190) (-14350909525017) (-45535398977383)
    (full_gram_row28_query 52) (full_residual_row28_query 52)
    complete_dot_28_52 (by decide +kernel)

theorem complete_dot_28_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 53 k) = 984653902122 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 53
    fullFactorRow28 fullFactorRow53 full_factor_row28_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_28_53 :
    IntegerResidualGenerated.H0.EntryIdentity 28 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 53
    1887770547152490 (-8898649710522) 984653902122
    (full_gram_row28_query 53) (full_residual_row28_query 53)
    complete_dot_28_53 (by decide +kernel)

theorem complete_dot_28_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 54 k) = 984653672960 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 54
    fullFactorRow28 fullFactorRow54 full_factor_row28_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_28_54 :
    IntegerResidualGenerated.H0.EntryIdentity 28 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 54
    1887770547152490 (-8459300094960) 984653672960
    (full_gram_row28_query 54) (full_residual_row28_query 54)
    complete_dot_28_54 (by decide +kernel)

theorem complete_dot_28_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535406876695) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 55
    fullFactorRow28 fullFactorRow55 full_factor_row28_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_28_55 :
    IntegerResidualGenerated.H0.EntryIdentity 28 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 55
    (-87300526805747190) 793659340695 (-45535406876695)
    (full_gram_row28_query 55) (full_residual_row28_query 55)
    complete_dot_28_55 (by decide +kernel)

theorem complete_dot_28_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 56 k) = 984649652778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 56
    fullFactorRow28 fullFactorRow56 full_factor_row28_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_28_56 :
    IntegerResidualGenerated.H0.EntryIdentity 28 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 56
    1887770547152490 (-751803144378) 984649652778
    (full_gram_row28_query 56) (full_residual_row28_query 56)
    complete_dot_28_56 (by decide +kernel)

theorem complete_dot_28_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683534075436) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 57
    fullFactorRow28 fullFactorRow57 full_factor_row28_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_28_57 :
    IntegerResidualGenerated.H0.EntryIdentity 28 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 57
    (-181527332438635040) 33774324934636 (-94683534075436)
    (full_gram_row28_query 57) (full_residual_row28_query 57)
    complete_dot_28_57 (by decide +kernel)

theorem complete_dot_28_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 58 k) = (-78723915934226) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 58
    fullFactorRow28 fullFactorRow58 full_factor_row28_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_28_58 :
    IntegerResidualGenerated.H0.EntryIdentity 28 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 58
    (-150929568841545780) 1511468241426 (-78723915934226)
    (full_gram_row28_query 58) (full_residual_row28_query 58)
    complete_dot_28_58 (by decide +kernel)

theorem complete_dot_28_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 59 k) = (-78723918804506) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 59
    fullFactorRow28 fullFactorRow59 full_factor_row28_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_28_59 :
    IntegerResidualGenerated.H0.EntryIdentity 28 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 59
    (-150929568841545780) 7014371927706 (-78723918804506)
    (full_gram_row28_query 59) (full_residual_row28_query 59)
    complete_dot_28_59 (by decide +kernel)

theorem complete_dot_28_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 60 k) = (-78723916241331) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 60
    fullFactorRow28 fullFactorRow60 full_factor_row28_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_28_60 :
    IntegerResidualGenerated.H0.EntryIdentity 28 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 60
    (-150929568841545780) 2100250254531 (-78723916241331)
    (full_gram_row28_query 60) (full_residual_row28_query 60)
    complete_dot_28_60 (by decide +kernel)

theorem complete_dot_28_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 61 k) = 984656652066 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 61
    fullFactorRow28 fullFactorRow61 full_factor_row28_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_28_61 :
    IntegerResidualGenerated.H0.EntryIdentity 28 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 61
    1887770547152490 (-14170845097266) 984656652066
    (full_gram_row28_query 61) (full_residual_row28_query 61)
    complete_dot_28_61 (by decide +kernel)

theorem complete_dot_28_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 62 k) = (-45535398977383) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 62
    fullFactorRow28 fullFactorRow62 full_factor_row28_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_28_62 :
    IntegerResidualGenerated.H0.EntryIdentity 28 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 62
    (-87300526805747190) (-14350909525017) (-45535398977383)
    (full_gram_row28_query 62) (full_residual_row28_query 62)
    complete_dot_28_62 (by decide +kernel)

theorem complete_dot_28_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 63 k) = 984653902122 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 63
    fullFactorRow28 fullFactorRow63 full_factor_row28_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_28_63 :
    IntegerResidualGenerated.H0.EntryIdentity 28 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 63
    1887770547152490 (-8898649710522) 984653902122
    (full_gram_row28_query 63) (full_residual_row28_query 63)
    complete_dot_28_63 (by decide +kernel)

theorem complete_dot_28_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 64 k) = 984653672960 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 64
    fullFactorRow28 fullFactorRow64 full_factor_row28_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_28_64 :
    IntegerResidualGenerated.H0.EntryIdentity 28 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 64
    1887770547152490 (-8459300094960) 984653672960
    (full_gram_row28_query 64) (full_residual_row28_query 64)
    complete_dot_28_64 (by decide +kernel)

theorem complete_dot_28_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535406876695) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 65
    fullFactorRow28 factorRow65 full_factor_row28_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_28_65 :
    IntegerResidualGenerated.H0.EntryIdentity 28 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 65
    (-87300526805747190) 793659340695 (-45535406876695)
    (full_gram_row28_query 65) (full_residual_row28_query 65)
    complete_dot_28_65 (by decide +kernel)

theorem complete_dot_28_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 66 k) = 984649652778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 66
    fullFactorRow28 factorRow66 full_factor_row28_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_28_66 :
    IntegerResidualGenerated.H0.EntryIdentity 28 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 66
    1887770547152490 (-751803144378) 984649652778
    (full_gram_row28_query 66) (full_residual_row28_query 66)
    complete_dot_28_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
