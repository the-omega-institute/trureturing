/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row48Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_48_48 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row48Part00.full_entry_48_48
   digest: Exact full_entry_48_48 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row48

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_48_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 48 k) = 159745034272047 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 48
    fullFactorRow48 fullFactorRow48 full_factor_row48_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_48_48 :
    IntegerResidualGenerated.K0.EntryIdentity 48 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 48
    1160542665345899385 7219780024499799669 159745034272047
    (full_gram_row48_query 48) (full_residual_row48_query 48)
    complete_dot_48_48 (by decide +kernel)

theorem complete_dot_48_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 49 k) = 90385140810258 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 49
    fullFactorRow48 fullFactorRow49 full_factor_row48_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_48_49 :
    IntegerResidualGenerated.K0.EntryIdentity 48 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 49
    652560175251144105 (-23971954726434) 90385140810258
    (full_gram_row48_query 49) (full_residual_row48_query 49)
    complete_dot_48_49 (by decide +kernel)

theorem complete_dot_48_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 50 k) = 90385136724998 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 50
    fullFactorRow48 fullFactorRow50 full_factor_row48_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_48_50 :
    IntegerResidualGenerated.K0.EntryIdentity 48 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 50
    652560175251144105 5522695119546 90385136724998
    (full_gram_row48_query 50) (full_residual_row48_query 50)
    complete_dot_48_50 (by decide +kernel)

theorem complete_dot_48_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551928351599 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 51
    fullFactorRow48 fullFactorRow51 full_factor_row48_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_48_51 :
    IntegerResidualGenerated.K0.EntryIdentity 48 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 51
    126720950987036340 12576227372973 17551928351599
    (full_gram_row48_query 51) (full_residual_row48_query 51)
    complete_dot_48_51 (by decide +kernel)

theorem complete_dot_48_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 52 k) = 17551929293111 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 52
    fullFactorRow48 fullFactorRow52 full_factor_row48_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_48_52 :
    IntegerResidualGenerated.K0.EntryIdentity 48 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 52
    126720950987036340 5778724456197 17551929293111
    (full_gram_row48_query 52) (full_residual_row48_query 52)
    complete_dot_48_52 (by decide +kernel)

theorem complete_dot_48_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 53 k) = 17551930016532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 53
    fullFactorRow48 fullFactorRow53 full_factor_row48_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_48_53 :
    IntegerResidualGenerated.K0.EntryIdentity 48 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 53
    126720950987036340 555789052764 17551930016532
    (full_gram_row48_query 53) (full_residual_row48_query 53)
    complete_dot_48_53 (by decide +kernel)

theorem complete_dot_48_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551934474019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 54
    fullFactorRow48 fullFactorRow54 full_factor_row48_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_48_54 :
    IntegerResidualGenerated.K0.EntryIdentity 48 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 54
    126720950987036340 (-31626255237687) 17551934474019
    (full_gram_row48_query 54) (full_residual_row48_query 54)
    complete_dot_48_54 (by decide +kernel)

theorem complete_dot_48_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551932943749 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 55
    fullFactorRow48 fullFactorRow55 full_factor_row48_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_48_55 :
    IntegerResidualGenerated.K0.EntryIdentity 48 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 55
    126720950987036340 (-20578053208977) 17551932943749
    (full_gram_row48_query 55) (full_residual_row48_query 55)
    complete_dot_48_55 (by decide +kernel)

theorem complete_dot_48_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551933012969 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 56
    fullFactorRow48 fullFactorRow56 full_factor_row48_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_48_56 :
    IntegerResidualGenerated.K0.EntryIdentity 48 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 56
    126720950987036340 (-21077805896037) 17551933012969
    (full_gram_row48_query 56) (full_residual_row48_query 56)
    complete_dot_48_56 (by decide +kernel)

theorem complete_dot_48_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128774941150) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 57
    fullFactorRow48 fullFactorRow57 full_factor_row48_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_48_57 :
    IntegerResidualGenerated.K0.EntryIdentity 48 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 57
    (-470215009082123910) (-38238932551050) (-65128774941150)
    (full_gram_row48_query 57) (full_residual_row48_query 57)
    complete_dot_48_57 (by decide +kernel)

theorem complete_dot_48_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 58 k) = 90385136451288 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 58
    fullFactorRow48 fullFactorRow58 full_factor_row48_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_48_58 :
    IntegerResidualGenerated.K0.EntryIdentity 48 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 58
    652560175251144105 7498819187376 90385136451288
    (full_gram_row48_query 58) (full_residual_row48_query 58)
    complete_dot_48_58 (by decide +kernel)

theorem complete_dot_48_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 59 k) = 30028041780654 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 59
    fullFactorRow48 fullFactorRow59 full_factor_row48_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_48_59 :
    IntegerResidualGenerated.K0.EntryIdentity 48 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 59
    216795638824744320 (-6466093351542) 30028041780654
    (full_gram_row48_query 59) (full_residual_row48_query 59)
    complete_dot_48_59 (by decide +kernel)

theorem complete_dot_48_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 60 k) = 30028037695394 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 60
    fullFactorRow48 fullFactorRow60 full_factor_row48_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_48_60 :
    IntegerResidualGenerated.K0.EntryIdentity 48 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 60
    216795638824744320 23028556494438 30028037695394
    (full_gram_row48_query 60) (full_residual_row48_query 60)
    complete_dot_48_60 (by decide +kernel)

theorem complete_dot_48_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843232041491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 61
    fullFactorRow48 fullFactorRow61 full_factor_row48_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_48_61 :
    IntegerResidualGenerated.K0.EntryIdentity 48 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 61
    172142765725633560 42799741958457 23843232041491
    (full_gram_row48_query 61) (full_residual_row48_query 61)
    complete_dot_48_61 (by decide +kernel)

theorem complete_dot_48_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843232983003 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 62
    fullFactorRow48 fullFactorRow62 full_factor_row48_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_48_62 :
    IntegerResidualGenerated.K0.EntryIdentity 48 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 62
    172142765725633560 36002239041681 23843232983003
    (full_gram_row48_query 62) (full_residual_row48_query 62)
    complete_dot_48_62 (by decide +kernel)

theorem complete_dot_48_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843233706424 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 63
    fullFactorRow48 fullFactorRow63 full_factor_row48_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_48_63 :
    IntegerResidualGenerated.K0.EntryIdentity 48 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 63
    172142765725633560 30779303638248 23843233706424
    (full_gram_row48_query 63) (full_residual_row48_query 63)
    complete_dot_48_63 (by decide +kernel)

theorem complete_dot_48_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843238163911 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 64
    fullFactorRow48 fullFactorRow64 full_factor_row48_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_48_64 :
    IntegerResidualGenerated.K0.EntryIdentity 48 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 64
    172142765725633560 (-1402740652203) 23843238163911
    (full_gram_row48_query 64) (full_residual_row48_query 64)
    complete_dot_48_64 (by decide +kernel)

theorem complete_dot_48_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843236633641 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 65
    fullFactorRow48 fullFactorRow65 full_factor_row48_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_48_65 :
    IntegerResidualGenerated.K0.EntryIdentity 48 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 65
    172142765725633560 9645461376507 23843236633641
    (full_gram_row48_query 65) (full_residual_row48_query 65)
    complete_dot_48_65 (by decide +kernel)

theorem complete_dot_48_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 48 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843236702861 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 48 66
    fullFactorRow48 fullFactorRow66 full_factor_row48_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_48_66 :
    IntegerResidualGenerated.K0.EntryIdentity 48 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 48 66
    172142765725633560 9145708689447 23843236702861
    (full_gram_row48_query 66) (full_residual_row48_query 66)
    complete_dot_48_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
