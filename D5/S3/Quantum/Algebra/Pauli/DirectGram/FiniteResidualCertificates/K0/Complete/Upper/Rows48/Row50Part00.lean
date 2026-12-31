/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row50Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_50_50 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row50Part00.full_entry_50_50
   digest: Exact full_entry_50_50 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row50

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_50_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 50 k) = 159745031524342 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 50
    fullFactorRow50 fullFactorRow50 full_factor_row50_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_50_50 :
    IntegerResidualGenerated.K0.EntryIdentity 50 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 50
    1160542665345899385 7219799862306170634 159745031524342
    (full_gram_row50_query 50) (full_residual_row50_query 50)
    complete_dot_50_50 (by decide +kernel)

theorem complete_dot_50_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551928438612 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 51
    fullFactorRow50 fullFactorRow51 full_factor_row50_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_50_51 :
    IntegerResidualGenerated.K0.EntryIdentity 50 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 51
    126720950987036340 11948013264924 17551928438612
    (full_gram_row50_query 51) (full_residual_row50_query 51)
    complete_dot_50_51 (by decide +kernel)

theorem complete_dot_50_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 52 k) = 17551931418186 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 52
    fullFactorRow50 fullFactorRow52 full_factor_row50_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_50_52 :
    IntegerResidualGenerated.K0.EntryIdentity 50 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 52
    126720950987036340 (-9563834651778) 17551931418186
    (full_gram_row50_query 52) (full_residual_row50_query 52)
    complete_dot_50_52 (by decide +kernel)

theorem complete_dot_50_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 53 k) = 17551930532876 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 53
    fullFactorRow50 fullFactorRow53 full_factor_row50_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_50_53 :
    IntegerResidualGenerated.K0.EntryIdentity 50 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 53
    126720950987036340 (-3172097417148) 17551930532876
    (full_gram_row50_query 53) (full_residual_row50_query 53)
    complete_dot_50_53 (by decide +kernel)

theorem complete_dot_50_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551931029138 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 54
    fullFactorRow50 fullFactorRow54 full_factor_row50_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_50_54 :
    IntegerResidualGenerated.K0.EntryIdentity 50 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 54
    126720950987036340 (-6754996405674) 17551931029138
    (full_gram_row50_query 54) (full_residual_row50_query 54)
    complete_dot_50_54 (by decide +kernel)

theorem complete_dot_50_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551926936527 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 55
    fullFactorRow50 fullFactorRow55 full_factor_row50_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_50_55 :
    IntegerResidualGenerated.K0.EntryIdentity 50 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 55
    126720950987036340 22792725991629 17551926936527
    (full_gram_row50_query 55) (full_residual_row50_query 55)
    complete_dot_50_55 (by decide +kernel)

theorem complete_dot_50_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551925632917 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 56
    fullFactorRow50 fullFactorRow56 full_factor_row50_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_50_56 :
    IntegerResidualGenerated.K0.EntryIdentity 50 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 56
    126720950987036340 32204494272159 17551925632917
    (full_gram_row50_query 56) (full_residual_row50_query 56)
    complete_dot_50_56 (by decide +kernel)

theorem complete_dot_50_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128778898318) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 57
    fullFactorRow50 fullFactorRow57 full_factor_row50_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_50_57 :
    IntegerResidualGenerated.K0.EntryIdentity 50 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 57
    (-470215009082123910) (-9669077868186) (-65128778898318)
    (full_gram_row50_query 57) (full_residual_row50_query 57)
    complete_dot_50_57 (by decide +kernel)

theorem complete_dot_50_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 58 k) = 30028037145351 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 58
    fullFactorRow50 fullFactorRow58 full_factor_row50_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_50_58 :
    IntegerResidualGenerated.K0.EntryIdentity 50 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 58
    216795638824744320 26999742094677 30028037145351
    (full_gram_row50_query 58) (full_residual_row50_query 58)
    complete_dot_50_58 (by decide +kernel)

theorem complete_dot_50_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 59 k) = 30028033930392 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 59
    fullFactorRow50 fullFactorRow59 full_factor_row50_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_50_59 :
    IntegerResidualGenerated.K0.EntryIdentity 50 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 59
    216795638824744320 50211016278984 30028033930392
    (full_gram_row50_query 59) (full_residual_row50_query 59)
    complete_dot_50_59 (by decide +kernel)

theorem complete_dot_50_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 60 k) = 90385132249038 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 60
    fullFactorRow50 fullFactorRow60 full_factor_row50_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_50_60 :
    IntegerResidualGenerated.K0.EntryIdentity 50 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 60
    652560175251144105 37838110276626 90385132249038
    (full_gram_row50_query 60) (full_residual_row50_query 60)
    complete_dot_50_60 (by decide +kernel)

theorem complete_dot_50_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843235106575 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 61
    fullFactorRow50 fullFactorRow61 full_factor_row50_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_50_61 :
    IntegerResidualGenerated.K0.EntryIdentity 50 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 61
    172142765725633560 20670531252525 23843235106575
    (full_gram_row50_query 61) (full_residual_row50_query 61)
    complete_dot_50_61 (by decide +kernel)

theorem complete_dot_50_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843238086149 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 62
    fullFactorRow50 fullFactorRow62 full_factor_row50_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_50_62 :
    IntegerResidualGenerated.K0.EntryIdentity 50 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 62
    172142765725633560 (-841316664177) 23843238086149
    (full_gram_row50_query 62) (full_residual_row50_query 62)
    complete_dot_50_62 (by decide +kernel)

theorem complete_dot_50_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843237200839 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 63
    fullFactorRow50 fullFactorRow63 full_factor_row50_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_50_63 :
    IntegerResidualGenerated.K0.EntryIdentity 50 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 63
    172142765725633560 5550420570453 23843237200839
    (full_gram_row50_query 63) (full_residual_row50_query 63)
    complete_dot_50_63 (by decide +kernel)

theorem complete_dot_50_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843237697101 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 64
    fullFactorRow50 fullFactorRow64 full_factor_row50_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_50_64 :
    IntegerResidualGenerated.K0.EntryIdentity 50 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 64
    172142765725633560 1967521581927 23843237697101
    (full_gram_row50_query 64) (full_residual_row50_query 64)
    complete_dot_50_64 (by decide +kernel)

theorem complete_dot_50_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843233604490 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 65
    fullFactorRow50 fullFactorRow65 full_factor_row50_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_50_65 :
    IntegerResidualGenerated.K0.EntryIdentity 50 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 65
    172142765725633560 31515243979230 23843233604490
    (full_gram_row50_query 65) (full_residual_row50_query 65)
    complete_dot_50_65 (by decide +kernel)

theorem complete_dot_50_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 50 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843232300880 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 50 66
    fullFactorRow50 fullFactorRow66 full_factor_row50_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_50_66 :
    IntegerResidualGenerated.K0.EntryIdentity 50 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 50 66
    172142765725633560 40927012259760 23843232300880
    (full_gram_row50_query 66) (full_residual_row50_query 66)
    complete_dot_50_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
