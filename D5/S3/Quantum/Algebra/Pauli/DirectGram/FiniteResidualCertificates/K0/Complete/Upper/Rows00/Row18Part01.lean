/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row18Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_18_42 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row18Part01.full_entry_18_42
   digest: Exact full_entry_18_42 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row47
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row18

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_18_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 42 k) = 57589066895637 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 42
    fullFactorRow18 fullFactorRow42 full_factor_row18_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_18_42 :
    IntegerResidualGenerated.K0.EntryIdentity 18 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 42
    415779953383582884 (-36884730946401) 57589066895637
    (full_gram_row18_query 42) (full_residual_row18_query 42)
    complete_dot_18_42 (by decide +kernel)

theorem complete_dot_18_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 43 k) = 57589064081212 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 43
    fullFactorRow18 fullFactorRow43 full_factor_row18_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_18_43 :
    IntegerResidualGenerated.K0.EntryIdentity 18 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 43
    415779953383582884 (-16565221320876) 57589064081212
    (full_gram_row18_query 43) (full_residual_row18_query 43)
    complete_dot_18_43 (by decide +kernel)

theorem complete_dot_18_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551930467799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 44
    fullFactorRow18 fullFactorRow44 full_factor_row18_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_18_44 :
    IntegerResidualGenerated.K0.EntryIdentity 18 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 44
    126720950987036340 (-2702256249627) 17551930467799
    (full_gram_row18_query 44) (full_residual_row18_query 44)
    complete_dot_18_44 (by decide +kernel)

theorem complete_dot_18_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843235763543 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 45
    fullFactorRow18 fullFactorRow45 full_factor_row18_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_18_45 :
    IntegerResidualGenerated.K0.EntryIdentity 18 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 45
    172142765725633560 15927371424261 23843235763543
    (full_gram_row18_query 45) (full_residual_row18_query 45)
    complete_dot_18_45 (by decide +kernel)

theorem complete_dot_18_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843235763543 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 46
    fullFactorRow18 fullFactorRow46 full_factor_row18_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_18_46 :
    IntegerResidualGenerated.K0.EntryIdentity 18 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 46
    172142765725633560 15927371424261 23843235763543
    (full_gram_row18_query 46) (full_residual_row18_query 46)
    complete_dot_18_46 (by decide +kernel)

theorem complete_dot_18_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279391500982) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 47
    fullFactorRow18 fullFactorRow47 full_factor_row18_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_18_47 :
    IntegerResidualGenerated.K0.EntryIdentity 18 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 47
    (-637357154710120020) 12505099297086 (-88279391500982)
    (full_gram_row18_query 47) (full_residual_row18_query 47)
    complete_dot_18_47 (by decide +kernel)

theorem complete_dot_18_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843240663949 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 48
    fullFactorRow18 fullFactorRow48 full_factor_row18_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_18_48 :
    IntegerResidualGenerated.K0.EntryIdentity 18 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 48
    172142765725633560 (-19452447503577) 23843240663949
    (full_gram_row18_query 48) (full_residual_row18_query 48)
    complete_dot_18_48 (by decide +kernel)

theorem complete_dot_18_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 49 k) = 17551933889702 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 49
    fullFactorRow18 fullFactorRow49 full_factor_row18_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_18_49 :
    IntegerResidualGenerated.K0.EntryIdentity 18 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 49
    126720950987036340 (-27407619137646) 17551933889702
    (full_gram_row18_query 49) (full_residual_row18_query 49)
    complete_dot_18_49 (by decide +kernel)

theorem complete_dot_18_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843241286923 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 50
    fullFactorRow18 fullFactorRow50 full_factor_row18_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_18_50 :
    IntegerResidualGenerated.K0.EntryIdentity 18 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 50
    172142765725633560 (-23950178368479) 23843241286923
    (full_gram_row18_query 50) (full_residual_row18_query 50)
    complete_dot_18_50 (by decide +kernel)

theorem complete_dot_18_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589061924855 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 51
    fullFactorRow18 fullFactorRow51 full_factor_row18_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_18_51 :
    IntegerResidualGenerated.K0.EntryIdentity 18 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 51
    415779953383582884 (-996813273915) 57589061924855
    (full_gram_row18_query 51) (full_residual_row18_query 51)
    complete_dot_18_51 (by decide +kernel)

theorem complete_dot_18_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589066895637 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 52
    fullFactorRow18 fullFactorRow52 full_factor_row18_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_18_52 :
    IntegerResidualGenerated.K0.EntryIdentity 18 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 52
    415779953383582884 (-36884730946401) 57589066895637
    (full_gram_row18_query 52) (full_residual_row18_query 52)
    complete_dot_18_52 (by decide +kernel)

theorem complete_dot_18_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589064081212 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 53
    fullFactorRow18 fullFactorRow53 full_factor_row18_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_18_53 :
    IntegerResidualGenerated.K0.EntryIdentity 18 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 53
    415779953383582884 (-16565221320876) 57589064081212
    (full_gram_row18_query 53) (full_residual_row18_query 53)
    complete_dot_18_53 (by decide +kernel)

theorem complete_dot_18_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551930467799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 54
    fullFactorRow18 fullFactorRow54 full_factor_row18_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_18_54 :
    IntegerResidualGenerated.K0.EntryIdentity 18 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 54
    126720950987036340 (-2702256249627) 17551930467799
    (full_gram_row18_query 54) (full_residual_row18_query 54)
    complete_dot_18_54 (by decide +kernel)

theorem complete_dot_18_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843235763543 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 55
    fullFactorRow18 fullFactorRow55 full_factor_row18_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_18_55 :
    IntegerResidualGenerated.K0.EntryIdentity 18 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 55
    172142765725633560 15927371424261 23843235763543
    (full_gram_row18_query 55) (full_residual_row18_query 55)
    complete_dot_18_55 (by decide +kernel)

theorem complete_dot_18_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843235763543 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 56
    fullFactorRow18 fullFactorRow56 full_factor_row18_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_18_56 :
    IntegerResidualGenerated.K0.EntryIdentity 18 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 56
    172142765725633560 15927371424261 23843235763543
    (full_gram_row18_query 56) (full_residual_row18_query 56)
    complete_dot_18_56 (by decide +kernel)

theorem complete_dot_18_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279391500982) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 57
    fullFactorRow18 fullFactorRow57 full_factor_row18_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_18_57 :
    IntegerResidualGenerated.K0.EntryIdentity 18 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 57
    (-637357154710120020) 12505099297086 (-88279391500982)
    (full_gram_row18_query 57) (full_residual_row18_query 57)
    complete_dot_18_57 (by decide +kernel)

theorem complete_dot_18_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843240663949 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 58
    fullFactorRow18 fullFactorRow58 full_factor_row18_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_18_58 :
    IntegerResidualGenerated.K0.EntryIdentity 18 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 58
    172142765725633560 (-19452447503577) 23843240663949
    (full_gram_row18_query 58) (full_residual_row18_query 58)
    complete_dot_18_58 (by decide +kernel)

theorem complete_dot_18_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 59 k) = 17551933889702 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 59
    fullFactorRow18 fullFactorRow59 full_factor_row18_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_18_59 :
    IntegerResidualGenerated.K0.EntryIdentity 18 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 59
    126720950987036340 (-27407619137646) 17551933889702
    (full_gram_row18_query 59) (full_residual_row18_query 59)
    complete_dot_18_59 (by decide +kernel)

theorem complete_dot_18_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843241286923 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 60
    fullFactorRow18 fullFactorRow60 full_factor_row18_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_18_60 :
    IntegerResidualGenerated.K0.EntryIdentity 18 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 60
    172142765725633560 (-23950178368479) 23843241286923
    (full_gram_row18_query 60) (full_residual_row18_query 60)
    complete_dot_18_60 (by decide +kernel)

theorem complete_dot_18_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589061924855 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 61
    fullFactorRow18 fullFactorRow61 full_factor_row18_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_18_61 :
    IntegerResidualGenerated.K0.EntryIdentity 18 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 61
    415779953383582884 (-996813273915) 57589061924855
    (full_gram_row18_query 61) (full_residual_row18_query 61)
    complete_dot_18_61 (by decide +kernel)

theorem complete_dot_18_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589066895637 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 62
    fullFactorRow18 fullFactorRow62 full_factor_row18_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_18_62 :
    IntegerResidualGenerated.K0.EntryIdentity 18 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 62
    415779953383582884 (-36884730946401) 57589066895637
    (full_gram_row18_query 62) (full_residual_row18_query 62)
    complete_dot_18_62 (by decide +kernel)

theorem complete_dot_18_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589064081212 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 63
    fullFactorRow18 fullFactorRow63 full_factor_row18_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_18_63 :
    IntegerResidualGenerated.K0.EntryIdentity 18 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 63
    415779953383582884 (-16565221320876) 57589064081212
    (full_gram_row18_query 63) (full_residual_row18_query 63)
    complete_dot_18_63 (by decide +kernel)

theorem complete_dot_18_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551930467799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 64
    fullFactorRow18 fullFactorRow64 full_factor_row18_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_18_64 :
    IntegerResidualGenerated.K0.EntryIdentity 18 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 64
    126720950987036340 (-2702256249627) 17551930467799
    (full_gram_row18_query 64) (full_residual_row18_query 64)
    complete_dot_18_64 (by decide +kernel)

theorem complete_dot_18_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 18 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843235763543 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 18 65
    fullFactorRow18 fullFactorRow65 full_factor_row18_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_18_65 :
    IntegerResidualGenerated.K0.EntryIdentity 18 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 18 65
    172142765725633560 15927371424261 23843235763543
    (full_gram_row18_query 65) (full_residual_row18_query 65)
    complete_dot_18_65 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
