/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row29Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_29_53 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row29Part01.full_entry_29_53
   digest: Exact full_entry_29_53 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row29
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row29

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_29_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 53 k) = 17551930461836 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 53
    fullFactorRow29 fullFactorRow53 full_factor_row29_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_29_53 :
    IntegerResidualGenerated.K0.EntryIdentity 29 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 53
    126720950987036340 (-2659204743228) 17551930461836
    (full_gram_row29_query 53) (full_residual_row29_query 53)
    complete_dot_29_53 (by decide +kernel)

theorem complete_dot_29_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843239961354 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 54
    fullFactorRow29 fullFactorRow54 full_factor_row29_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_29_54 :
    IntegerResidualGenerated.K0.EntryIdentity 29 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 54
    172142765725633560 (-14379871092642) 23843239961354
    (full_gram_row29_query 54) (full_residual_row29_query 54)
    complete_dot_29_54 (by decide +kernel)

theorem complete_dot_29_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551923182753 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 55
    fullFactorRow29 fullFactorRow55 full_factor_row29_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_29_55 :
    IntegerResidualGenerated.K0.EntryIdentity 29 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 55
    126720950987036340 49894122164931 17551923182753
    (full_gram_row29_query 55) (full_residual_row29_query 55)
    complete_dot_29_55 (by decide +kernel)

theorem complete_dot_29_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843239241933 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 56
    fullFactorRow29 fullFactorRow56 full_factor_row29_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_29_56 :
    IntegerResidualGenerated.K0.EntryIdentity 29 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 56
    172142765725633560 (-9185814781209) 23843239241933
    (full_gram_row29_query 56) (full_residual_row29_query 56)
    complete_dot_29_56 (by decide +kernel)

theorem complete_dot_29_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279389051313) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 57
    fullFactorRow29 fullFactorRow57 full_factor_row29_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_29_57 :
    IntegerResidualGenerated.K0.EntryIdentity 29 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 57
    (-637357154710120020) (-5180954808051) (-88279389051313)
    (full_gram_row29_query 57) (full_residual_row29_query 57)
    complete_dot_29_57 (by decide +kernel)

theorem complete_dot_29_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589063509127 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 58
    fullFactorRow29 fullFactorRow58 full_factor_row29_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_29_58 :
    IntegerResidualGenerated.K0.EntryIdentity 29 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 58
    415779953383582884 (-12434897484171) 57589063509127
    (full_gram_row29_query 58) (full_residual_row29_query 58)
    complete_dot_29_58 (by decide +kernel)

theorem complete_dot_29_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589059620959 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 59
    fullFactorRow29 fullFactorRow59 full_factor_row29_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_29_59 :
    IntegerResidualGenerated.K0.EntryIdentity 29 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 59
    415779953383582884 15636792861693 57589059620959
    (full_gram_row29_query 59) (full_residual_row29_query 59)
    complete_dot_29_59 (by decide +kernel)

theorem complete_dot_29_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589061827107 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 60
    fullFactorRow29 fullFactorRow60 full_factor_row29_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_29_60 :
    IntegerResidualGenerated.K0.EntryIdentity 29 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 60
    415779953383582884 (-291094902711) 57589061827107
    (full_gram_row29_query 60) (full_residual_row29_query 60)
    complete_dot_29_60 (by decide +kernel)

theorem complete_dot_29_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843237828634 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 61
    fullFactorRow29 fullFactorRow61 full_factor_row29_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_29_61 :
    IntegerResidualGenerated.K0.EntryIdentity 29 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 61
    172142765725633560 1017883179918 23843237828634
    (full_gram_row29_query 61) (full_residual_row29_query 61)
    complete_dot_29_61 (by decide +kernel)

theorem complete_dot_29_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843232640621 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 62
    fullFactorRow29 fullFactorRow62 full_factor_row29_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_29_62 :
    IntegerResidualGenerated.K0.EntryIdentity 29 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 62
    172142765725633560 38474159360967 23843232640621
    (full_gram_row29_query 62) (full_residual_row29_query 62)
    complete_dot_29_62 (by decide +kernel)

theorem complete_dot_29_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 63 k) = 17551930461836 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 63
    fullFactorRow29 fullFactorRow63 full_factor_row29_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_29_63 :
    IntegerResidualGenerated.K0.EntryIdentity 29 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 63
    126720950987036340 (-2659204743228) 17551930461836
    (full_gram_row29_query 63) (full_residual_row29_query 63)
    complete_dot_29_63 (by decide +kernel)

theorem complete_dot_29_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843239961354 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 64
    fullFactorRow29 fullFactorRow64 full_factor_row29_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_29_64 :
    IntegerResidualGenerated.K0.EntryIdentity 29 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 64
    172142765725633560 (-14379871092642) 23843239961354
    (full_gram_row29_query 64) (full_residual_row29_query 64)
    complete_dot_29_64 (by decide +kernel)

theorem complete_dot_29_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551923182753 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 65
    fullFactorRow29 fullFactorRow65 full_factor_row29_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_29_65 :
    IntegerResidualGenerated.K0.EntryIdentity 29 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 65
    126720950987036340 49894122164931 17551923182753
    (full_gram_row29_query 65) (full_residual_row29_query 65)
    complete_dot_29_65 (by decide +kernel)

theorem complete_dot_29_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843239241933 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 66
    fullFactorRow29 fullFactorRow66 full_factor_row29_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_29_66 :
    IntegerResidualGenerated.K0.EntryIdentity 29 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 66
    172142765725633560 (-9185814781209) 23843239241933
    (full_gram_row29_query 66) (full_residual_row29_query 66)
    complete_dot_29_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
