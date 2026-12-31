/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row26Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_26_50 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row26Part01.full_entry_26_50
   digest: Exact full_entry_26_50 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row26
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row26

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_26_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 50 k) = 17551928929561 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 50
    fullFactorRow26 fullFactorRow50 full_factor_row26_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_26_50 :
    IntegerResidualGenerated.K0.EntryIdentity 26 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 50
    126720950987036340 8403472930347 17551928929561
    (full_gram_row26_query 50) (full_residual_row26_query 50)
    complete_dot_26_50 (by decide +kernel)

theorem complete_dot_26_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589061146809 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 51
    fullFactorRow26 fullFactorRow51 full_factor_row26_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_26_51 :
    IntegerResidualGenerated.K0.EntryIdentity 26 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 51
    415779953383582884 4620502229643 57589061146809
    (full_gram_row26_query 51) (full_residual_row26_query 51)
    complete_dot_26_51 (by decide +kernel)

theorem complete_dot_26_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589065440770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 52
    fullFactorRow26 fullFactorRow52 full_factor_row26_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_26_52 :
    IntegerResidualGenerated.K0.EntryIdentity 26 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 52
    415779953383582884 (-26380921461210) 57589065440770
    (full_gram_row26_query 52) (full_residual_row26_query 52)
    complete_dot_26_52 (by decide +kernel)

theorem complete_dot_26_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589065481491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 53
    fullFactorRow26 fullFactorRow53 full_factor_row26_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_26_53 :
    IntegerResidualGenerated.K0.EntryIdentity 26 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 53
    415779953383582884 (-26674917837543) 57589065481491
    (full_gram_row26_query 53) (full_residual_row26_query 53)
    complete_dot_26_53 (by decide +kernel)

theorem complete_dot_26_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843235266019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 54
    fullFactorRow26 fullFactorRow54 full_factor_row26_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_26_54 :
    IntegerResidualGenerated.K0.EntryIdentity 26 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 54
    172142765725633560 19519381766313 23843235266019
    (full_gram_row26_query 54) (full_residual_row26_query 54)
    complete_dot_26_54 (by decide +kernel)

theorem complete_dot_26_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551932187587 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 55
    fullFactorRow26 fullFactorRow55 full_factor_row26_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_26_55 :
    IntegerResidualGenerated.K0.EntryIdentity 26 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 55
    126720950987036340 (-15118735217751) 17551932187587
    (full_gram_row26_query 55) (full_residual_row26_query 55)
    complete_dot_26_55 (by decide +kernel)

theorem complete_dot_26_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843234414863 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 56
    fullFactorRow26 fullFactorRow56 full_factor_row26_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_26_56 :
    IntegerResidualGenerated.K0.EntryIdentity 26 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 56
    172142765725633560 25664534873901 23843234414863
    (full_gram_row26_query 56) (full_residual_row26_query 56)
    complete_dot_26_56 (by decide +kernel)

theorem complete_dot_26_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279386876051) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 57
    fullFactorRow26 fullFactorRow57 full_factor_row26_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_26_57 :
    IntegerResidualGenerated.K0.EntryIdentity 26 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 57
    (-637357154710120020) (-20885852663577) (-88279386876051)
    (full_gram_row26_query 57) (full_residual_row26_query 57)
    complete_dot_26_57 (by decide +kernel)

theorem complete_dot_26_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843243437489 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 58
    fullFactorRow26 fullFactorRow58 full_factor_row26_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_26_58 :
    IntegerResidualGenerated.K0.EntryIdentity 26 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 58
    172142765725633560 (-39476776709997) 23843243437489
    (full_gram_row26_query 58) (full_residual_row26_query 58)
    complete_dot_26_58 (by decide +kernel)

theorem complete_dot_26_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843245144192 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 59
    fullFactorRow26 fullFactorRow59 full_factor_row26_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_26_59 :
    IntegerResidualGenerated.K0.EntryIdentity 26 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 59
    172142765725633560 (-51798784948416) 23843245144192
    (full_gram_row26_query 59) (full_residual_row26_query 59)
    complete_dot_26_59 (by decide +kernel)

theorem complete_dot_26_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 60 k) = 17551928929561 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 60
    fullFactorRow26 fullFactorRow60 full_factor_row26_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_26_60 :
    IntegerResidualGenerated.K0.EntryIdentity 26 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 60
    126720950987036340 8403472930347 17551928929561
    (full_gram_row26_query 60) (full_residual_row26_query 60)
    complete_dot_26_60 (by decide +kernel)

theorem complete_dot_26_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589061146809 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 61
    fullFactorRow26 fullFactorRow61 full_factor_row26_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_26_61 :
    IntegerResidualGenerated.K0.EntryIdentity 26 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 61
    415779953383582884 4620502229643 57589061146809
    (full_gram_row26_query 61) (full_residual_row26_query 61)
    complete_dot_26_61 (by decide +kernel)

theorem complete_dot_26_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589065440770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 62
    fullFactorRow26 fullFactorRow62 full_factor_row26_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_26_62 :
    IntegerResidualGenerated.K0.EntryIdentity 26 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 62
    415779953383582884 (-26380921461210) 57589065440770
    (full_gram_row26_query 62) (full_residual_row26_query 62)
    complete_dot_26_62 (by decide +kernel)

theorem complete_dot_26_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589065481491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 63
    fullFactorRow26 fullFactorRow63 full_factor_row26_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_26_63 :
    IntegerResidualGenerated.K0.EntryIdentity 26 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 63
    415779953383582884 (-26674917837543) 57589065481491
    (full_gram_row26_query 63) (full_residual_row26_query 63)
    complete_dot_26_63 (by decide +kernel)

theorem complete_dot_26_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843235266019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 64
    fullFactorRow26 fullFactorRow64 full_factor_row26_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_26_64 :
    IntegerResidualGenerated.K0.EntryIdentity 26 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 64
    172142765725633560 19519381766313 23843235266019
    (full_gram_row26_query 64) (full_residual_row26_query 64)
    complete_dot_26_64 (by decide +kernel)

theorem complete_dot_26_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551932187587 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 65
    fullFactorRow26 fullFactorRow65 full_factor_row26_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_26_65 :
    IntegerResidualGenerated.K0.EntryIdentity 26 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 65
    126720950987036340 (-15118735217751) 17551932187587
    (full_gram_row26_query 65) (full_residual_row26_query 65)
    complete_dot_26_65 (by decide +kernel)

theorem complete_dot_26_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 26 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234414863 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 26 66
    fullFactorRow26 fullFactorRow66 full_factor_row26_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_26_66 :
    IntegerResidualGenerated.K0.EntryIdentity 26 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 26 66
    172142765725633560 25664534873901 23843234414863
    (full_gram_row26_query 66) (full_residual_row26_query 66)
    complete_dot_26_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
