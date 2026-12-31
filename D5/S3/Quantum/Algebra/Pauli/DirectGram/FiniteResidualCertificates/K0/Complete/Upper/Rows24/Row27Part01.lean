/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row27Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_27_51 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row27Part01.full_entry_27_51
   digest: Exact full_entry_27_51 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row27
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row27

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_27_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551934608764 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 51
    fullFactorRow27 fullFactorRow51 full_factor_row27_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_27_51 :
    IntegerResidualGenerated.K0.EntryIdentity 27 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 51
    126720950987036340 (-32599083550572) 17551934608764
    (full_gram_row27_query 51) (full_residual_row27_query 51)
    complete_dot_27_51 (by decide +kernel)

theorem complete_dot_27_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843239285551 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 52
    fullFactorRow27 fullFactorRow52 full_factor_row27_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_27_52 :
    IntegerResidualGenerated.K0.EntryIdentity 27 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 52
    172142765725633560 (-9500726839923) 23843239285551
    (full_gram_row27_query 52) (full_residual_row27_query 52)
    complete_dot_27_52 (by decide +kernel)

theorem complete_dot_27_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843243987330 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 53
    fullFactorRow27 fullFactorRow53 full_factor_row27_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_27_53 :
    IntegerResidualGenerated.K0.EntryIdentity 27 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 53
    172142765725633560 (-43446503916090) 23843243987330
    (full_gram_row27_query 53) (full_residual_row27_query 53)
    complete_dot_27_53 (by decide +kernel)

theorem complete_dot_27_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843238962753 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 54
    fullFactorRow27 fullFactorRow54 full_factor_row27_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_27_54 :
    IntegerResidualGenerated.K0.EntryIdentity 27 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 54
    172142765725633560 (-7170198555069) 23843238962753
    (full_gram_row27_query 54) (full_residual_row27_query 54)
    complete_dot_27_54 (by decide +kernel)

theorem complete_dot_27_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551921552219 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 55
    fullFactorRow27 fullFactorRow55 full_factor_row27_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_27_55 :
    IntegerResidualGenerated.K0.EntryIdentity 27 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 55
    126720950987036340 61666207513713 17551921552219
    (full_gram_row27_query 55) (full_residual_row27_query 55)
    complete_dot_27_55 (by decide +kernel)

theorem complete_dot_27_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843236894658 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 56
    fullFactorRow27 fullFactorRow56 full_factor_row27_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_27_56 :
    IntegerResidualGenerated.K0.EntryIdentity 27 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 56
    172142765725633560 7760977887366 23843236894658
    (full_gram_row27_query 56) (full_residual_row27_query 56)
    complete_dot_27_56 (by decide +kernel)

theorem complete_dot_27_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279380617776) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 57
    fullFactorRow27 fullFactorRow57 full_factor_row27_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_27_57 :
    IntegerResidualGenerated.K0.EntryIdentity 27 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 57
    (-637357154710120020) (-66069177535152) (-88279380617776)
    (full_gram_row27_query 57) (full_residual_row27_query 57)
    complete_dot_27_57 (by decide +kernel)

theorem complete_dot_27_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589060985486 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 58
    fullFactorRow27 fullFactorRow58 full_factor_row27_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_27_58 :
    IntegerResidualGenerated.K0.EntryIdentity 27 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 58
    415779953383582884 5785217669322 57589060985486
    (full_gram_row27_query 58) (full_residual_row27_query 58)
    complete_dot_27_58 (by decide +kernel)

theorem complete_dot_27_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589056182030 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 59
    fullFactorRow27 fullFactorRow59 full_factor_row27_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_27_59 :
    IntegerResidualGenerated.K0.EntryIdentity 27 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 59
    415779953383582884 40465079604810 57589056182030
    (full_gram_row27_query 59) (full_residual_row27_query 59)
    complete_dot_27_59 (by decide +kernel)

theorem complete_dot_27_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589058874135 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 60
    fullFactorRow27 fullFactorRow60 full_factor_row27_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_27_60 :
    IntegerResidualGenerated.K0.EntryIdentity 27 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 60
    415779953383582884 21028692612645 57589058874135
    (full_gram_row27_query 60) (full_residual_row27_query 60)
    complete_dot_27_60 (by decide +kernel)

theorem complete_dot_27_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551934608764 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 61
    fullFactorRow27 fullFactorRow61 full_factor_row27_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_27_61 :
    IntegerResidualGenerated.K0.EntryIdentity 27 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 61
    126720950987036340 (-32599083550572) 17551934608764
    (full_gram_row27_query 61) (full_residual_row27_query 61)
    complete_dot_27_61 (by decide +kernel)

theorem complete_dot_27_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843239285551 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 62
    fullFactorRow27 fullFactorRow62 full_factor_row27_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_27_62 :
    IntegerResidualGenerated.K0.EntryIdentity 27 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 62
    172142765725633560 (-9500726839923) 23843239285551
    (full_gram_row27_query 62) (full_residual_row27_query 62)
    complete_dot_27_62 (by decide +kernel)

theorem complete_dot_27_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843243987330 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 63
    fullFactorRow27 fullFactorRow63 full_factor_row27_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_27_63 :
    IntegerResidualGenerated.K0.EntryIdentity 27 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 63
    172142765725633560 (-43446503916090) 23843243987330
    (full_gram_row27_query 63) (full_residual_row27_query 63)
    complete_dot_27_63 (by decide +kernel)

theorem complete_dot_27_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843238962753 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 64
    fullFactorRow27 fullFactorRow64 full_factor_row27_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_27_64 :
    IntegerResidualGenerated.K0.EntryIdentity 27 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 64
    172142765725633560 (-7170198555069) 23843238962753
    (full_gram_row27_query 64) (full_residual_row27_query 64)
    complete_dot_27_64 (by decide +kernel)

theorem complete_dot_27_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551921552219 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 65
    fullFactorRow27 fullFactorRow65 full_factor_row27_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_27_65 :
    IntegerResidualGenerated.K0.EntryIdentity 27 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 65
    126720950987036340 61666207513713 17551921552219
    (full_gram_row27_query 65) (full_residual_row27_query 65)
    complete_dot_27_65 (by decide +kernel)

theorem complete_dot_27_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 27 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843236894658 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 27 66
    fullFactorRow27 fullFactorRow66 full_factor_row27_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_27_66 :
    IntegerResidualGenerated.K0.EntryIdentity 27 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 27 66
    172142765725633560 7760977887366 23843236894658
    (full_gram_row27_query 66) (full_residual_row27_query 66)
    complete_dot_27_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
