/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row25Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_25_49 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row25Part01.full_entry_25_49
   digest: Exact full_entry_25_49 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row25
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row25

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_25_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 49 k) = 17551935327013 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 49
    fullFactorRow25 fullFactorRow49 full_factor_row25_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_25_49 :
    IntegerResidualGenerated.K0.EntryIdentity 25 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 49
    126720950987036340 (-37784678288049) 17551935327013
    (full_gram_row25_query 49) (full_residual_row25_query 49)
    complete_dot_25_49 (by decide +kernel)

theorem complete_dot_25_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843245661834 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 50
    fullFactorRow25 fullFactorRow50 full_factor_row25_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_25_50 :
    IntegerResidualGenerated.K0.EntryIdentity 25 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 50
    172142765725633560 (-55536042683682) 23843245661834
    (full_gram_row25_query 50) (full_residual_row25_query 50)
    complete_dot_25_50 (by decide +kernel)

theorem complete_dot_25_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589060594875 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 51
    fullFactorRow25 fullFactorRow51 full_factor_row25_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_25_51 :
    IntegerResidualGenerated.K0.EntryIdentity 25 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 51
    415779953383582884 8605340420625 57589060594875
    (full_gram_row25_query 51) (full_residual_row25_query 51)
    complete_dot_25_51 (by decide +kernel)

theorem complete_dot_25_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589065689157 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 52
    fullFactorRow25 fullFactorRow52 full_factor_row25_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_25_52 :
    IntegerResidualGenerated.K0.EntryIdentity 25 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 52
    415779953383582884 (-28174219217361) 57589065689157
    (full_gram_row25_query 52) (full_residual_row25_query 52)
    complete_dot_25_52 (by decide +kernel)

theorem complete_dot_25_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589065415514 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 53
    fullFactorRow25 fullFactorRow53 full_factor_row25_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_25_53 :
    IntegerResidualGenerated.K0.EntryIdentity 25 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 53
    415779953383582884 (-26198578874322) 57589065415514
    (full_gram_row25_query 53) (full_residual_row25_query 53)
    complete_dot_25_53 (by decide +kernel)

theorem complete_dot_25_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843233558820 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 54
    fullFactorRow25 fullFactorRow54 full_factor_row25_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_25_54 :
    IntegerResidualGenerated.K0.EntryIdentity 25 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 54
    172142765725633560 31844971012140 23843233558820
    (full_gram_row25_query 54) (full_residual_row25_query 54)
    complete_dot_25_54 (by decide +kernel)

theorem complete_dot_25_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551932054400 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 55
    fullFactorRow25 fullFactorRow55 full_factor_row25_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_25_55 :
    IntegerResidualGenerated.K0.EntryIdentity 25 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 55
    126720950987036340 (-14157155311200) 17551932054400
    (full_gram_row25_query 55) (full_residual_row25_query 55)
    complete_dot_25_55 (by decide +kernel)

theorem complete_dot_25_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843230809746 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 56
    fullFactorRow25 fullFactorRow56 full_factor_row25_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_25_56 :
    IntegerResidualGenerated.K0.EntryIdentity 25 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 56
    172142765725633560 51692661252342 23843230809746
    (full_gram_row25_query 56) (full_residual_row25_query 56)
    complete_dot_25_56 (by decide +kernel)

theorem complete_dot_25_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279392947009) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 57
    fullFactorRow25 fullFactorRow57 full_factor_row25_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_25_57 :
    IntegerResidualGenerated.K0.EntryIdentity 25 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 57
    (-637357154710120020) 22945085988957 (-88279392947009)
    (full_gram_row25_query 57) (full_residual_row25_query 57)
    complete_dot_25_57 (by decide +kernel)

theorem complete_dot_25_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843240286016 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 58
    fullFactorRow25 fullFactorRow58 full_factor_row25_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_25_58 :
    IntegerResidualGenerated.K0.EntryIdentity 25 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 58
    172142765725633560 (-16723857034368) 23843240286016
    (full_gram_row25_query 58) (full_residual_row25_query 58)
    complete_dot_25_58 (by decide +kernel)

theorem complete_dot_25_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 59 k) = 17551935327013 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 59
    fullFactorRow25 fullFactorRow59 full_factor_row25_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_25_59 :
    IntegerResidualGenerated.K0.EntryIdentity 25 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 59
    126720950987036340 (-37784678288049) 17551935327013
    (full_gram_row25_query 59) (full_residual_row25_query 59)
    complete_dot_25_59 (by decide +kernel)

theorem complete_dot_25_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843245661834 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 60
    fullFactorRow25 fullFactorRow60 full_factor_row25_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_25_60 :
    IntegerResidualGenerated.K0.EntryIdentity 25 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 60
    172142765725633560 (-55536042683682) 23843245661834
    (full_gram_row25_query 60) (full_residual_row25_query 60)
    complete_dot_25_60 (by decide +kernel)

theorem complete_dot_25_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 61 k) = 57589060594875 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 61
    fullFactorRow25 fullFactorRow61 full_factor_row25_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_25_61 :
    IntegerResidualGenerated.K0.EntryIdentity 25 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 61
    415779953383582884 8605340420625 57589060594875
    (full_gram_row25_query 61) (full_residual_row25_query 61)
    complete_dot_25_61 (by decide +kernel)

theorem complete_dot_25_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 62 k) = 57589065689157 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 62
    fullFactorRow25 fullFactorRow62 full_factor_row25_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_25_62 :
    IntegerResidualGenerated.K0.EntryIdentity 25 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 62
    415779953383582884 (-28174219217361) 57589065689157
    (full_gram_row25_query 62) (full_residual_row25_query 62)
    complete_dot_25_62 (by decide +kernel)

theorem complete_dot_25_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 63 k) = 57589065415514 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 63
    fullFactorRow25 fullFactorRow63 full_factor_row25_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_25_63 :
    IntegerResidualGenerated.K0.EntryIdentity 25 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 63
    415779953383582884 (-26198578874322) 57589065415514
    (full_gram_row25_query 63) (full_residual_row25_query 63)
    complete_dot_25_63 (by decide +kernel)

theorem complete_dot_25_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843233558820 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 64
    fullFactorRow25 fullFactorRow64 full_factor_row25_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_25_64 :
    IntegerResidualGenerated.K0.EntryIdentity 25 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 64
    172142765725633560 31844971012140 23843233558820
    (full_gram_row25_query 64) (full_residual_row25_query 64)
    complete_dot_25_64 (by decide +kernel)

theorem complete_dot_25_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 65 k) = 17551932054400 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 65
    fullFactorRow25 fullFactorRow65 full_factor_row25_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_25_65 :
    IntegerResidualGenerated.K0.EntryIdentity 25 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 65
    126720950987036340 (-14157155311200) 17551932054400
    (full_gram_row25_query 65) (full_residual_row25_query 65)
    complete_dot_25_65 (by decide +kernel)

theorem complete_dot_25_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 25 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843230809746 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 25 66
    fullFactorRow25 fullFactorRow66 full_factor_row25_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_25_66 :
    IntegerResidualGenerated.K0.EntryIdentity 25 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 25 66
    172142765725633560 51692661252342 23843230809746
    (full_gram_row25_query 66) (full_residual_row25_query 66)
    complete_dot_25_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
