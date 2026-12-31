/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row56Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_56_56 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row56Part00.full_entry_56_56
   digest: Exact full_entry_56_56 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row56

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_56_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 56 k) = 159745041554043 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 56
    fullFactorRow56 fullFactorRow56 full_factor_row56_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_56_56 :
    IntegerResidualGenerated.K0.EntryIdentity 56 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 56
    1160542665345899385 7219727450141692761 159745041554043
    (full_gram_row56_query 56) (full_residual_row56_query 56)
    complete_dot_56_56 (by decide +kernel)

theorem complete_dot_56_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128782247171) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 57
    fullFactorRow56 fullFactorRow57 full_factor_row56_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_56_57 :
    IntegerResidualGenerated.K0.EntryIdentity 56 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 57
    (-470215009082123910) 14508880602183 (-65128782247171)
    (full_gram_row56_query 57) (full_residual_row56_query 57)
    complete_dot_56_57 (by decide +kernel)

theorem complete_dot_56_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843241574745 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 58
    fullFactorRow56 fullFactorRow58 full_factor_row56_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_56_58 :
    IntegerResidualGenerated.K0.EntryIdentity 56 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 58
    172142765725633560 (-26028187872885) 23843241574745
    (full_gram_row56_query 58) (full_residual_row56_query 58)
    complete_dot_56_58 (by decide +kernel)

theorem complete_dot_56_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843234460345 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 59
    fullFactorRow56 fullFactorRow59 full_factor_row56_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_56_59 :
    IntegerResidualGenerated.K0.EntryIdentity 56 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 59
    172142765725633560 25336165158315 23843234460345
    (full_gram_row56_query 59) (full_residual_row56_query 59)
    complete_dot_56_59 (by decide +kernel)

theorem complete_dot_56_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843236174937 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 60
    fullFactorRow56 fullFactorRow60 full_factor_row56_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_56_60 :
    IntegerResidualGenerated.K0.EntryIdentity 56 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 60
    172142765725633560 12957200130699 23843236174937
    (full_gram_row56_query 60) (full_residual_row56_query 60)
    complete_dot_56_60 (by decide +kernel)

theorem complete_dot_56_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843231489587 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 61
    fullFactorRow56 fullFactorRow61 full_factor_row56_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_56_61 :
    IntegerResidualGenerated.K0.EntryIdentity 56 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 61
    172142765725633560 46784363556249 23843231489587
    (full_gram_row56_query 61) (full_residual_row56_query 61)
    complete_dot_56_61 (by decide +kernel)

theorem complete_dot_56_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843234149751 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 62
    fullFactorRow56 fullFactorRow62 full_factor_row56_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_56_62 :
    IntegerResidualGenerated.K0.EntryIdentity 56 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 62
    172142765725633560 27578583333477 23843234149751
    (full_gram_row56_query 62) (full_residual_row56_query 62)
    complete_dot_56_62 (by decide +kernel)

theorem complete_dot_56_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843235404747 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 63
    fullFactorRow56 fullFactorRow63 full_factor_row56_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_56_63 :
    IntegerResidualGenerated.K0.EntryIdentity 56 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 63
    172142765725633560 18517797097569 23843235404747
    (full_gram_row56_query 63) (full_residual_row56_query 63)
    complete_dot_56_63 (by decide +kernel)

theorem complete_dot_56_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 64 k) = 30028046818446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 64
    fullFactorRow56 fullFactorRow64 full_factor_row56_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_56_64 :
    IntegerResidualGenerated.K0.EntryIdentity 56 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 64
    216795638824744320 (-42837808012758) 30028046818446
    (full_gram_row56_query 64) (full_residual_row56_query 64)
    complete_dot_56_64 (by decide +kernel)

theorem complete_dot_56_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 65 k) = 30028043923916 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 65
    fullFactorRow56 fullFactorRow65 full_factor_row56_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_56_65 :
    IntegerResidualGenerated.K0.EntryIdentity 56 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 65
    216795638824744320 (-21939958471068) 30028043923916
    (full_gram_row56_query 65) (full_residual_row56_query 65)
    complete_dot_56_65 (by decide +kernel)

theorem complete_dot_56_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 56 k * IntegerResidualGenerated.K0.cnum 66 k) = 90385143544552 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 56 66
    fullFactorRow56 fullFactorRow66 full_factor_row56_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_56_66 :
    IntegerResidualGenerated.K0.EntryIdentity 56 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 56 66
    652560175251144105 (-43712936721696) 90385143544552
    (full_gram_row56_query 66) (full_residual_row56_query 66)
    complete_dot_56_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
