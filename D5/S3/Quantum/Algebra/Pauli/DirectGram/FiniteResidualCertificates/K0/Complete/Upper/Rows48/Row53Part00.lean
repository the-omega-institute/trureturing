/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row53Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_53_53 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row53Part00.full_entry_53_53
   digest: Exact full_entry_53_53 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row53

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_53_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 53 k) = 159745045430340 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 53
    fullFactorRow53 fullFactorRow53 full_factor_row53_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_53_53 :
    IntegerResidualGenerated.K0.EntryIdentity 53 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 53
    1160542665345899385 7219699464157272180 159745045430340
    (full_gram_row53_query 53) (full_residual_row53_query 53)
    complete_dot_53_53 (by decide +kernel)

theorem complete_dot_53_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551932842149 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 54
    fullFactorRow53 fullFactorRow54 full_factor_row53_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_53_54 :
    IntegerResidualGenerated.K0.EntryIdentity 53 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 54
    126720950987036340 (-19844524272177) 17551932842149
    (full_gram_row53_query 54) (full_residual_row53_query 54)
    complete_dot_53_54 (by decide +kernel)

theorem complete_dot_53_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551936366846 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 55
    fullFactorRow53 fullFactorRow55 full_factor_row53_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_53_55 :
    IntegerResidualGenerated.K0.EntryIdentity 53 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 55
    126720950987036340 (-45292036505958) 17551936366846
    (full_gram_row53_query 55) (full_residual_row53_query 55)
    complete_dot_53_55 (by decide +kernel)

theorem complete_dot_53_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551930757282 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 56
    fullFactorRow53 fullFactorRow56 full_factor_row53_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_53_56 :
    IntegerResidualGenerated.K0.EntryIdentity 53 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 56
    126720950987036340 (-4792257796986) 17551930757282
    (full_gram_row53_query 56) (full_residual_row53_query 56)
    complete_dot_53_56 (by decide +kernel)

theorem complete_dot_53_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128774512217) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 57
    fullFactorRow53 fullFactorRow57 full_factor_row53_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_53_57 :
    IntegerResidualGenerated.K0.EntryIdentity 53 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 57
    (-470215009082123910) (-41335731443259) (-65128774512217)
    (full_gram_row53_query 57) (full_residual_row53_query 57)
    complete_dot_53_57 (by decide +kernel)

theorem complete_dot_53_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843236055287 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 58
    fullFactorRow53 fullFactorRow58 full_factor_row53_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_53_58 :
    IntegerResidualGenerated.K0.EntryIdentity 53 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 58
    172142765725633560 13821045970149 23843236055287
    (full_gram_row53_query 58) (full_residual_row53_query 58)
    complete_dot_53_58 (by decide +kernel)

theorem complete_dot_53_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843238301070 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 59
    fullFactorRow53 fullFactorRow59 full_factor_row53_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_53_59 :
    IntegerResidualGenerated.K0.EntryIdentity 53 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 59
    172142765725633560 (-2392997497110) 23843238301070
    (full_gram_row53_query 59) (full_residual_row53_query 59)
    complete_dot_53_59 (by decide +kernel)

theorem complete_dot_53_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843238551875 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 60
    fullFactorRow53 fullFactorRow60 full_factor_row53_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_53_60 :
    IntegerResidualGenerated.K0.EntryIdentity 53 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 60
    172142765725633560 (-4203752664375) 23843238551875
    (full_gram_row53_query 60) (full_residual_row53_query 60)
    complete_dot_53_60 (by decide +kernel)

theorem complete_dot_53_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 61 k) = 30028044478821 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 61
    fullFactorRow53 fullFactorRow61 full_factor_row53_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_53_61 :
    IntegerResidualGenerated.K0.EntryIdentity 53 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 61
    216795638824744320 (-25946246607633) 30028044478821
    (full_gram_row53_query 61) (full_residual_row53_query 61)
    complete_dot_53_61 (by decide +kernel)

theorem complete_dot_53_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 62 k) = 30028042325436 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 62
    fullFactorRow53 fullFactorRow62 full_factor_row53_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_53_62 :
    IntegerResidualGenerated.K0.EntryIdentity 53 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 62
    216795638824744320 (-10399295726028) 30028042325436
    (full_gram_row53_query 62) (full_residual_row53_query 62)
    complete_dot_53_62 (by decide +kernel)

theorem complete_dot_53_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 63 k) = 90385142625432 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 63
    fullFactorRow53 fullFactorRow63 full_factor_row53_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_53_63 :
    IntegerResidualGenerated.K0.EntryIdentity 53 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 63
    652560175251144105 (-37077098961936) 90385142625432
    (full_gram_row53_query 63) (full_residual_row53_query 63)
    complete_dot_53_63 (by decide +kernel)

theorem complete_dot_53_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843232859157 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 64
    fullFactorRow53 fullFactorRow64 full_factor_row53_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_53_64 :
    IntegerResidualGenerated.K0.EntryIdentity 53 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 64
    172142765725633560 36896379048639 23843232859157
    (full_gram_row53_query 64) (full_residual_row53_query 64)
    complete_dot_53_64 (by decide +kernel)

theorem complete_dot_53_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843236383854 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 65
    fullFactorRow53 fullFactorRow65 full_factor_row53_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_53_65 :
    IntegerResidualGenerated.K0.EntryIdentity 53 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 65
    172142765725633560 11448866814858 23843236383854
    (full_gram_row53_query 65) (full_residual_row53_query 65)
    complete_dot_53_65 (by decide +kernel)

theorem complete_dot_53_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 53 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843230774290 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 53 66
    fullFactorRow53 fullFactorRow66 full_factor_row53_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_53_66 :
    IntegerResidualGenerated.K0.EntryIdentity 53 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 53 66
    172142765725633560 51948645523830 23843230774290
    (full_gram_row53_query 66) (full_residual_row53_query 66)
    complete_dot_53_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
