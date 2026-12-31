/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row52Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_52_52 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row52Part00.full_entry_52_52
   digest: Exact full_entry_52_52 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row52

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_52_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 52 k) = 159745035360947 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 52
    fullFactorRow52 fullFactorRow52 full_factor_row52_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_52_52 :
    IntegerResidualGenerated.K0.EntryIdentity 52 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 52
    1160542665345899385 7219772162888979969 159745035360947
    (full_gram_row52_query 52) (full_residual_row52_query 52)
    complete_dot_52_52 (by decide +kernel)

theorem complete_dot_52_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 53 k) = 90385143165620 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 53
    fullFactorRow52 fullFactorRow53 full_factor_row52_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_52_53 :
    IntegerResidualGenerated.K0.EntryIdentity 52 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 53
    652560175251144105 (-40977133699260) 90385143165620
    (full_gram_row52_query 53) (full_residual_row52_query 53)
    complete_dot_52_53 (by decide +kernel)

theorem complete_dot_52_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551932639142 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 54
    fullFactorRow52 fullFactorRow54 full_factor_row52_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_52_54 :
    IntegerResidualGenerated.K0.EntryIdentity 52 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 54
    126720950987036340 (-18378859814766) 17551932639142
    (full_gram_row52_query 54) (full_residual_row52_query 54)
    complete_dot_52_54 (by decide +kernel)

theorem complete_dot_52_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 55 k) = 17551934823803 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 55
    fullFactorRow52 fullFactorRow55 full_factor_row52_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_52_55 :
    IntegerResidualGenerated.K0.EntryIdentity 52 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 55
    126720950987036340 (-34151616316719) 17551934823803
    (full_gram_row52_query 55) (full_residual_row52_query 55)
    complete_dot_52_55 (by decide +kernel)

theorem complete_dot_52_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551928741654 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 56
    fullFactorRow52 fullFactorRow56 full_factor_row52_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_52_56 :
    IntegerResidualGenerated.K0.EntryIdentity 52 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 56
    126720950987036340 9760118815458 17551928741654
    (full_gram_row52_query 56) (full_residual_row52_query 56)
    complete_dot_52_56 (by decide +kernel)

theorem complete_dot_52_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128777581282) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 57
    fullFactorRow52 fullFactorRow57 full_factor_row52_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_52_57 :
    IntegerResidualGenerated.K0.EntryIdentity 52 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 57
    (-470215009082123910) (-19177778821014) (-65128777581282)
    (full_gram_row52_query 57) (full_residual_row52_query 57)
    complete_dot_52_57 (by decide +kernel)

theorem complete_dot_52_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843235035010 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 58
    fullFactorRow52 fullFactorRow58 full_factor_row52_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_52_58 :
    IntegerResidualGenerated.K0.EntryIdentity 52 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 58
    172142765725633560 21187214307270 23843235035010
    (full_gram_row52_query 58) (full_residual_row52_query 58)
    complete_dot_52_58 (by decide +kernel)

theorem complete_dot_52_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843239203888 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 59
    fullFactorRow52 fullFactorRow59 full_factor_row52_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_52_59 :
    IntegerResidualGenerated.K0.EntryIdentity 52 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 59
    172142765725633560 (-8911138517424) 23843239203888
    (full_gram_row52_query 59) (full_residual_row52_query 59)
    complete_dot_52_59 (by decide +kernel)

theorem complete_dot_52_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843239140329 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 60
    fullFactorRow52 fullFactorRow60 full_factor_row52_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_52_60 :
    IntegerResidualGenerated.K0.EntryIdentity 52 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 60
    172142765725633560 (-8452256965317) 23843239140329
    (full_gram_row52_query 60) (full_residual_row52_query 60)
    complete_dot_52_60 (by decide +kernel)

theorem complete_dot_52_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 61 k) = 30028044768166 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 61
    fullFactorRow52 fullFactorRow61 full_factor_row52_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_52_61 :
    IntegerResidualGenerated.K0.EntryIdentity 52 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 61
    216795638824744320 (-28035251826318) 30028044768166
    (full_gram_row52_query 61) (full_residual_row52_query 61)
    complete_dot_52_61 (by decide +kernel)

theorem complete_dot_52_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 62 k) = 90385132846819 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 62
    fullFactorRow52 fullFactorRow62 full_factor_row52_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_52_62 :
    IntegerResidualGenerated.K0.EntryIdentity 52 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 62
    652560175251144105 33522267152913 90385132846819
    (full_gram_row52_query 62) (full_residual_row52_query 62)
    complete_dot_52_62 (by decide +kernel)

theorem complete_dot_52_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 63 k) = 30028041949232 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 63
    fullFactorRow52 fullFactorRow63 full_factor_row52_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_52_63 :
    IntegerResidualGenerated.K0.EntryIdentity 52 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 63
    216795638824744320 (-7683188244336) 30028041949232
    (full_gram_row52_query 63) (full_residual_row52_query 63)
    complete_dot_52_63 (by decide +kernel)

theorem complete_dot_52_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843234538542 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 64
    fullFactorRow52 fullFactorRow64 full_factor_row52_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_52_64 :
    IntegerResidualGenerated.K0.EntryIdentity 52 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 64
    172142765725633560 24771600569034 23843234538542
    (full_gram_row52_query 64) (full_residual_row52_query 64)
    complete_dot_52_64 (by decide +kernel)

theorem complete_dot_52_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843236723203 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 65
    fullFactorRow52 fullFactorRow65 full_factor_row52_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_52_65 :
    IntegerResidualGenerated.K0.EntryIdentity 52 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 65
    172142765725633560 8998844067081 23843236723203
    (full_gram_row52_query 65) (full_residual_row52_query 65)
    complete_dot_52_65 (by decide +kernel)

theorem complete_dot_52_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 52 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843230641054 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 52 66
    fullFactorRow52 fullFactorRow66 full_factor_row52_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_52_66 :
    IntegerResidualGenerated.K0.EntryIdentity 52 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 52 66
    172142765725633560 52910579199258 23843230641054
    (full_gram_row52_query 66) (full_residual_row52_query 66)
    complete_dot_52_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
