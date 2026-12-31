/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row45Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_45_45 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row45Part00.full_entry_45_45
   digest: Exact full_entry_45_45 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row45

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_45_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 45 k) = 159745033533597 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 45
    fullFactorRow45 fullFactorRow45 full_factor_row45_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_45_45 :
    IntegerResidualGenerated.K0.EntryIdentity 45 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 45
    1160542665345899385 7219785355941171519 159745033533597
    (full_gram_row45_query 45) (full_residual_row45_query 45)
    complete_dot_45_45 (by decide +kernel)

theorem complete_dot_45_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 46 k) = 90385138658007 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 46
    fullFactorRow45 fullFactorRow46 full_factor_row45_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_45_46 :
    IntegerResidualGenerated.K0.EntryIdentity 45 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 46
    652560175251144105 (-8433191067411) 90385138658007
    (full_gram_row45_query 46) (full_residual_row45_query 46)
    complete_dot_45_46 (by decide +kernel)

theorem complete_dot_45_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128775118392) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 47
    fullFactorRow45 fullFactorRow47 full_factor_row45_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_45_47 :
    IntegerResidualGenerated.K0.EntryIdentity 45 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 47
    (-470215009082123910) (-36959285544984) (-65128775118392)
    (full_gram_row45_query 47) (full_residual_row45_query 47)
    complete_dot_45_47 (by decide +kernel)

theorem complete_dot_45_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843236127081 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 48
    fullFactorRow45 fullFactorRow48 full_factor_row45_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_45_48 :
    IntegerResidualGenerated.K0.EntryIdentity 45 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 48
    172142765725633560 13302709587387 23843236127081
    (full_gram_row45_query 48) (full_residual_row45_query 48)
    complete_dot_45_48 (by decide +kernel)

theorem complete_dot_45_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843225967042 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 49
    fullFactorRow45 fullFactorRow49 full_factor_row45_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_45_49 :
    IntegerResidualGenerated.K0.EntryIdentity 45 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 49
    172142765725633560 86655884838534 23843225967042
    (full_gram_row45_query 49) (full_residual_row45_query 49)
    complete_dot_45_49 (by decide +kernel)

theorem complete_dot_45_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843231882789 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 50
    fullFactorRow45 fullFactorRow50 full_factor_row45_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_45_50 :
    IntegerResidualGenerated.K0.EntryIdentity 45 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 50
    172142765725633560 43945534373103 23843231882789
    (full_gram_row45_query 50) (full_residual_row45_query 50)
    complete_dot_45_50 (by decide +kernel)

theorem complete_dot_45_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843232047713 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 51
    fullFactorRow45 fullFactorRow51 full_factor_row45_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_45_51 :
    IntegerResidualGenerated.K0.EntryIdentity 45 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 51
    172142765725633560 42754820530851 23843232047713
    (full_gram_row45_query 51) (full_residual_row45_query 51)
    complete_dot_45_51 (by decide +kernel)

theorem complete_dot_45_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843241401957 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 52
    fullFactorRow45 fullFactorRow52 full_factor_row45_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_45_52 :
    IntegerResidualGenerated.K0.EntryIdentity 45 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 52
    172142765725633560 (-24780697735761) 23843241401957
    (full_gram_row45_query 52) (full_residual_row45_query 52)
    complete_dot_45_52 (by decide +kernel)

theorem complete_dot_45_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843238865127 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 53
    fullFactorRow45 fullFactorRow53 full_factor_row45_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_45_53 :
    IntegerResidualGenerated.K0.EntryIdentity 45 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 53
    172142765725633560 (-6465360996171) 23843238865127
    (full_gram_row45_query 53) (full_residual_row45_query 53)
    complete_dot_45_53 (by decide +kernel)

theorem complete_dot_45_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 54 k) = 30028043569373 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 54
    fullFactorRow45 fullFactorRow54 full_factor_row45_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_45_54 :
    IntegerResidualGenerated.K0.EntryIdentity 45 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 54
    216795638824744320 (-19380238492329) 30028043569373
    (full_gram_row45_query 54) (full_residual_row45_query 54)
    complete_dot_45_54 (by decide +kernel)

theorem complete_dot_45_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 55 k) = 90385138918758 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 55
    fullFactorRow45 fullFactorRow55 full_factor_row45_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_45_55 :
    IntegerResidualGenerated.K0.EntryIdentity 45 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 55
    652560175251144105 (-10315754096934) 90385138918758
    (full_gram_row45_query 55) (full_residual_row45_query 55)
    complete_dot_45_55 (by decide +kernel)

theorem complete_dot_45_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 56 k) = 30028041988694 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 56
    fullFactorRow45 fullFactorRow56 full_factor_row45_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_45_56 :
    IntegerResidualGenerated.K0.EntryIdentity 45 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 56
    216795638824744320 (-7968094926462) 30028041988694
    (full_gram_row45_query 56) (full_residual_row45_query 56)
    complete_dot_45_56 (by decide +kernel)

theorem complete_dot_45_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128775118392) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 57
    fullFactorRow45 fullFactorRow57 full_factor_row45_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_45_57 :
    IntegerResidualGenerated.K0.EntryIdentity 45 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 57
    (-470215009082123910) (-36959285544984) (-65128775118392)
    (full_gram_row45_query 57) (full_residual_row45_query 57)
    complete_dot_45_57 (by decide +kernel)

theorem complete_dot_45_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843236127081 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 58
    fullFactorRow45 fullFactorRow58 full_factor_row45_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_45_58 :
    IntegerResidualGenerated.K0.EntryIdentity 45 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 58
    172142765725633560 13302709587387 23843236127081
    (full_gram_row45_query 58) (full_residual_row45_query 58)
    complete_dot_45_58 (by decide +kernel)

theorem complete_dot_45_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843225967042 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 59
    fullFactorRow45 fullFactorRow59 full_factor_row45_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_45_59 :
    IntegerResidualGenerated.K0.EntryIdentity 45 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 59
    172142765725633560 86655884838534 23843225967042
    (full_gram_row45_query 59) (full_residual_row45_query 59)
    complete_dot_45_59 (by decide +kernel)

theorem complete_dot_45_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843231882789 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 60
    fullFactorRow45 fullFactorRow60 full_factor_row45_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_45_60 :
    IntegerResidualGenerated.K0.EntryIdentity 45 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 60
    172142765725633560 43945534373103 23843231882789
    (full_gram_row45_query 60) (full_residual_row45_query 60)
    complete_dot_45_60 (by decide +kernel)

theorem complete_dot_45_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843232047713 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 61
    fullFactorRow45 fullFactorRow61 full_factor_row45_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_45_61 :
    IntegerResidualGenerated.K0.EntryIdentity 45 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 61
    172142765725633560 42754820530851 23843232047713
    (full_gram_row45_query 61) (full_residual_row45_query 61)
    complete_dot_45_61 (by decide +kernel)

theorem complete_dot_45_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843241401957 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 62
    fullFactorRow45 fullFactorRow62 full_factor_row45_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_45_62 :
    IntegerResidualGenerated.K0.EntryIdentity 45 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 62
    172142765725633560 (-24780697735761) 23843241401957
    (full_gram_row45_query 62) (full_residual_row45_query 62)
    complete_dot_45_62 (by decide +kernel)

theorem complete_dot_45_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843238865127 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 63
    fullFactorRow45 fullFactorRow63 full_factor_row45_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_45_63 :
    IntegerResidualGenerated.K0.EntryIdentity 45 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 63
    172142765725633560 (-6465360996171) 23843238865127
    (full_gram_row45_query 63) (full_residual_row45_query 63)
    complete_dot_45_63 (by decide +kernel)

theorem complete_dot_45_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 64 k) = 30028043569373 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 64
    fullFactorRow45 fullFactorRow64 full_factor_row45_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_45_64 :
    IntegerResidualGenerated.K0.EntryIdentity 45 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 64
    216795638824744320 (-19380238492329) 30028043569373
    (full_gram_row45_query 64) (full_residual_row45_query 64)
    complete_dot_45_64 (by decide +kernel)

theorem complete_dot_45_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 65 k) = 90385138918758 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 65
    fullFactorRow45 fullFactorRow65 full_factor_row45_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_45_65 :
    IntegerResidualGenerated.K0.EntryIdentity 45 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 65
    652560175251144105 (-10315754096934) 90385138918758
    (full_gram_row45_query 65) (full_residual_row45_query 65)
    complete_dot_45_65 (by decide +kernel)

theorem complete_dot_45_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 45 k * IntegerResidualGenerated.K0.cnum 66 k) = 30028041988694 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 45 66
    fullFactorRow45 fullFactorRow66 full_factor_row45_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_45_66 :
    IntegerResidualGenerated.K0.EntryIdentity 45 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 45 66
    216795638824744320 (-7968094926462) 30028041988694
    (full_gram_row45_query 66) (full_residual_row45_query 66)
    complete_dot_45_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
