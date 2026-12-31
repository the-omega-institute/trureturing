/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row46Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_46_46 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row46Part00.full_entry_46_46
   digest: Exact full_entry_46_46 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row46

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_46_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 46 k) = 159745037886987 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 46
    fullFactorRow46 fullFactorRow46 full_factor_row46_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_46_46 :
    IntegerResidualGenerated.K0.EntryIdentity 46 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 46
    1160542665345899385 7219753925453591049 159745037886987
    (full_gram_row46_query 46) (full_residual_row46_query 46)
    complete_dot_46_46 (by decide +kernel)

theorem complete_dot_46_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128779557937) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 47
    fullFactorRow46 fullFactorRow47 full_factor_row46_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_46_47 :
    IntegerResidualGenerated.K0.EntryIdentity 46 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 47
    (-470215009082123910) (-4906778421699) (-65128779557937)
    (full_gram_row46_query 47) (full_residual_row46_query 47)
    complete_dot_46_47 (by decide +kernel)

theorem complete_dot_46_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843235587461 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 48
    fullFactorRow46 fullFactorRow48 full_factor_row46_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_46_48 :
    IntegerResidualGenerated.K0.EntryIdentity 46 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 48
    172142765725633560 17198643493647 23843235587461
    (full_gram_row46_query 48) (full_residual_row46_query 48)
    complete_dot_46_48 (by decide +kernel)

theorem complete_dot_46_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843226613640 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 49
    fullFactorRow46 fullFactorRow49 full_factor_row46_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_46_49 :
    IntegerResidualGenerated.K0.EntryIdentity 46 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 49
    172142765725633560 81987594056280 23843226613640
    (full_gram_row46_query 49) (full_residual_row46_query 49)
    complete_dot_46_49 (by decide +kernel)

theorem complete_dot_46_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843229970339 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 50
    fullFactorRow46 fullFactorRow50 full_factor_row46_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_46_50 :
    IntegerResidualGenerated.K0.EntryIdentity 46 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 50
    172142765725633560 57752989246953 23843229970339
    (full_gram_row46_query 50) (full_residual_row46_query 50)
    complete_dot_46_50 (by decide +kernel)

theorem complete_dot_46_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843227641463 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 51
    fullFactorRow46 fullFactorRow51 full_factor_row46_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_46_51 :
    IntegerResidualGenerated.K0.EntryIdentity 46 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 51
    172142765725633560 74566945312101 23843227641463
    (full_gram_row46_query 51) (full_residual_row46_query 51)
    complete_dot_46_51 (by decide +kernel)

theorem complete_dot_46_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843234710968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 52
    fullFactorRow46 fullFactorRow52 full_factor_row46_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_46_52 :
    IntegerResidualGenerated.K0.EntryIdentity 46 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 52
    172142765725633560 23526723989736 23843234710968
    (full_gram_row46_query 52) (full_residual_row46_query 52)
    complete_dot_46_52 (by decide +kernel)

theorem complete_dot_46_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843232646723 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 53
    fullFactorRow46 fullFactorRow53 full_factor_row46_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_46_53 :
    IntegerResidualGenerated.K0.EntryIdentity 46 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 53
    172142765725633560 38430104306121 23843232646723
    (full_gram_row46_query 53) (full_residual_row46_query 53)
    complete_dot_46_53 (by decide +kernel)

theorem complete_dot_46_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 54 k) = 30028042896229 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 54
    fullFactorRow46 fullFactorRow54 full_factor_row46_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_46_54 :
    IntegerResidualGenerated.K0.EntryIdentity 46 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 54
    216795638824744320 (-14520291616017) 30028042896229
    (full_gram_row46_query 54) (full_residual_row46_query 54)
    complete_dot_46_54 (by decide +kernel)

theorem complete_dot_46_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 55 k) = 30028042611375 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 55
    fullFactorRow46 fullFactorRow55 full_factor_row46_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_46_55 :
    IntegerResidualGenerated.K0.EntryIdentity 46 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 55
    216795638824744320 (-12463710397875) 30028042611375
    (full_gram_row46_query 55) (full_residual_row46_query 55)
    complete_dot_46_55 (by decide +kernel)

theorem complete_dot_46_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 56 k) = 90385140718776 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 56
    fullFactorRow46 fullFactorRow56 full_factor_row46_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_46_56 :
    IntegerResidualGenerated.K0.EntryIdentity 46 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 56
    652560175251144105 (-23311475452848) 90385140718776
    (full_gram_row46_query 56) (full_residual_row46_query 56)
    complete_dot_46_56 (by decide +kernel)

theorem complete_dot_46_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128779557937) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 57
    fullFactorRow46 fullFactorRow57 full_factor_row46_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_46_57 :
    IntegerResidualGenerated.K0.EntryIdentity 46 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 57
    (-470215009082123910) (-4906778421699) (-65128779557937)
    (full_gram_row46_query 57) (full_residual_row46_query 57)
    complete_dot_46_57 (by decide +kernel)

theorem complete_dot_46_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843235587461 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 58
    fullFactorRow46 fullFactorRow58 full_factor_row46_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_46_58 :
    IntegerResidualGenerated.K0.EntryIdentity 46 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 58
    172142765725633560 17198643493647 23843235587461
    (full_gram_row46_query 58) (full_residual_row46_query 58)
    complete_dot_46_58 (by decide +kernel)

theorem complete_dot_46_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843226613640 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 59
    fullFactorRow46 fullFactorRow59 full_factor_row46_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_46_59 :
    IntegerResidualGenerated.K0.EntryIdentity 46 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 59
    172142765725633560 81987594056280 23843226613640
    (full_gram_row46_query 59) (full_residual_row46_query 59)
    complete_dot_46_59 (by decide +kernel)

theorem complete_dot_46_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843229970339 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 60
    fullFactorRow46 fullFactorRow60 full_factor_row46_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_46_60 :
    IntegerResidualGenerated.K0.EntryIdentity 46 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 60
    172142765725633560 57752989246953 23843229970339
    (full_gram_row46_query 60) (full_residual_row46_query 60)
    complete_dot_46_60 (by decide +kernel)

theorem complete_dot_46_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843227641463 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 61
    fullFactorRow46 fullFactorRow61 full_factor_row46_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_46_61 :
    IntegerResidualGenerated.K0.EntryIdentity 46 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 61
    172142765725633560 74566945312101 23843227641463
    (full_gram_row46_query 61) (full_residual_row46_query 61)
    complete_dot_46_61 (by decide +kernel)

theorem complete_dot_46_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843234710968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 62
    fullFactorRow46 fullFactorRow62 full_factor_row46_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_46_62 :
    IntegerResidualGenerated.K0.EntryIdentity 46 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 62
    172142765725633560 23526723989736 23843234710968
    (full_gram_row46_query 62) (full_residual_row46_query 62)
    complete_dot_46_62 (by decide +kernel)

theorem complete_dot_46_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843232646723 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 63
    fullFactorRow46 fullFactorRow63 full_factor_row46_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_46_63 :
    IntegerResidualGenerated.K0.EntryIdentity 46 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 63
    172142765725633560 38430104306121 23843232646723
    (full_gram_row46_query 63) (full_residual_row46_query 63)
    complete_dot_46_63 (by decide +kernel)

theorem complete_dot_46_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 64 k) = 30028042896229 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 64
    fullFactorRow46 fullFactorRow64 full_factor_row46_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_46_64 :
    IntegerResidualGenerated.K0.EntryIdentity 46 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 64
    216795638824744320 (-14520291616017) 30028042896229
    (full_gram_row46_query 64) (full_residual_row46_query 64)
    complete_dot_46_64 (by decide +kernel)

theorem complete_dot_46_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 65 k) = 30028042611375 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 65
    fullFactorRow46 fullFactorRow65 full_factor_row46_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_46_65 :
    IntegerResidualGenerated.K0.EntryIdentity 46 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 65
    216795638824744320 (-12463710397875) 30028042611375
    (full_gram_row46_query 65) (full_residual_row46_query 65)
    complete_dot_46_65 (by decide +kernel)

theorem complete_dot_46_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 46 k * IntegerResidualGenerated.K0.cnum 66 k) = 90385140718776 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 46 66
    fullFactorRow46 fullFactorRow66 full_factor_row46_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_46_66 :
    IntegerResidualGenerated.K0.EntryIdentity 46 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 46 66
    652560175251144105 (-23311475452848) 90385140718776
    (full_gram_row46_query 66) (full_residual_row46_query 66)
    complete_dot_46_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
