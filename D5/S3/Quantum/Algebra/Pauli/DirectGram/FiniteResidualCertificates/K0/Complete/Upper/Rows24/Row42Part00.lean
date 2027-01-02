/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row42Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_42_42 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row42Part00.full_entry_42_42
   digest: Exact full_entry_42_42 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row42

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_42_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 42 k) = 159745037216694 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 42
    fullFactorRow42 fullFactorRow42 full_factor_row42_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_42_42 :
    IntegerResidualGenerated.K0.EntryIdentity 42 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 42
    1160542665345899385 7219758764816894538 159745037216694
    (full_gram_row42_query 42) (full_residual_row42_query 42)
    complete_dot_42_42 (by decide +kernel)

theorem complete_dot_42_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 43 k) = 90385144142386 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 43
    fullFactorRow42 fullFactorRow43 full_factor_row42_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_42_43 :
    IntegerResidualGenerated.K0.EntryIdentity 42 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 43
    652560175251144105 (-48029162493378) 90385144142386
    (full_gram_row42_query 43) (full_residual_row42_query 43)
    complete_dot_42_43 (by decide +kernel)

theorem complete_dot_42_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551931222407 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 44
    fullFactorRow42 fullFactorRow44 full_factor_row42_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_42_44 :
    IntegerResidualGenerated.K0.EntryIdentity 42 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 44
    126720950987036340 (-8150354713611) 17551931222407
    (full_gram_row42_query 44) (full_residual_row42_query 44)
    complete_dot_42_44 (by decide +kernel)

theorem complete_dot_42_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551931862799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 45
    fullFactorRow42 fullFactorRow45 full_factor_row42_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_42_45 :
    IntegerResidualGenerated.K0.EntryIdentity 42 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 45
    126720950987036340 (-12773839584627) 17551931862799
    (full_gram_row42_query 45) (full_residual_row42_query 45)
    complete_dot_42_45 (by decide +kernel)

theorem complete_dot_42_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551926803658 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 46
    fullFactorRow42 fullFactorRow46 full_factor_row42_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_42_46 :
    IntegerResidualGenerated.K0.EntryIdentity 42 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 46
    126720950987036340 23752010010366 17551926803658
    (full_gram_row42_query 46) (full_residual_row42_query 46)
    complete_dot_42_46 (by decide +kernel)

theorem complete_dot_42_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128779224886) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 47
    fullFactorRow42 fullFactorRow47 full_factor_row42_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_42_47 :
    IntegerResidualGenerated.K0.EntryIdentity 42 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 47
    (-470215009082123910) (-7311331039122) (-65128779224886)
    (full_gram_row42_query 47) (full_residual_row42_query 47)
    complete_dot_42_47 (by decide +kernel)

theorem complete_dot_42_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843238534696 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 48
    fullFactorRow42 fullFactorRow48 full_factor_row42_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_42_48 :
    IntegerResidualGenerated.K0.EntryIdentity 42 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 48
    172142765725633560 (-4079724184008) 23843238534696
    (full_gram_row42_query 48) (full_residual_row42_query 48)
    complete_dot_42_48 (by decide +kernel)

theorem complete_dot_42_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843240844153 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 49
    fullFactorRow42 fullFactorRow49 full_factor_row42_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_42_49 :
    IntegerResidualGenerated.K0.EntryIdentity 42 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 49
    172142765725633560 (-20753479477269) 23843240844153
    (full_gram_row42_query 49) (full_residual_row42_query 49)
    complete_dot_42_49 (by decide +kernel)

theorem complete_dot_42_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843242422701 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 50
    fullFactorRow42 fullFactorRow50 full_factor_row42_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_42_50 :
    IntegerResidualGenerated.K0.EntryIdentity 42 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 50
    172142765725633560 (-32150237706873) 23843242422701
    (full_gram_row42_query 50) (full_residual_row42_query 50)
    complete_dot_42_50 (by decide +kernel)

theorem complete_dot_42_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 51 k) = 30028043716478 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 51
    fullFactorRow42 fullFactorRow51 full_factor_row42_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_42_51 :
    IntegerResidualGenerated.K0.EntryIdentity 42 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 51
    216795638824744320 (-20442303199494) 30028043716478
    (full_gram_row42_query 51) (full_residual_row42_query 51)
    complete_dot_42_51 (by decide +kernel)

theorem complete_dot_42_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 52 k) = 90385130493446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 52
    fullFactorRow42 fullFactorRow52 full_factor_row42_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_42_52 :
    IntegerResidualGenerated.K0.EntryIdentity 42 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 52
    652560175251144105 50513085997242 90385130493446
    (full_gram_row42_query 52) (full_residual_row42_query 52)
    complete_dot_42_52 (by decide +kernel)

theorem complete_dot_42_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 53 k) = 30028044184233 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 53
    fullFactorRow42 fullFactorRow53 full_factor_row42_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_42_53 :
    IntegerResidualGenerated.K0.EntryIdentity 42 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 53
    216795638824744320 (-23819388119109) 30028044184233
    (full_gram_row42_query 53) (full_residual_row42_query 53)
    complete_dot_42_53 (by decide +kernel)

theorem complete_dot_42_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843238816786 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 54
    fullFactorRow42 fullFactorRow54 full_factor_row42_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_42_54 :
    IntegerResidualGenerated.K0.EntryIdentity 42 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 54
    172142765725633560 (-6116349949578) 23843238816786
    (full_gram_row42_query 54) (full_residual_row42_query 54)
    complete_dot_42_54 (by decide +kernel)

theorem complete_dot_42_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843239457178 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 55
    fullFactorRow42 fullFactorRow55 full_factor_row42_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_42_55 :
    IntegerResidualGenerated.K0.EntryIdentity 42 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 55
    172142765725633560 (-10739834820594) 23843239457178
    (full_gram_row42_query 55) (full_residual_row42_query 55)
    complete_dot_42_55 (by decide +kernel)

theorem complete_dot_42_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843234398037 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 56
    fullFactorRow42 fullFactorRow56 full_factor_row42_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_42_56 :
    IntegerResidualGenerated.K0.EntryIdentity 42 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 56
    172142765725633560 25786014774399 23843234398037
    (full_gram_row42_query 56) (full_residual_row42_query 56)
    complete_dot_42_56 (by decide +kernel)

theorem complete_dot_42_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128779224886) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 57
    fullFactorRow42 fullFactorRow57 full_factor_row42_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_42_57 :
    IntegerResidualGenerated.K0.EntryIdentity 42 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 57
    (-470215009082123910) (-7311331039122) (-65128779224886)
    (full_gram_row42_query 57) (full_residual_row42_query 57)
    complete_dot_42_57 (by decide +kernel)

theorem complete_dot_42_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843238534696 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 58
    fullFactorRow42 fullFactorRow58 full_factor_row42_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_42_58 :
    IntegerResidualGenerated.K0.EntryIdentity 42 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 58
    172142765725633560 (-4079724184008) 23843238534696
    (full_gram_row42_query 58) (full_residual_row42_query 58)
    complete_dot_42_58 (by decide +kernel)

theorem complete_dot_42_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843240844153 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 59
    fullFactorRow42 fullFactorRow59 full_factor_row42_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_42_59 :
    IntegerResidualGenerated.K0.EntryIdentity 42 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 59
    172142765725633560 (-20753479477269) 23843240844153
    (full_gram_row42_query 59) (full_residual_row42_query 59)
    complete_dot_42_59 (by decide +kernel)

theorem complete_dot_42_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843242422701 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 60
    fullFactorRow42 fullFactorRow60 full_factor_row42_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_42_60 :
    IntegerResidualGenerated.K0.EntryIdentity 42 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 60
    172142765725633560 (-32150237706873) 23843242422701
    (full_gram_row42_query 60) (full_residual_row42_query 60)
    complete_dot_42_60 (by decide +kernel)

theorem complete_dot_42_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 61 k) = 30028043716478 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 61
    fullFactorRow42 fullFactorRow61 full_factor_row42_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_42_61 :
    IntegerResidualGenerated.K0.EntryIdentity 42 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 61
    216795638824744320 (-20442303199494) 30028043716478
    (full_gram_row42_query 61) (full_residual_row42_query 61)
    complete_dot_42_61 (by decide +kernel)

theorem complete_dot_42_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 62 k) = 90385130493446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 62
    fullFactorRow42 fullFactorRow62 full_factor_row42_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_42_62 :
    IntegerResidualGenerated.K0.EntryIdentity 42 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 62
    652560175251144105 50513085997242 90385130493446
    (full_gram_row42_query 62) (full_residual_row42_query 62)
    complete_dot_42_62 (by decide +kernel)

theorem complete_dot_42_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 63 k) = 30028044184233 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 63
    fullFactorRow42 fullFactorRow63 full_factor_row42_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_42_63 :
    IntegerResidualGenerated.K0.EntryIdentity 42 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 63
    216795638824744320 (-23819388119109) 30028044184233
    (full_gram_row42_query 63) (full_residual_row42_query 63)
    complete_dot_42_63 (by decide +kernel)

theorem complete_dot_42_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843238816786 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 64
    fullFactorRow42 fullFactorRow64 full_factor_row42_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_42_64 :
    IntegerResidualGenerated.K0.EntryIdentity 42 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 64
    172142765725633560 (-6116349949578) 23843238816786
    (full_gram_row42_query 64) (full_residual_row42_query 64)
    complete_dot_42_64 (by decide +kernel)

theorem complete_dot_42_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843239457178 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 65
    fullFactorRow42 fullFactorRow65 full_factor_row42_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_42_65 :
    IntegerResidualGenerated.K0.EntryIdentity 42 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 65
    172142765725633560 (-10739834820594) 23843239457178
    (full_gram_row42_query 65) (full_residual_row42_query 65)
    complete_dot_42_65 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
