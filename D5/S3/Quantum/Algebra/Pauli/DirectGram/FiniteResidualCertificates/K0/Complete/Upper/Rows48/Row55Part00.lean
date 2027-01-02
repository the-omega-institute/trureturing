/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row55Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_55_55 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows48/Row55Part00.full_entry_55_55
   digest: Exact full_entry_55_55 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row55

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_55_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 55 k) = 159745041165345 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 55
    fullFactorRow55 fullFactorRow55 full_factor_row55_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_55_55 :
    IntegerResidualGenerated.K0.EntryIdentity 55 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 55
    1160542665345899385 7219730256453018315 159745041165345
    (full_gram_row55_query 55) (full_residual_row55_query 55)
    complete_dot_55_55 (by decide +kernel)

theorem complete_dot_55_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 56 k) = 90385142777465 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 56
    fullFactorRow55 fullFactorRow56 full_factor_row55_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_55_56 :
    IntegerResidualGenerated.K0.EntryIdentity 55 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 56
    652560175251144105 (-38174742710445) 90385142777465
    (full_gram_row55_query 56) (full_residual_row55_query 56)
    complete_dot_55_56 (by decide +kernel)

theorem complete_dot_55_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128778623791) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 57
    fullFactorRow55 fullFactorRow57 full_factor_row55_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_55_57 :
    IntegerResidualGenerated.K0.EntryIdentity 55 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 57
    (-470215009082123910) (-11651100490557) (-65128778623791)
    (full_gram_row55_query 57) (full_residual_row55_query 57)
    complete_dot_55_57 (by decide +kernel)

theorem complete_dot_55_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843243327079 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 58
    fullFactorRow55 fullFactorRow58 full_factor_row55_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_55_58 :
    IntegerResidualGenerated.K0.EntryIdentity 55 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 58
    172142765725633560 (-38679641573067) 23843243327079
    (full_gram_row55_query 58) (full_residual_row55_query 58)
    complete_dot_55_58 (by decide +kernel)

theorem complete_dot_55_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843235026461 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 59
    fullFactorRow55 fullFactorRow59 full_factor_row55_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_55_59 :
    IntegerResidualGenerated.K0.EntryIdentity 55 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 59
    172142765725633560 21248936146647 23843235026461
    (full_gram_row55_query 59) (full_residual_row55_query 59)
    complete_dot_55_59 (by decide +kernel)

theorem complete_dot_55_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843239300101 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 60
    fullFactorRow55 fullFactorRow60 full_factor_row55_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_55_60 :
    IntegerResidualGenerated.K0.EntryIdentity 55 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 60
    172142765725633560 (-9605774537073) 23843239300101
    (full_gram_row55_query 60) (full_residual_row55_query 60)
    complete_dot_55_60 (by decide +kernel)

theorem complete_dot_55_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843237108551 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 61
    fullFactorRow55 fullFactorRow61 full_factor_row55_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_55_61 :
    IntegerResidualGenerated.K0.EntryIdentity 55 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 61
    172142765725633560 6216718981077 23843237108551
    (full_gram_row55_query 61) (full_residual_row55_query 61)
    complete_dot_55_61 (by decide +kernel)

theorem complete_dot_55_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843242053454 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 62
    fullFactorRow55 fullFactorRow62 full_factor_row55_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_55_62 :
    IntegerResidualGenerated.K0.EntryIdentity 55 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 62
    172142765725633560 (-29484358185942) 23843242053454
    (full_gram_row55_query 62) (full_residual_row55_query 62)
    complete_dot_55_62 (by decide +kernel)

theorem complete_dot_55_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843242835865 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 63
    fullFactorRow55 fullFactorRow63 full_factor_row55_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_55_63 :
    IntegerResidualGenerated.K0.EntryIdentity 55 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 63
    172142765725633560 (-35133187998645) 23843242835865
    (full_gram_row55_query 63) (full_residual_row55_query 63)
    complete_dot_55_63 (by decide +kernel)

theorem complete_dot_55_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 64 k) = 30028043698016 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 64
    fullFactorRow55 fullFactorRow64 full_factor_row55_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_55_64 :
    IntegerResidualGenerated.K0.EntryIdentity 55 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 64
    216795638824744320 (-20309011750368) 30028043698016
    (full_gram_row55_query 64) (full_residual_row55_query 64)
    complete_dot_55_64 (by decide +kernel)

theorem complete_dot_55_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 65 k) = 90385139177642 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 65
    fullFactorRow55 fullFactorRow65 full_factor_row55_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_55_65 :
    IntegerResidualGenerated.K0.EntryIdentity 55 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 65
    652560175251144105 (-12184837810266) 90385139177642
    (full_gram_row55_query 65) (full_residual_row55_query 65)
    complete_dot_55_65 (by decide +kernel)

theorem complete_dot_55_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 55 k * IntegerResidualGenerated.K0.cnum 66 k) = 30028041938488 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 55 66
    fullFactorRow55 fullFactorRow66 full_factor_row55_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_55_66 :
    IntegerResidualGenerated.K0.EntryIdentity 55 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 55 66
    216795638824744320 (-7605619003224) 30028041938488
    (full_gram_row55_query 66) (full_residual_row55_query 66)
    complete_dot_55_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
