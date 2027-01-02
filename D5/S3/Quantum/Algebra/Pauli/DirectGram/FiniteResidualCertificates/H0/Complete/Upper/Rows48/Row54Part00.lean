/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row54Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_54_54 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row54Part00.full_entry_54_54
   digest: Exact full_entry_54_54 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_54_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 54 k) = 538254975860855 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 54
    fullFactorRow54 fullFactorRow54 full_factor_row54_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_54_54 :
    IntegerResidualGenerated.H0.EntryIdentity 54 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 54
    1033860157683250755 1917179707843688145 538254975860855
    (full_gram_row54_query 54) (full_residual_row54_query 54)
    complete_dot_54_54 (by decide +kernel)

theorem complete_dot_54_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 55 k) = 345935834314558 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 55
    fullFactorRow54 fullFactorRow55 full_factor_row54_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_54_55 :
    IntegerResidualGenerated.H0.EntryIdentity 54 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 55
    663228514322475860 (-13161229052158) 345935834314558
    (full_gram_row54_query 55) (full_residual_row54_query 55)
    complete_dot_54_55 (by decide +kernel)

theorem complete_dot_54_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 56 k) = 345935822611992 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 56
    fullFactorRow54 fullFactorRow56 full_factor_row54_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_54_56 :
    IntegerResidualGenerated.H0.EntryIdentity 54 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 56
    663228514322475860 9274942185608 345935822611992
    (full_gram_row54_query 56) (full_residual_row54_query 56)
    complete_dot_54_56 (by decide +kernel)

theorem complete_dot_54_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031323778528 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 57
    fullFactorRow54 fullFactorRow57 full_factor_row54_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_54_57 :
    IntegerResidualGenerated.H0.EntryIdentity 54 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 57
    34569671460686817 (-518830843128) 18031323778528
    (full_gram_row54_query 57) (full_residual_row54_query 57)
    complete_dot_54_57 (by decide +kernel)

theorem complete_dot_54_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 58 k) = 984657937517 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 58
    fullFactorRow54 fullFactorRow58 full_factor_row54_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_54_58 :
    IntegerResidualGenerated.H0.EntryIdentity 54 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 58
    1887770547152490 (-16635313039917) 984657937517
    (full_gram_row54_query 58) (full_residual_row54_query 58)
    complete_dot_54_58 (by decide +kernel)

theorem complete_dot_54_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 59 k) = 984651294439 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 59
    fullFactorRow54 fullFactorRow59 full_factor_row54_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_54_59 :
    IntegerResidualGenerated.H0.EntryIdentity 54 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 59
    1887770547152490 (-3899197255239) 984651294439
    (full_gram_row54_query 59) (full_residual_row54_query 59)
    complete_dot_54_59 (by decide +kernel)

theorem complete_dot_54_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 60 k) = 984649009885 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 60
    fullFactorRow54 fullFactorRow60 full_factor_row54_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_54_60 :
    IntegerResidualGenerated.H0.EntryIdentity 54 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 60
    1887770547152490 480751958115 984649009885
    (full_gram_row54_query 60) (full_residual_row54_query 60)
    complete_dot_54_60 (by decide +kernel)

theorem complete_dot_54_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 61 k) = 984653631175 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 61
    fullFactorRow54 fullFactorRow61 full_factor_row54_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_54_61 :
    IntegerResidualGenerated.H0.EntryIdentity 54 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 61
    1887770547152490 (-8379189851175) 984653631175
    (full_gram_row54_query 61) (full_residual_row54_query 61)
    complete_dot_54_61 (by decide +kernel)

theorem complete_dot_54_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 62 k) = 984646853735 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 62
    fullFactorRow54 fullFactorRow62 full_factor_row54_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_54_62 :
    IntegerResidualGenerated.H0.EntryIdentity 54 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 62
    1887770547152490 4614524894265 984646853735
    (full_gram_row54_query 62) (full_residual_row54_query 62)
    complete_dot_54_62 (by decide +kernel)

theorem complete_dot_54_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 63 k) = 984657312825 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 63
    fullFactorRow54 fullFactorRow63 full_factor_row54_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_54_63 :
    IntegerResidualGenerated.H0.EntryIdentity 54 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 63
    1887770547152490 (-15437652912825) 984657312825
    (full_gram_row54_query 63) (full_residual_row54_query 63)
    complete_dot_54_63 (by decide +kernel)

theorem complete_dot_54_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 64 k) = 345935849076699 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 64
    fullFactorRow54 fullFactorRow64 full_factor_row54_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_54_64 :
    IntegerResidualGenerated.H0.EntryIdentity 54 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 64
    663228514322475860 (-41463220539499) 345935849076699
    (full_gram_row54_query 64) (full_residual_row54_query 64)
    complete_dot_54_64 (by decide +kernel)

theorem complete_dot_54_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 65 k) = 164242060724786 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 65
    fullFactorRow54 factorRow65 full_factor_row54_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_54_65 :
    IntegerResidualGenerated.H0.EntryIdentity 54 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 65
    314885014005015168 (-29058605275986) 164242060724786
    (full_gram_row54_query 65) (full_residual_row54_query 65)
    complete_dot_54_65 (by decide +kernel)

theorem complete_dot_54_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 54 k * IntegerResidualGenerated.H0.cnum 66 k) = 164242049022220 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 54 66
    fullFactorRow54 factorRow66 full_factor_row54_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_54_66 :
    IntegerResidualGenerated.H0.EntryIdentity 54 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 54 66
    314885014005015168 (-6622434038220) 164242049022220
    (full_gram_row54_query 66) (full_residual_row54_query 66)
    complete_dot_54_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
