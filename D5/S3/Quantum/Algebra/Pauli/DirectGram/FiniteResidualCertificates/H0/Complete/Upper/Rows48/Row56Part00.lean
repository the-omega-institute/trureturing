/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row56Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_56_56 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row56Part00.full_entry_56_56
   digest: Exact full_entry_56_56 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_56_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 56 k) = 538254960223644 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 56
    fullFactorRow56 fullFactorRow56 full_factor_row56_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_56_56 :
    IntegerResidualGenerated.H0.EntryIdentity 56 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 56
    1033860157683250755 1917209687520254556 538254960223644
    (full_gram_row56_query 56) (full_residual_row56_query 56)
    complete_dot_56_56 (by decide +kernel)

theorem complete_dot_56_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031324348986 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 57
    fullFactorRow56 fullFactorRow57 full_factor_row56_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_56_57 :
    IntegerResidualGenerated.H0.EntryIdentity 56 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 57
    34569671460686817 (-1612513491186) 18031324348986
    (full_gram_row56_query 57) (full_residual_row56_query 57)
    complete_dot_56_57 (by decide +kernel)

theorem complete_dot_56_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 58 k) = 984653735208 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 58
    fullFactorRow56 fullFactorRow58 full_factor_row56_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_56_58 :
    IntegerResidualGenerated.H0.EntryIdentity 56 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 58
    1887770547152490 (-8578642022808) 984653735208
    (full_gram_row56_query 58) (full_residual_row56_query 58)
    complete_dot_56_58 (by decide +kernel)

theorem complete_dot_56_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 59 k) = 984647133050 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 59
    fullFactorRow56 fullFactorRow59 full_factor_row56_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_56_59 :
    IntegerResidualGenerated.H0.EntryIdentity 56 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 59
    1887770547152490 4079021896950 984647133050
    (full_gram_row56_query 59) (full_residual_row56_query 59)
    complete_dot_56_59 (by decide +kernel)

theorem complete_dot_56_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 60 k) = 984652737001 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 60
    fullFactorRow56 fullFactorRow60 full_factor_row56_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_56_60 :
    IntegerResidualGenerated.H0.EntryIdentity 56 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 60
    1887770547152490 (-6664878564201) 984652737001
    (full_gram_row56_query 60) (full_residual_row56_query 60)
    complete_dot_56_60 (by decide +kernel)

theorem complete_dot_56_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 61 k) = 984643075568 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 61
    fullFactorRow56 fullFactorRow61 full_factor_row56_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_56_61 :
    IntegerResidualGenerated.H0.EntryIdentity 56 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 61
    1887770547152490 11858030444832 984643075568
    (full_gram_row56_query 61) (full_residual_row56_query 61)
    complete_dot_56_61 (by decide +kernel)

theorem complete_dot_56_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 62 k) = 984657069217 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 62
    fullFactorRow56 fullFactorRow62 full_factor_row56_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_56_62 :
    IntegerResidualGenerated.H0.EntryIdentity 56 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 62
    1887770547152490 (-14970607411617) 984657069217
    (full_gram_row56_query 62) (full_residual_row56_query 62)
    complete_dot_56_62 (by decide +kernel)

theorem complete_dot_56_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 63 k) = 984663119199 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 63
    fullFactorRow56 fullFactorRow63 full_factor_row56_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_56_63 :
    IntegerResidualGenerated.H0.EntryIdentity 56 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 63
    1887770547152490 (-26569638951999) 984663119199
    (full_gram_row56_query 63) (full_residual_row56_query 63)
    complete_dot_56_63 (by decide +kernel)

theorem complete_dot_56_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 64 k) = 164242049252589 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 64
    fullFactorRow56 fullFactorRow64 full_factor_row56_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_56_64 :
    IntegerResidualGenerated.H0.EntryIdentity 56 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 64
    314885014005015168 (-7064097715389) 164242049252589
    (full_gram_row56_query 64) (full_residual_row56_query 64)
    complete_dot_56_64 (by decide +kernel)

theorem complete_dot_56_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 65 k) = 164242044210121 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 65
    fullFactorRow56 factorRow65 full_factor_row56_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_56_65 :
    IntegerResidualGenerated.H0.EntryIdentity 56 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 65
    314885014005015168 2603326976679 164242044210121
    (full_gram_row56_query 65) (full_residual_row56_query 65)
    complete_dot_56_65 (by decide +kernel)

theorem complete_dot_56_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 56 k * IntegerResidualGenerated.H0.cnum 66 k) = 345935834259827 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 56 66
    fullFactorRow56 factorRow66 full_factor_row56_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_56_66 :
    IntegerResidualGenerated.H0.EntryIdentity 56 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 56 66
    663228514322475860 (-13056298724227) 345935834259827
    (full_gram_row56_query 66) (full_residual_row56_query 66)
    complete_dot_56_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
