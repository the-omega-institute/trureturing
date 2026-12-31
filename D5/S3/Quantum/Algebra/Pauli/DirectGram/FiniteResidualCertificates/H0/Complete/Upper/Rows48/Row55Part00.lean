/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row55Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_55_55 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row55Part00.full_entry_55_55
   digest: Exact full_entry_55_55 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_55_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 55 k) = 538254964483679 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 55
    fullFactorRow55 fullFactorRow55 full_factor_row55_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_55_55 :
    IntegerResidualGenerated.H0.EntryIdentity 55 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 55
    1033860157683250755 1917201520176892521 538254964483679
    (full_gram_row55_query 55) (full_residual_row55_query 55)
    complete_dot_55_55 (by decide +kernel)

theorem complete_dot_55_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 56 k) = 345935818402087 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 56
    fullFactorRow55 fullFactorRow56 full_factor_row55_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_55_56 :
    IntegerResidualGenerated.H0.EntryIdentity 55 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 56
    663228514322475860 17346176261513 345935818402087
    (full_gram_row55_query 56) (full_residual_row55_query 56)
    complete_dot_55_56 (by decide +kernel)

theorem complete_dot_55_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031320121919 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 57
    fullFactorRow55 fullFactorRow57 full_factor_row55_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_55_57 :
    IntegerResidualGenerated.H0.EntryIdentity 55 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 57
    34569671460686817 6491623588281 18031320121919
    (full_gram_row55_query 57) (full_residual_row55_query 57)
    complete_dot_55_57 (by decide +kernel)

theorem complete_dot_55_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 58 k) = 984656353024 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 58
    fullFactorRow55 fullFactorRow58 full_factor_row55_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_55_58 :
    IntegerResidualGenerated.H0.EntryIdentity 55 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 58
    1887770547152490 (-13597521475824) 984656353024
    (full_gram_row55_query 58) (full_residual_row55_query 58)
    complete_dot_55_58 (by decide +kernel)

theorem complete_dot_55_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 59 k) = 984652410332 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 59
    fullFactorRow55 fullFactorRow59 full_factor_row55_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_55_59 :
    IntegerResidualGenerated.H0.EntryIdentity 55 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 59
    1887770547152490 (-6038588430732) 984652410332
    (full_gram_row55_query 59) (full_residual_row55_query 59)
    complete_dot_55_59 (by decide +kernel)

theorem complete_dot_55_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 60 k) = 984657101889 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 60
    fullFactorRow55 fullFactorRow60 full_factor_row55_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_55_60 :
    IntegerResidualGenerated.H0.EntryIdentity 55 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 60
    1887770547152490 (-15033246202689) 984657101889
    (full_gram_row55_query 60) (full_residual_row55_query 60)
    complete_dot_55_60 (by decide +kernel)

theorem complete_dot_55_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 61 k) = 984644601905 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 61
    fullFactorRow55 fullFactorRow61 full_factor_row55_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_55_61 :
    IntegerResidualGenerated.H0.EntryIdentity 55 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 61
    1887770547152490 8931735622095 984644601905
    (full_gram_row55_query 61) (full_residual_row55_query 61)
    complete_dot_55_61 (by decide +kernel)

theorem complete_dot_55_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 62 k) = 984649851814 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 62
    fullFactorRow55 fullFactorRow62 full_factor_row55_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_55_62 :
    IntegerResidualGenerated.H0.EntryIdentity 55 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 62
    1887770547152490 (-1133395162614) 984649851814
    (full_gram_row55_query 62) (full_residual_row55_query 62)
    complete_dot_55_62 (by decide +kernel)

theorem complete_dot_55_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 63 k) = 984654698999 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 63
    fullFactorRow55 fullFactorRow63 full_factor_row55_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_55_63 :
    IntegerResidualGenerated.H0.EntryIdentity 55 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 63
    1887770547152490 (-10426423091799) 984654698999
    (full_gram_row55_query 63) (full_residual_row55_query 63)
    complete_dot_55_63 (by decide +kernel)

theorem complete_dot_55_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 64 k) = 164242060350712 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 64
    fullFactorRow55 fullFactorRow64 full_factor_row55_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_55_64 :
    IntegerResidualGenerated.H0.EntryIdentity 55 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 64
    314885014005015168 (-28341430229112) 164242060350712
    (full_gram_row55_query 64) (full_residual_row55_query 64)
    complete_dot_55_64 (by decide +kernel)

theorem complete_dot_55_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 65 k) = 345935836264229 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 65
    fullFactorRow55 factorRow65 full_factor_row55_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_55_65 :
    IntegerResidualGenerated.H0.EntryIdentity 55 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 65
    663228514322475860 (-16899140243029) 345935836264229
    (full_gram_row55_query 65) (full_residual_row55_query 65)
    complete_dot_55_65 (by decide +kernel)

theorem complete_dot_55_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 55 k * IntegerResidualGenerated.H0.cnum 66 k) = 164242043827181 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 55 66
    fullFactorRow55 factorRow66 full_factor_row55_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_55_66 :
    IntegerResidualGenerated.H0.EntryIdentity 55 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 55 66
    314885014005015168 3337499927619 164242043827181
    (full_gram_row55_query 66) (full_residual_row55_query 66)
    complete_dot_55_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
