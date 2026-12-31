/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row11Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_11_59 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row11Part02.full_entry_11_59
   digest: Exact full_entry_11_59 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_11_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 59 k) = 984644739510 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 59
    fullFactorRow11 fullFactorRow59 full_factor_row11_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_11_59 :
    IntegerResidualGenerated.H0.EntryIdentity 11 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 59
    1887770547152490 8667919178490 984644739510
    (full_gram_row11_query 59) (full_residual_row11_query 59)
    complete_dot_11_59 (by decide +kernel)

theorem complete_dot_11_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 60 k) = (-45535402045708) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 60
    fullFactorRow11 fullFactorRow60 full_factor_row11_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_11_60 :
    IntegerResidualGenerated.H0.EntryIdentity 11 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 60
    (-87300526805747190) (-8468313766692) (-45535402045708)
    (full_gram_row11_query 60) (full_residual_row11_query 60)
    complete_dot_11_60 (by decide +kernel)

theorem complete_dot_11_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 61 k) = 984662320083 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 61
    fullFactorRow11 fullFactorRow61 full_factor_row11_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_11_61 :
    IntegerResidualGenerated.H0.EntryIdentity 11 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 61
    1887770547152490 (-25037572957683) 984662320083
    (full_gram_row11_query 61) (full_residual_row11_query 61)
    complete_dot_11_61 (by decide +kernel)

theorem complete_dot_11_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 62 k) = (-45535399882401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 62
    fullFactorRow11 fullFactorRow62 full_factor_row11_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_11_62 :
    IntegerResidualGenerated.H0.EntryIdentity 11 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 62
    (-87300526805747190) (-12615808110399) (-45535399882401)
    (full_gram_row11_query 62) (full_residual_row11_query 62)
    complete_dot_11_62 (by decide +kernel)

theorem complete_dot_11_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 63 k) = 984644497515 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 63
    fullFactorRow11 fullFactorRow63 full_factor_row11_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_11_63 :
    IntegerResidualGenerated.H0.EntryIdentity 11 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 63
    1887770547152490 9131872234485 984644497515
    (full_gram_row11_query 63) (full_residual_row11_query 63)
    complete_dot_11_63 (by decide +kernel)

theorem complete_dot_11_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 64
    fullFactorRow11 fullFactorRow64 full_factor_row11_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_11_64 :
    IntegerResidualGenerated.H0.EntryIdentity 11 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 64
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 64) (full_residual_row11_query 64)
    complete_dot_11_64 (by decide +kernel)

theorem complete_dot_11_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 65
    fullFactorRow11 factorRow65 full_factor_row11_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_11_65 :
    IntegerResidualGenerated.H0.EntryIdentity 11 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 65
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 65) (full_residual_row11_query 65)
    complete_dot_11_65 (by decide +kernel)

theorem complete_dot_11_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 11 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723916613177) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 11 66
    fullFactorRow11 factorRow66 full_factor_row11_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_11_66 :
    IntegerResidualGenerated.H0.EntryIdentity 11 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 11 66
    (-150929568841545780) 2813153777577 (-78723916613177)
    (full_gram_row11_query 66) (full_residual_row11_query 66)
    complete_dot_11_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
