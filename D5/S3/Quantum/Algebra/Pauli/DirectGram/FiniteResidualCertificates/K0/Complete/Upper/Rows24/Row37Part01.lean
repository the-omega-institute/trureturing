/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row37Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_37_61 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows24/Row37Part01.full_entry_37_61
   digest: Exact full_entry_37_61 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row37

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_37_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 61 k) = (-65128776847588) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 61
    fullFactorRow37 fullFactorRow61 full_factor_row37_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_37_61 :
    IntegerResidualGenerated.K0.EntryIdentity 37 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 61
    (-470215009082123910) (-24474882952476) (-65128776847588)
    (full_gram_row37_query 61) (full_residual_row37_query 61)
    complete_dot_37_61 (by decide +kernel)

theorem complete_dot_37_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 62 k) = (-65128774871843) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 62
    fullFactorRow37 fullFactorRow62 full_factor_row37_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_37_62 :
    IntegerResidualGenerated.K0.EntryIdentity 37 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 62
    (-470215009082123910) (-38739313358361) (-65128774871843)
    (full_gram_row37_query 62) (full_residual_row37_query 62)
    complete_dot_37_62 (by decide +kernel)

theorem complete_dot_37_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 63 k) = (-65128775256068) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 63
    fullFactorRow37 fullFactorRow63 full_factor_row37_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_37_63 :
    IntegerResidualGenerated.K0.EntryIdentity 37 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 63
    (-470215009082123910) (-35965296077436) (-65128775256068)
    (full_gram_row37_query 63) (full_residual_row37_query 63)
    complete_dot_37_63 (by decide +kernel)

theorem complete_dot_37_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 64 k) = (-65128772107514) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 64
    fullFactorRow37 fullFactorRow64 full_factor_row37_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_37_64 :
    IntegerResidualGenerated.K0.EntryIdentity 37 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 64
    (-470215009082123910) (-58697141235678) (-65128772107514)
    (full_gram_row37_query 64) (full_residual_row37_query 64)
    complete_dot_37_64 (by decide +kernel)

theorem complete_dot_37_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 65 k) = (-65128772985753) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 65
    fullFactorRow37 fullFactorRow65 full_factor_row37_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_37_65 :
    IntegerResidualGenerated.K0.EntryIdentity 37 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 65
    (-470215009082123910) (-52356455015931) (-65128772985753)
    (full_gram_row37_query 65) (full_residual_row37_query 65)
    complete_dot_37_65 (by decide +kernel)

theorem complete_dot_37_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 37 k * IntegerResidualGenerated.K0.cnum 66 k) = (-65128774005378) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 37 66
    fullFactorRow37 fullFactorRow66 full_factor_row37_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_37_66 :
    IntegerResidualGenerated.K0.EntryIdentity 37 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 37 66
    (-470215009082123910) (-44994993970806) (-65128774005378)
    (full_gram_row37_query 66) (full_residual_row37_query 66)
    complete_dot_37_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
