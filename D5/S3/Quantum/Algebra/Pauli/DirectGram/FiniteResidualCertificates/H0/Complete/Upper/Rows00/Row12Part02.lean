/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row12Part02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_12_60 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows00/Row12Part02.full_entry_12_60
   digest: Exact full_entry_12_60 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_12_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 60 k) = (-94683515826660) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 60
    fullFactorRow12 fullFactorRow60 full_factor_row12_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_12_60 :
    IntegerResidualGenerated.H0.EntryIdentity 12 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 60
    (-181527332438635040) (-1212246661340) (-94683515826660)
    (full_gram_row12_query 60) (full_residual_row12_query 60)
    complete_dot_12_60 (by decide +kernel)

theorem complete_dot_12_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 61 k) = 18031323476982 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 61
    fullFactorRow12 fullFactorRow61 full_factor_row12_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_12_61 :
    IntegerResidualGenerated.H0.EntryIdentity 12 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 61
    34569671460686817 59293449618 18031323476982
    (full_gram_row12_query 61) (full_residual_row12_query 61)
    complete_dot_12_61 (by decide +kernel)

theorem complete_dot_12_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 62 k) = 18031324700415 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 62
    fullFactorRow12 fullFactorRow62 full_factor_row12_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_12_62 :
    IntegerResidualGenerated.H0.EntryIdentity 12 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 62
    34569671460686817 (-2286273521415) 18031324700415
    (full_gram_row12_query 62) (full_residual_row12_query 62)
    complete_dot_12_62 (by decide +kernel)

theorem complete_dot_12_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 63 k) = (-70623358866905) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 63
    fullFactorRow12 fullFactorRow63 full_factor_row12_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_12_63 :
    IntegerResidualGenerated.H0.EntryIdentity 12 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 63
    (-135399175439062260) (-1196073127095) (-70623358866905)
    (full_gram_row12_query 63) (full_residual_row12_query 63)
    complete_dot_12_63 (by decide +kernel)

theorem complete_dot_12_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 64 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 64
    fullFactorRow12 fullFactorRow64 full_factor_row12_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_12_64 :
    IntegerResidualGenerated.H0.EntryIdentity 12 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 64
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 64) (full_residual_row12_query 64)
    complete_dot_12_64 (by decide +kernel)

theorem complete_dot_12_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 65 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 65
    fullFactorRow12 factorRow65 full_factor_row12_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_12_65 :
    IntegerResidualGenerated.H0.EntryIdentity 12 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 65
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 65) (full_residual_row12_query 65)
    complete_dot_12_65 (by decide +kernel)

theorem complete_dot_12_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 12 k * IntegerResidualGenerated.H0.cnum 66 k) = (-94683517904748) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 12 66
    fullFactorRow12 factorRow66 full_factor_row12_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_12_66 :
    IntegerResidualGenerated.H0.EntryIdentity 12 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 12 66
    (-181527332438635040) 2771865730348 (-94683517904748)
    (full_gram_row12_query 66) (full_residual_row12_query 66)
    complete_dot_12_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
