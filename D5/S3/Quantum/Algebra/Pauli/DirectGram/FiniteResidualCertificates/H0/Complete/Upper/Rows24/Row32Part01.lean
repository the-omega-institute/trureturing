/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row32Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_32_56 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row32Part01.full_entry_32_56
   digest: Exact full_entry_32_56 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_32_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535398749784) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 56
    fullFactorRow32 fullFactorRow56 full_factor_row32_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_32_56 :
    IntegerResidualGenerated.H0.EntryIdentity 32 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 56
    (-87300526805747190) (-14787262555416) (-45535398749784)
    (full_gram_row32_query 56) (full_residual_row32_query 56)
    complete_dot_32_56 (by decide +kernel)

theorem complete_dot_32_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683516680990) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 57
    fullFactorRow32 fullFactorRow57 full_factor_row32_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_32_57 :
    IntegerResidualGenerated.H0.EntryIdentity 32 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 57
    (-181527332438635040) 425675668990 (-94683516680990)
    (full_gram_row32_query 57) (full_residual_row32_query 57)
    complete_dot_32_57 (by decide +kernel)

theorem complete_dot_32_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 58 k) = 984643824782 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 58
    fullFactorRow32 fullFactorRow58 full_factor_row32_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_32_58 :
    IntegerResidualGenerated.H0.EntryIdentity 32 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 58
    1887770547152490 10421636614818 984643824782
    (full_gram_row32_query 58) (full_residual_row32_query 58)
    complete_dot_32_58 (by decide +kernel)

theorem complete_dot_32_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 59 k) = (-45535403040915) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 59
    fullFactorRow32 fullFactorRow59 full_factor_row32_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_32_59 :
    IntegerResidualGenerated.H0.EntryIdentity 32 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 59
    (-87300526805747190) (-6560301911085) (-45535403040915)
    (full_gram_row32_query 59) (full_residual_row32_query 59)
    complete_dot_32_59 (by decide +kernel)

theorem complete_dot_32_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 60 k) = 984664396375 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 60
    fullFactorRow32 fullFactorRow60 full_factor_row32_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_32_60 :
    IntegerResidualGenerated.H0.EntryIdentity 32 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 60
    1887770547152490 (-29018242056375) 984664396375
    (full_gram_row32_query 60) (full_residual_row32_query 60)
    complete_dot_32_60 (by decide +kernel)

theorem complete_dot_32_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 61 k) = (-78723917651734) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 61
    fullFactorRow32 fullFactorRow61 full_factor_row32_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_32_61 :
    IntegerResidualGenerated.H0.EntryIdentity 32 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 61
    (-150929568841545780) 4804276296534 (-78723917651734)
    (full_gram_row32_query 61) (full_residual_row32_query 61)
    complete_dot_32_61 (by decide +kernel)

theorem complete_dot_32_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 62 k) = (-78723920897108) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 62
    fullFactorRow32 fullFactorRow62 full_factor_row32_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_32_62 :
    IntegerResidualGenerated.H0.EntryIdentity 32 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 62
    (-150929568841545780) 11026310574708 (-78723920897108)
    (full_gram_row32_query 62) (full_residual_row32_query 62)
    complete_dot_32_62 (by decide +kernel)

theorem complete_dot_32_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 63 k) = (-78723921342833) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 63
    fullFactorRow32 fullFactorRow63 full_factor_row32_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_32_63 :
    IntegerResidualGenerated.H0.EntryIdentity 32 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 63
    (-150929568841545780) 11880854990433 (-78723921342833)
    (full_gram_row32_query 63) (full_residual_row32_query 63)
    complete_dot_32_63 (by decide +kernel)

theorem complete_dot_32_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 64 k) = 984648663295 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 64
    fullFactorRow32 fullFactorRow64 full_factor_row32_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_32_64 :
    IntegerResidualGenerated.H0.EntryIdentity 32 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 64
    1887770547152490 1145234652705 984648663295
    (full_gram_row32_query 64) (full_residual_row32_query 64)
    complete_dot_32_64 (by decide +kernel)

theorem complete_dot_32_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 65 k) = 984651963197 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 65
    fullFactorRow32 factorRow65 full_factor_row32_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_32_65 :
    IntegerResidualGenerated.H0.EntryIdentity 32 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 65
    1887770547152490 (-5181340761597) 984651963197
    (full_gram_row32_query 65) (full_residual_row32_query 65)
    complete_dot_32_65 (by decide +kernel)

theorem complete_dot_32_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 32 k * IntegerResidualGenerated.H0.cnum 66 k) = (-45535398749784) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 32 66
    fullFactorRow32 factorRow66 full_factor_row32_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_32_66 :
    IntegerResidualGenerated.H0.EntryIdentity 32 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 32 66
    (-87300526805747190) (-14787262555416) (-45535398749784)
    (full_gram_row32_query 66) (full_residual_row32_query 66)
    complete_dot_32_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
