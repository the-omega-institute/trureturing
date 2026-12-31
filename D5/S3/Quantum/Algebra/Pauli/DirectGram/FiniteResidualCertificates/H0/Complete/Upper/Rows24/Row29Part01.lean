/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row29Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_29_53 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row29Part01.full_entry_29_53
   digest: Exact full_entry_29_53 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row53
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_29_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 53 k) = (-45535406122238) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 53
    fullFactorRow29 fullFactorRow53 full_factor_row29_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_29_53 :
    IntegerResidualGenerated.H0.EntryIdentity 29 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 53
    (-87300526805747190) (-652786374162) (-45535406122238)
    (full_gram_row29_query 53) (full_residual_row29_query 53)
    complete_dot_29_53 (by decide +kernel)

theorem complete_dot_29_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 54 k) = 984645218253 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 54
    fullFactorRow29 fullFactorRow54 full_factor_row29_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_29_54 :
    IntegerResidualGenerated.H0.EntryIdentity 29 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 54
    1887770547152490 7750072620147 984645218253
    (full_gram_row29_query 54) (full_residual_row29_query 54)
    complete_dot_29_54 (by decide +kernel)

theorem complete_dot_29_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535414099968) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 55
    fullFactorRow29 fullFactorRow55 full_factor_row29_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_29_55 :
    IntegerResidualGenerated.H0.EntryIdentity 29 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 55
    (-87300526805747190) 14642125559568 (-45535414099968)
    (full_gram_row29_query 55) (full_residual_row29_query 55)
    complete_dot_29_55 (by decide +kernel)

theorem complete_dot_29_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 56 k) = 984645563557 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 56
    fullFactorRow29 fullFactorRow56 full_factor_row29_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_29_56 :
    IntegerResidualGenerated.H0.EntryIdentity 29 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 56
    1887770547152490 7088055446043 984645563557
    (full_gram_row29_query 56) (full_residual_row29_query 56)
    complete_dot_29_56 (by decide +kernel)

theorem complete_dot_29_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683526289285) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 57
    fullFactorRow29 fullFactorRow57 full_factor_row29_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_29_57 :
    IntegerResidualGenerated.H0.EntryIdentity 29 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 57
    (-181527332438635040) 18846708451285 (-94683526289285)
    (full_gram_row29_query 57) (full_residual_row29_query 57)
    complete_dot_29_57 (by decide +kernel)

theorem complete_dot_29_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 58 k) = (-78723914100069) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 58
    fullFactorRow29 fullFactorRow58 full_factor_row29_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_29_58 :
    IntegerResidualGenerated.H0.EntryIdentity 29 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 58
    (-150929568841545780) (-2004979393131) (-78723914100069)
    (full_gram_row29_query 58) (full_residual_row29_query 58)
    complete_dot_29_58 (by decide +kernel)

theorem complete_dot_29_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 59 k) = (-78723916364877) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 59
    fullFactorRow29 fullFactorRow59 full_factor_row29_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_29_59 :
    IntegerResidualGenerated.H0.EntryIdentity 29 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 59
    (-150929568841545780) 2337112769277 (-78723916364877)
    (full_gram_row29_query 59) (full_residual_row29_query 59)
    complete_dot_29_59 (by decide +kernel)

theorem complete_dot_29_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 60 k) = (-78723913194915) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 60
    fullFactorRow29 fullFactorRow60 full_factor_row29_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_29_60 :
    IntegerResidualGenerated.H0.EntryIdentity 29 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 60
    (-150929568841545780) (-3740341547085) (-78723913194915)
    (full_gram_row29_query 60) (full_residual_row29_query 60)
    complete_dot_29_60 (by decide +kernel)

theorem complete_dot_29_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 61 k) = 984656652840 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 61
    fullFactorRow29 fullFactorRow61 full_factor_row29_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_29_61 :
    IntegerResidualGenerated.H0.EntryIdentity 29 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 61
    1887770547152490 (-14172329010840) 984656652840
    (full_gram_row29_query 61) (full_residual_row29_query 61)
    complete_dot_29_61 (by decide +kernel)

theorem complete_dot_29_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 62 k) = 984655033084 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 62
    fullFactorRow29 fullFactorRow62 full_factor_row29_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_29_62 :
    IntegerResidualGenerated.H0.EntryIdentity 29 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 62
    1887770547152490 (-11066931187884) 984655033084
    (full_gram_row29_query 62) (full_residual_row29_query 62)
    complete_dot_29_62 (by decide +kernel)

theorem complete_dot_29_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 63 k) = (-45535406122238) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 63
    fullFactorRow29 fullFactorRow63 full_factor_row29_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_29_63 :
    IntegerResidualGenerated.H0.EntryIdentity 29 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 63
    (-87300526805747190) (-652786374162) (-45535406122238)
    (full_gram_row29_query 63) (full_residual_row29_query 63)
    complete_dot_29_63 (by decide +kernel)

theorem complete_dot_29_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 64 k) = 984645218253 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 64
    fullFactorRow29 fullFactorRow64 full_factor_row29_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_29_64 :
    IntegerResidualGenerated.H0.EntryIdentity 29 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 64
    1887770547152490 7750072620147 984645218253
    (full_gram_row29_query 64) (full_residual_row29_query 64)
    complete_dot_29_64 (by decide +kernel)

theorem complete_dot_29_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 65 k) = (-45535414099968) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 65
    fullFactorRow29 factorRow65 full_factor_row29_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_29_65 :
    IntegerResidualGenerated.H0.EntryIdentity 29 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 65
    (-87300526805747190) 14642125559568 (-45535414099968)
    (full_gram_row29_query 65) (full_residual_row29_query 65)
    complete_dot_29_65 (by decide +kernel)

theorem complete_dot_29_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 66 k) = 984645563557 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 66
    fullFactorRow29 factorRow66 full_factor_row29_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_29_66 :
    IntegerResidualGenerated.H0.EntryIdentity 29 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 66
    1887770547152490 7088055446043 984645563557
    (full_gram_row29_query 66) (full_residual_row29_query 66)
    complete_dot_29_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
