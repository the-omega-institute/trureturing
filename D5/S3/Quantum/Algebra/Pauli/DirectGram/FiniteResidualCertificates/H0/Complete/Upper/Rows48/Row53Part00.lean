/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row53Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_53_53 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows48/Row53Part00.full_entry_53_53
   digest: Exact full_entry_53_53 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_53_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 53 k) = 538254963939630 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 53
    fullFactorRow53 fullFactorRow53 full_factor_row53_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_53_53 :
    IntegerResidualGenerated.H0.EntryIdentity 53 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 53
    1033860157683250755 1917202563228179370 538254963939630
    (full_gram_row53_query 53) (full_residual_row53_query 53)
    complete_dot_53_53 (by decide +kernel)

theorem complete_dot_53_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535400905172) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 54
    fullFactorRow53 fullFactorRow54 full_factor_row53_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_53_54 :
    IntegerResidualGenerated.H0.EntryIdentity 53 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 54
    (-87300526805747190) (-10654950526428) (-45535400905172)
    (full_gram_row53_query 54) (full_residual_row53_query 54)
    complete_dot_53_54 (by decide +kernel)

theorem complete_dot_53_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 55 k) = (-45535402873469) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 55
    fullFactorRow53 fullFactorRow55 full_factor_row53_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_53_55 :
    IntegerResidualGenerated.H0.EntryIdentity 53 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 55
    (-87300526805747190) (-6881329549731) (-45535402873469)
    (full_gram_row53_query 55) (full_residual_row53_query 55)
    complete_dot_53_55 (by decide +kernel)

theorem complete_dot_53_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535392379652) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 56
    fullFactorRow53 fullFactorRow56 full_factor_row53_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_53_56 :
    IntegerResidualGenerated.H0.EntryIdentity 53 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 56
    (-87300526805747190) (-27000085995948) (-45535392379652)
    (full_gram_row53_query 56) (full_residual_row53_query 56)
    complete_dot_53_56 (by decide +kernel)

theorem complete_dot_53_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031318801860 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 57
    fullFactorRow53 fullFactorRow57 full_factor_row53_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_53_57 :
    IntegerResidualGenerated.H0.EntryIdentity 53 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 57
    34569671460686817 9022442023140 18031318801860
    (full_gram_row53_query 57) (full_residual_row53_query 57)
    complete_dot_53_57 (by decide +kernel)

theorem complete_dot_53_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 58 k) = 984651565466 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 58
    fullFactorRow53 fullFactorRow58 full_factor_row53_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_53_58 :
    IntegerResidualGenerated.H0.EntryIdentity 53 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 58
    1887770547152490 (-4418810490666) 984651565466
    (full_gram_row53_query 58) (full_residual_row53_query 58)
    complete_dot_53_58 (by decide +kernel)

theorem complete_dot_53_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 59 k) = 984653478573 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 59
    fullFactorRow53 fullFactorRow59 full_factor_row53_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_53_59 :
    IntegerResidualGenerated.H0.EntryIdentity 53 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 59
    1887770547152490 (-8086621144173) 984653478573
    (full_gram_row53_query 59) (full_residual_row53_query 59)
    complete_dot_53_59 (by decide +kernel)

theorem complete_dot_53_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 60 k) = 984649263524 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 60
    fullFactorRow53 fullFactorRow60 full_factor_row53_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_53_60 :
    IntegerResidualGenerated.H0.EntryIdentity 53 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 60
    1887770547152490 (-5524986324) 984649263524
    (full_gram_row53_query 60) (full_residual_row53_query 60)
    complete_dot_53_60 (by decide +kernel)

theorem complete_dot_53_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 61 k) = 164242054183785 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 61
    fullFactorRow53 fullFactorRow61 full_factor_row53_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_53_61 :
    IntegerResidualGenerated.H0.EntryIdentity 53 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 61
    314885014005015168 (-16518191617785) 164242054183785
    (full_gram_row53_query 61) (full_residual_row53_query 61)
    complete_dot_53_61 (by decide +kernel)

theorem complete_dot_53_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 62 k) = 164242058801531 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 62
    fullFactorRow53 fullFactorRow62 full_factor_row53_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_53_62 :
    IntegerResidualGenerated.H0.EntryIdentity 53 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 62
    314885014005015168 (-25371338866731) 164242058801531
    (full_gram_row53_query 62) (full_residual_row53_query 62)
    complete_dot_53_62 (by decide +kernel)

theorem complete_dot_53_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 63 k) = 345935831388418 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 63
    fullFactorRow53 fullFactorRow63 full_factor_row53_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_53_63 :
    IntegerResidualGenerated.H0.EntryIdentity 53 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 63
    663228514322475860 (-7551230518018) 345935831388418
    (full_gram_row53_query 63) (full_residual_row53_query 63)
    complete_dot_53_63 (by decide +kernel)

theorem complete_dot_53_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 64 k) = 984654157203 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 64
    fullFactorRow53 fullFactorRow64 full_factor_row53_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_53_64 :
    IntegerResidualGenerated.H0.EntryIdentity 53 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 64
    1887770547152490 (-9387691258803) 984654157203
    (full_gram_row53_query 64) (full_residual_row53_query 64)
    complete_dot_53_64 (by decide +kernel)

theorem complete_dot_53_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 65 k) = 984652188906 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 65
    fullFactorRow53 factorRow65 full_factor_row53_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_53_65 :
    IntegerResidualGenerated.H0.EntryIdentity 53 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 65
    1887770547152490 (-5614070282106) 984652188906
    (full_gram_row53_query 65) (full_residual_row53_query 65)
    complete_dot_53_65 (by decide +kernel)

theorem complete_dot_53_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 53 k * IntegerResidualGenerated.H0.cnum 66 k) = 984662682723 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 53 66
    fullFactorRow53 factorRow66 full_factor_row53_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_53_66 :
    IntegerResidualGenerated.H0.EntryIdentity 53 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 53 66
    1887770547152490 (-25732826728323) 984662682723
    (full_gram_row53_query 66) (full_residual_row53_query 66)
    complete_dot_53_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
