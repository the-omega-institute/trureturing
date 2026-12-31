/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row06Part02
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row06Part02.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_06_54
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_06_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 54
    fullFactorRow06 fullFactorRow54 full_factor_row06_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_06_54 :
    IntegerResidualGenerated.H0.EntryIdentity 6 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 54
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 54) (full_residual_row06_query 54)
    complete_dot_06_54 (by decide +kernel)

theorem complete_dot_06_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 55
    fullFactorRow06 fullFactorRow55 full_factor_row06_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_06_55 :
    IntegerResidualGenerated.H0.EntryIdentity 6 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 55
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 55) (full_residual_row06_query 55)
    complete_dot_06_55 (by decide +kernel)

theorem complete_dot_06_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 56
    fullFactorRow06 fullFactorRow56 full_factor_row06_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_06_56 :
    IntegerResidualGenerated.H0.EntryIdentity 6 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 56
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 56) (full_residual_row06_query 56)
    complete_dot_06_56 (by decide +kernel)

theorem complete_dot_06_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683520664003) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 57
    fullFactorRow06 fullFactorRow57 full_factor_row06_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_06_57 :
    IntegerResidualGenerated.H0.EntryIdentity 6 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 57
    (-181527332438635040) 8061912175603 (-94683520664003)
    (full_gram_row06_query 57) (full_residual_row06_query 57)
    complete_dot_06_57 (by decide +kernel)

theorem complete_dot_06_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 58 k) = 984641448470 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 58
    fullFactorRow06 fullFactorRow58 full_factor_row06_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_06_58 :
    IntegerResidualGenerated.H0.EntryIdentity 6 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 58
    1887770547152490 14977504357530 984641448470
    (full_gram_row06_query 58) (full_residual_row06_query 58)
    complete_dot_06_58 (by decide +kernel)

theorem complete_dot_06_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 59 k) = (-45535405500717) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 59
    fullFactorRow06 fullFactorRow59 full_factor_row06_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_06_59 :
    IntegerResidualGenerated.H0.EntryIdentity 6 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 59
    (-87300526805747190) (-1844367056883) (-45535405500717)
    (full_gram_row06_query 59) (full_residual_row06_query 59)
    complete_dot_06_59 (by decide +kernel)

theorem complete_dot_06_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 60 k) = 984649606963 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 60
    fullFactorRow06 fullFactorRow60 full_factor_row06_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_06_60 :
    IntegerResidualGenerated.H0.EntryIdentity 6 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 60
    1887770547152490 (-663966580563) 984649606963
    (full_gram_row06_query 60) (full_residual_row06_query 60)
    complete_dot_06_60 (by decide +kernel)

theorem complete_dot_06_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 61 k) = (-45535398893885) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 61
    fullFactorRow06 fullFactorRow61 full_factor_row06_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_06_61 :
    IntegerResidualGenerated.H0.EntryIdentity 6 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 61
    (-87300526805747190) (-14510991974115) (-45535398893885)
    (full_gram_row06_query 61) (full_residual_row06_query 61)
    complete_dot_06_61 (by decide +kernel)

theorem complete_dot_06_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 62 k) = 984647864991 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 62
    fullFactorRow06 fullFactorRow62 full_factor_row06_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_06_62 :
    IntegerResidualGenerated.H0.EntryIdentity 6 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 62
    1887770547152490 2675743879809 984647864991
    (full_gram_row06_query 62) (full_residual_row06_query 62)
    complete_dot_06_62 (by decide +kernel)

theorem complete_dot_06_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 63 k) = 984647864991 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 63
    fullFactorRow06 fullFactorRow63 full_factor_row06_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_06_63 :
    IntegerResidualGenerated.H0.EntryIdentity 6 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 63
    1887770547152490 2675743879809 984647864991
    (full_gram_row06_query 63) (full_residual_row06_query 63)
    complete_dot_06_63 (by decide +kernel)

theorem complete_dot_06_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 64 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 64
    fullFactorRow06 fullFactorRow64 full_factor_row06_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_06_64 :
    IntegerResidualGenerated.H0.EntryIdentity 6 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 64
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 64) (full_residual_row06_query 64)
    complete_dot_06_64 (by decide +kernel)

theorem complete_dot_06_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 65 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 65
    fullFactorRow06 factorRow65 full_factor_row06_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_06_65 :
    IntegerResidualGenerated.H0.EntryIdentity 6 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 65
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 65) (full_residual_row06_query 65)
    complete_dot_06_65 (by decide +kernel)

theorem complete_dot_06_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 6 k * IntegerResidualGenerated.H0.cnum 66 k) = (-78723908614580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 6 66
    fullFactorRow06 factorRow66 full_factor_row06_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_06_66 :
    IntegerResidualGenerated.H0.EntryIdentity 6 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 6 66
    (-150929568841545780) (-12521764389420) (-78723908614580)
    (full_gram_row06_query 66) (full_residual_row06_query 66)
    complete_dot_06_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_06_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 54 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 54
    fullFactorRow06 fullFactorRow54 full_factor_row06_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_06_54 :
    IntegerResidualGenerated.K0.EntryIdentity 6 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 54
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 54) (full_residual_row06_query 54)
    complete_dot_06_54 (by decide +kernel)

theorem complete_dot_06_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 55 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 55
    fullFactorRow06 fullFactorRow55 full_factor_row06_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_06_55 :
    IntegerResidualGenerated.K0.EntryIdentity 6 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 55
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 55) (full_residual_row06_query 55)
    complete_dot_06_55 (by decide +kernel)

theorem complete_dot_06_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 56 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 56
    fullFactorRow06 fullFactorRow56 full_factor_row06_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_06_56 :
    IntegerResidualGenerated.K0.EntryIdentity 6 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 56
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 56) (full_residual_row06_query 56)
    complete_dot_06_56 (by decide +kernel)

theorem complete_dot_06_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279389116240) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 57
    fullFactorRow06 fullFactorRow57 full_factor_row06_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_06_57 :
    IntegerResidualGenerated.K0.EntryIdentity 6 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 57
    (-637357154710120020) (-4712196606480) (-88279389116240)
    (full_gram_row06_query 57) (full_residual_row06_query 57)
    complete_dot_06_57 (by decide +kernel)

theorem complete_dot_06_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843240401068 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 58
    fullFactorRow06 fullFactorRow58 full_factor_row06_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_06_58 :
    IntegerResidualGenerated.K0.EntryIdentity 6 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 58
    172142765725633560 (-17554506357564) 23843240401068
    (full_gram_row06_query 58) (full_residual_row06_query 58)
    complete_dot_06_58 (by decide +kernel)

theorem complete_dot_06_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 59 k) = 17551919338752 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 59
    fullFactorRow06 fullFactorRow59 full_factor_row06_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_06_59 :
    IntegerResidualGenerated.K0.EntryIdentity 6 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 59
    126720950987036340 77646936796704 17551919338752
    (full_gram_row06_query 59) (full_residual_row06_query 59)
    complete_dot_06_59 (by decide +kernel)

theorem complete_dot_06_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843236684661 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 60
    fullFactorRow06 fullFactorRow60 full_factor_row06_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_06_60 :
    IntegerResidualGenerated.K0.EntryIdentity 6 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 60
    172142765725633560 9277108558047 23843236684661
    (full_gram_row06_query 60) (full_residual_row06_query 60)
    complete_dot_06_60 (by decide +kernel)

theorem complete_dot_06_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 61 k) = 17551932049319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 61
    fullFactorRow06 fullFactorRow61 full_factor_row06_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_06_61 :
    IntegerResidualGenerated.K0.EntryIdentity 6 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 61
    126720950987036340 (-14120471644587) 17551932049319
    (full_gram_row06_query 61) (full_residual_row06_query 61)
    complete_dot_06_61 (by decide +kernel)

theorem complete_dot_06_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 62
    fullFactorRow06 fullFactorRow62 full_factor_row06_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_06_62 :
    IntegerResidualGenerated.K0.EntryIdentity 6 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 62
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 62) (full_residual_row06_query 62)
    complete_dot_06_62 (by decide +kernel)

theorem complete_dot_06_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 63
    fullFactorRow06 fullFactorRow63 full_factor_row06_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_06_63 :
    IntegerResidualGenerated.K0.EntryIdentity 6 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 63
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 63) (full_residual_row06_query 63)
    complete_dot_06_63 (by decide +kernel)

theorem complete_dot_06_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 64 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 64
    fullFactorRow06 fullFactorRow64 full_factor_row06_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_06_64 :
    IntegerResidualGenerated.K0.EntryIdentity 6 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 64
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 64) (full_residual_row06_query 64)
    complete_dot_06_64 (by decide +kernel)

theorem complete_dot_06_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 65 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 65
    fullFactorRow06 fullFactorRow65 full_factor_row06_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_06_65 :
    IntegerResidualGenerated.K0.EntryIdentity 6 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 65
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 65) (full_residual_row06_query 65)
    complete_dot_06_65 (by decide +kernel)

theorem complete_dot_06_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 66 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 66
    fullFactorRow06 fullFactorRow66 full_factor_row06_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_06_66 :
    IntegerResidualGenerated.K0.EntryIdentity 6 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 66
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 66) (full_residual_row06_query 66)
    complete_dot_06_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
