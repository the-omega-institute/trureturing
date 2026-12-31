/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row21Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row21Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_21_45
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row53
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_21_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 45 k) = 984648034675 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 45
    fullFactorRow21 fullFactorRow45 full_factor_row21_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_21_45 :
    IntegerResidualGenerated.H0.EntryIdentity 21 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 45
    1887770547152490 2350425545325 984648034675
    (full_gram_row21_query 45) (full_residual_row21_query 45)
    complete_dot_21_45 (by decide +kernel)

theorem complete_dot_21_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 46 k) = 984648034675 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 46
    fullFactorRow21 fullFactorRow46 full_factor_row21_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_21_46 :
    IntegerResidualGenerated.H0.EntryIdentity 21 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 46
    1887770547152490 2350425545325 984648034675
    (full_gram_row21_query 46) (full_residual_row21_query 46)
    complete_dot_21_46 (by decide +kernel)

theorem complete_dot_21_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683535620443) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 47
    fullFactorRow21 fullFactorRow47 full_factor_row21_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_21_47 :
    IntegerResidualGenerated.H0.EntryIdentity 21 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 47
    (-181527332438635040) 36736413900043 (-94683535620443)
    (full_gram_row21_query 47) (full_residual_row21_query 47)
    complete_dot_21_47 (by decide +kernel)

theorem complete_dot_21_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723915735025) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 48
    fullFactorRow21 fullFactorRow48 full_factor_row21_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_21_48 :
    IntegerResidualGenerated.H0.EntryIdentity 21 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 48
    (-150929568841545780) 1129559885025 (-78723915735025)
    (full_gram_row21_query 48) (full_residual_row21_query 48)
    complete_dot_21_48 (by decide +kernel)

theorem complete_dot_21_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723916929515) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 49
    fullFactorRow21 fullFactorRow49 full_factor_row21_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_21_49 :
    IntegerResidualGenerated.H0.EntryIdentity 21 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 49
    (-150929568841545780) 3419637307515 (-78723916929515)
    (full_gram_row21_query 49) (full_residual_row21_query 49)
    complete_dot_21_49 (by decide +kernel)

theorem complete_dot_21_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723918970459) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 50
    fullFactorRow21 fullFactorRow50 full_factor_row21_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_21_50 :
    IntegerResidualGenerated.H0.EntryIdentity 21 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 50
    (-150929568841545780) 7332537185259 (-78723918970459)
    (full_gram_row21_query 50) (full_residual_row21_query 50)
    complete_dot_21_50 (by decide +kernel)

theorem complete_dot_21_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 51 k) = 984649499334 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 51
    fullFactorRow21 fullFactorRow51 full_factor_row21_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_21_51 :
    IntegerResidualGenerated.H0.EntryIdentity 21 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 51
    1887770547152490 (-457620154134) 984649499334
    (full_gram_row21_query 51) (full_residual_row21_query 51)
    complete_dot_21_51 (by decide +kernel)

theorem complete_dot_21_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 52 k) = (-45535410791241) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 52
    fullFactorRow21 fullFactorRow52 full_factor_row21_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_21_52 :
    IntegerResidualGenerated.H0.EntryIdentity 21 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 52
    (-87300526805747190) 8298630846441 (-45535410791241)
    (full_gram_row21_query 52) (full_residual_row21_query 52)
    complete_dot_21_52 (by decide +kernel)

theorem complete_dot_21_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 53 k) = 984646729402 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 53
    fullFactorRow21 fullFactorRow53 full_factor_row21_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_21_53 :
    IntegerResidualGenerated.H0.EntryIdentity 21 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 53
    1887770547152490 4852896246198 984646729402
    (full_gram_row21_query 53) (full_residual_row21_query 53)
    complete_dot_21_53 (by decide +kernel)

theorem complete_dot_21_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 54 k) = (-45535407453403) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 54
    fullFactorRow21 fullFactorRow54 full_factor_row21_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_21_54 :
    IntegerResidualGenerated.H0.EntryIdentity 21 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 54
    (-87300526805747190) 1899324495003 (-45535407453403)
    (full_gram_row21_query 54) (full_residual_row21_query 54)
    complete_dot_21_54 (by decide +kernel)

theorem complete_dot_21_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 55 k) = 984648034675 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 55
    fullFactorRow21 fullFactorRow55 full_factor_row21_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_21_55 :
    IntegerResidualGenerated.H0.EntryIdentity 21 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 55
    1887770547152490 2350425545325 984648034675
    (full_gram_row21_query 55) (full_residual_row21_query 55)
    complete_dot_21_55 (by decide +kernel)

theorem complete_dot_21_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 56 k) = 984648034675 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 56
    fullFactorRow21 fullFactorRow56 full_factor_row21_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_21_56 :
    IntegerResidualGenerated.H0.EntryIdentity 21 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 56
    1887770547152490 2350425545325 984648034675
    (full_gram_row21_query 56) (full_residual_row21_query 56)
    complete_dot_21_56 (by decide +kernel)

theorem complete_dot_21_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683535620443) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 57
    fullFactorRow21 fullFactorRow57 full_factor_row21_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_21_57 :
    IntegerResidualGenerated.H0.EntryIdentity 21 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 57
    (-181527332438635040) 36736413900043 (-94683535620443)
    (full_gram_row21_query 57) (full_residual_row21_query 57)
    complete_dot_21_57 (by decide +kernel)

theorem complete_dot_21_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 58 k) = (-78723915735025) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 58
    fullFactorRow21 fullFactorRow58 full_factor_row21_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_21_58 :
    IntegerResidualGenerated.H0.EntryIdentity 21 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 58
    (-150929568841545780) 1129559885025 (-78723915735025)
    (full_gram_row21_query 58) (full_residual_row21_query 58)
    complete_dot_21_58 (by decide +kernel)

theorem complete_dot_21_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 59 k) = (-78723916929515) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 59
    fullFactorRow21 fullFactorRow59 full_factor_row21_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_21_59 :
    IntegerResidualGenerated.H0.EntryIdentity 21 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 59
    (-150929568841545780) 3419637307515 (-78723916929515)
    (full_gram_row21_query 59) (full_residual_row21_query 59)
    complete_dot_21_59 (by decide +kernel)

theorem complete_dot_21_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 60 k) = (-78723918970459) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 60
    fullFactorRow21 fullFactorRow60 full_factor_row21_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_21_60 :
    IntegerResidualGenerated.H0.EntryIdentity 21 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 60
    (-150929568841545780) 7332537185259 (-78723918970459)
    (full_gram_row21_query 60) (full_residual_row21_query 60)
    complete_dot_21_60 (by decide +kernel)

theorem complete_dot_21_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 61 k) = 984649499334 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 61
    fullFactorRow21 fullFactorRow61 full_factor_row21_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_21_61 :
    IntegerResidualGenerated.H0.EntryIdentity 21 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 61
    1887770547152490 (-457620154134) 984649499334
    (full_gram_row21_query 61) (full_residual_row21_query 61)
    complete_dot_21_61 (by decide +kernel)

theorem complete_dot_21_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 62 k) = (-45535410791241) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 62
    fullFactorRow21 fullFactorRow62 full_factor_row21_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_21_62 :
    IntegerResidualGenerated.H0.EntryIdentity 21 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 62
    (-87300526805747190) 8298630846441 (-45535410791241)
    (full_gram_row21_query 62) (full_residual_row21_query 62)
    complete_dot_21_62 (by decide +kernel)

theorem complete_dot_21_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 63 k) = 984646729402 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 63
    fullFactorRow21 fullFactorRow63 full_factor_row21_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_21_63 :
    IntegerResidualGenerated.H0.EntryIdentity 21 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 63
    1887770547152490 4852896246198 984646729402
    (full_gram_row21_query 63) (full_residual_row21_query 63)
    complete_dot_21_63 (by decide +kernel)

theorem complete_dot_21_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 64 k) = (-45535407453403) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 64
    fullFactorRow21 fullFactorRow64 full_factor_row21_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_21_64 :
    IntegerResidualGenerated.H0.EntryIdentity 21 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 64
    (-87300526805747190) 1899324495003 (-45535407453403)
    (full_gram_row21_query 64) (full_residual_row21_query 64)
    complete_dot_21_64 (by decide +kernel)

theorem complete_dot_21_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 65 k) = 984648034675 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 65
    fullFactorRow21 factorRow65 full_factor_row21_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_21_65 :
    IntegerResidualGenerated.H0.EntryIdentity 21 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 65
    1887770547152490 2350425545325 984648034675
    (full_gram_row21_query 65) (full_residual_row21_query 65)
    complete_dot_21_65 (by decide +kernel)

theorem complete_dot_21_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 21 k * IntegerResidualGenerated.H0.cnum 66 k) = 984648034675 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 21 66
    fullFactorRow21 factorRow66 full_factor_row21_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_21_66 :
    IntegerResidualGenerated.H0.EntryIdentity 21 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 21 66
    1887770547152490 2350425545325 984648034675
    (full_gram_row21_query 66) (full_residual_row21_query 66)
    complete_dot_21_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_21_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843234066812 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 45
    fullFactorRow21 fullFactorRow45 full_factor_row21_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_21_45 :
    IntegerResidualGenerated.K0.EntryIdentity 21 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 45
    172142765725633560 28177384086324 23843234066812
    (full_gram_row21_query 45) (full_residual_row21_query 45)
    complete_dot_21_45 (by decide +kernel)

theorem complete_dot_21_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843234066812 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 46
    fullFactorRow21 fullFactorRow46 full_factor_row21_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_21_46 :
    IntegerResidualGenerated.K0.EntryIdentity 21 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 46
    172142765725633560 28177384086324 23843234066812
    (full_gram_row21_query 46) (full_residual_row21_query 46)
    complete_dot_21_46 (by decide +kernel)

theorem complete_dot_21_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279385810150) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 47
    fullFactorRow21 fullFactorRow47 full_factor_row21_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_21_47 :
    IntegerResidualGenerated.K0.EntryIdentity 21 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 47
    (-637357154710120020) (-28581415924050) (-88279385810150)
    (full_gram_row21_query 47) (full_residual_row21_query 47)
    complete_dot_21_47 (by decide +kernel)

theorem complete_dot_21_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589057555951 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 48
    fullFactorRow21 fullFactorRow48 full_factor_row21_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_21_48 :
    IntegerResidualGenerated.K0.EntryIdentity 21 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 48
    415779953383582884 30545681864877 57589057555951
    (full_gram_row21_query 48) (full_residual_row21_query 48)
    complete_dot_21_48 (by decide +kernel)

theorem complete_dot_21_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589057646175 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 49
    fullFactorRow21 fullFactorRow49 full_factor_row21_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_21_49 :
    IntegerResidualGenerated.K0.EntryIdentity 21 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 49
    415779953383582884 29894285065725 57589057646175
    (full_gram_row21_query 49) (full_residual_row21_query 49)
    complete_dot_21_49 (by decide +kernel)

theorem complete_dot_21_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589058681008 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 50
    fullFactorRow21 fullFactorRow50 full_factor_row21_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_21_50 :
    IntegerResidualGenerated.K0.EntryIdentity 21 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 50
    415779953383582884 22423025712816 57589058681008
    (full_gram_row21_query 50) (full_residual_row21_query 50)
    complete_dot_21_50 (by decide +kernel)

theorem complete_dot_21_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843235675076 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 51
    fullFactorRow21 fullFactorRow51 full_factor_row21_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_21_51 :
    IntegerResidualGenerated.K0.EntryIdentity 21 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 51
    172142765725633560 16566083082252 23843235675076
    (full_gram_row21_query 51) (full_residual_row21_query 51)
    complete_dot_21_51 (by decide +kernel)

theorem complete_dot_21_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 52 k) = 17551929068894 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 52
    fullFactorRow21 fullFactorRow52 full_factor_row21_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_21_52 :
    IntegerResidualGenerated.K0.EntryIdentity 21 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 52
    126720950987036340 7397520298938 17551929068894
    (full_gram_row21_query 52) (full_residual_row21_query 52)
    complete_dot_21_52 (by decide +kernel)

theorem complete_dot_21_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843229722817 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 53
    fullFactorRow21 fullFactorRow53 full_factor_row21_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_21_53 :
    IntegerResidualGenerated.K0.EntryIdentity 21 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 53
    172142765725633560 59540041899459 23843229722817
    (full_gram_row21_query 53) (full_residual_row21_query 53)
    complete_dot_21_53 (by decide +kernel)

theorem complete_dot_21_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 54 k) = 17551925102417 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 54
    fullFactorRow21 fullFactorRow54 full_factor_row21_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_21_54 :
    IntegerResidualGenerated.K0.EntryIdentity 21 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 54
    126720950987036340 36034583848659 17551925102417
    (full_gram_row21_query 54) (full_residual_row21_query 54)
    complete_dot_21_54 (by decide +kernel)

theorem complete_dot_21_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843234066812 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 55
    fullFactorRow21 fullFactorRow55 full_factor_row21_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_21_55 :
    IntegerResidualGenerated.K0.EntryIdentity 21 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 55
    172142765725633560 28177384086324 23843234066812
    (full_gram_row21_query 55) (full_residual_row21_query 55)
    complete_dot_21_55 (by decide +kernel)

theorem complete_dot_21_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843234066812 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 56
    fullFactorRow21 fullFactorRow56 full_factor_row21_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_21_56 :
    IntegerResidualGenerated.K0.EntryIdentity 21 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 56
    172142765725633560 28177384086324 23843234066812
    (full_gram_row21_query 56) (full_residual_row21_query 56)
    complete_dot_21_56 (by decide +kernel)

theorem complete_dot_21_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279385810150) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 57
    fullFactorRow21 fullFactorRow57 full_factor_row21_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_21_57 :
    IntegerResidualGenerated.K0.EntryIdentity 21 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 57
    (-637357154710120020) (-28581415924050) (-88279385810150)
    (full_gram_row21_query 57) (full_residual_row21_query 57)
    complete_dot_21_57 (by decide +kernel)

theorem complete_dot_21_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 58 k) = 57589057555951 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 58
    fullFactorRow21 fullFactorRow58 full_factor_row21_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_21_58 :
    IntegerResidualGenerated.K0.EntryIdentity 21 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 58
    415779953383582884 30545681864877 57589057555951
    (full_gram_row21_query 58) (full_residual_row21_query 58)
    complete_dot_21_58 (by decide +kernel)

theorem complete_dot_21_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 59 k) = 57589057646175 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 59
    fullFactorRow21 fullFactorRow59 full_factor_row21_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_21_59 :
    IntegerResidualGenerated.K0.EntryIdentity 21 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 59
    415779953383582884 29894285065725 57589057646175
    (full_gram_row21_query 59) (full_residual_row21_query 59)
    complete_dot_21_59 (by decide +kernel)

theorem complete_dot_21_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 60 k) = 57589058681008 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 60
    fullFactorRow21 fullFactorRow60 full_factor_row21_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_21_60 :
    IntegerResidualGenerated.K0.EntryIdentity 21 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 60
    415779953383582884 22423025712816 57589058681008
    (full_gram_row21_query 60) (full_residual_row21_query 60)
    complete_dot_21_60 (by decide +kernel)

theorem complete_dot_21_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843235675076 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 61
    fullFactorRow21 fullFactorRow61 full_factor_row21_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_21_61 :
    IntegerResidualGenerated.K0.EntryIdentity 21 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 61
    172142765725633560 16566083082252 23843235675076
    (full_gram_row21_query 61) (full_residual_row21_query 61)
    complete_dot_21_61 (by decide +kernel)

theorem complete_dot_21_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 62 k) = 17551929068894 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 62
    fullFactorRow21 fullFactorRow62 full_factor_row21_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_21_62 :
    IntegerResidualGenerated.K0.EntryIdentity 21 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 62
    126720950987036340 7397520298938 17551929068894
    (full_gram_row21_query 62) (full_residual_row21_query 62)
    complete_dot_21_62 (by decide +kernel)

theorem complete_dot_21_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843229722817 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 63
    fullFactorRow21 fullFactorRow63 full_factor_row21_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_21_63 :
    IntegerResidualGenerated.K0.EntryIdentity 21 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 63
    172142765725633560 59540041899459 23843229722817
    (full_gram_row21_query 63) (full_residual_row21_query 63)
    complete_dot_21_63 (by decide +kernel)

theorem complete_dot_21_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 64 k) = 17551925102417 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 64
    fullFactorRow21 fullFactorRow64 full_factor_row21_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_21_64 :
    IntegerResidualGenerated.K0.EntryIdentity 21 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 64
    126720950987036340 36034583848659 17551925102417
    (full_gram_row21_query 64) (full_residual_row21_query 64)
    complete_dot_21_64 (by decide +kernel)

theorem complete_dot_21_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843234066812 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 65
    fullFactorRow21 fullFactorRow65 full_factor_row21_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_21_65 :
    IntegerResidualGenerated.K0.EntryIdentity 21 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 65
    172142765725633560 28177384086324 23843234066812
    (full_gram_row21_query 65) (full_residual_row21_query 65)
    complete_dot_21_65 (by decide +kernel)

theorem complete_dot_21_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 21 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843234066812 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 21 66
    fullFactorRow21 fullFactorRow66 full_factor_row21_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_21_66 :
    IntegerResidualGenerated.K0.EntryIdentity 21 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 21 66
    172142765725633560 28177384086324 23843234066812
    (full_gram_row21_query 66) (full_residual_row21_query 66)
    complete_dot_21_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
