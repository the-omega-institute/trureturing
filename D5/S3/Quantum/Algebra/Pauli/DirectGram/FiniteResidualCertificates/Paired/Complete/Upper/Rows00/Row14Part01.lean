/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row14Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row14Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_14_38
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row44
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_14_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 38 k) = 984639237778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 38
    fullFactorRow14 fullFactorRow38 full_factor_row14_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_14_38 :
    IntegerResidualGenerated.H0.EntryIdentity 14 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 38
    1887770547152490 19215845270622 984639237778
    (full_gram_row14_query 38) (full_residual_row14_query 38)
    complete_dot_14_38 (by decide +kernel)

theorem complete_dot_14_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 39 k) = (-45535408122091) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 39
    fullFactorRow14 fullFactorRow39 full_factor_row14_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_14_39 :
    IntegerResidualGenerated.H0.EntryIdentity 14 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 39
    (-87300526805747190) 3181333797291 (-45535408122091)
    (full_gram_row14_query 39) (full_residual_row14_query 39)
    complete_dot_14_39 (by decide +kernel)

theorem complete_dot_14_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 40 k) = 984644952887 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 40
    fullFactorRow14 fullFactorRow40 full_factor_row14_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_14_40 :
    IntegerResidualGenerated.H0.EntryIdentity 14 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 40
    1887770547152490 8258832580713 984644952887
    (full_gram_row14_query 40) (full_residual_row14_query 40)
    complete_dot_14_40 (by decide +kernel)

theorem complete_dot_14_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 41 k) = 984653455396 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 41
    fullFactorRow14 fullFactorRow41 full_factor_row14_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_14_41 :
    IntegerResidualGenerated.H0.EntryIdentity 14 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 41
    1887770547152490 (-8042186176596) 984653455396
    (full_gram_row14_query 41) (full_residual_row14_query 41)
    complete_dot_14_41 (by decide +kernel)

theorem complete_dot_14_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 42 k) = 984650962940 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 42
    fullFactorRow14 fullFactorRow42 full_factor_row14_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_14_42 :
    IntegerResidualGenerated.H0.EntryIdentity 14 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 42
    1887770547152490 (-3263647040940) 984650962940
    (full_gram_row14_query 42) (full_residual_row14_query 42)
    complete_dot_14_42 (by decide +kernel)

theorem complete_dot_14_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535404951815) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 43
    fullFactorRow14 fullFactorRow43 full_factor_row14_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_14_43 :
    IntegerResidualGenerated.H0.EntryIdentity 14 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 43
    (-87300526805747190) (-2896722520185) (-45535404951815)
    (full_gram_row14_query 43) (full_residual_row14_query 43)
    complete_dot_14_43 (by decide +kernel)

theorem complete_dot_14_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 44 k) = (-78723921092180) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 44
    fullFactorRow14 fullFactorRow44 full_factor_row14_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_14_44 :
    IntegerResidualGenerated.H0.EntryIdentity 14 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 44
    (-150929568841545780) 11400302808180 (-78723921092180)
    (full_gram_row14_query 44) (full_residual_row14_query 44)
    complete_dot_14_44 (by decide +kernel)

theorem complete_dot_14_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 45 k) = (-78723921092180) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 45
    fullFactorRow14 fullFactorRow45 full_factor_row14_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_14_45 :
    IntegerResidualGenerated.H0.EntryIdentity 14 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 45
    (-150929568841545780) 11400302808180 (-78723921092180)
    (full_gram_row14_query 45) (full_residual_row14_query 45)
    complete_dot_14_45 (by decide +kernel)

theorem complete_dot_14_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 46 k) = (-78723921092180) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 46
    fullFactorRow14 fullFactorRow46 full_factor_row14_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_14_46 :
    IntegerResidualGenerated.H0.EntryIdentity 14 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 46
    (-150929568841545780) 11400302808180 (-78723921092180)
    (full_gram_row14_query 46) (full_residual_row14_query 46)
    complete_dot_14_46 (by decide +kernel)

theorem complete_dot_14_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683522801401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 47
    fullFactorRow14 fullFactorRow47 full_factor_row14_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_14_47 :
    IntegerResidualGenerated.H0.EntryIdentity 14 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 47
    (-181527332438635040) 12159733758601 (-94683522801401)
    (full_gram_row14_query 47) (full_residual_row14_query 47)
    complete_dot_14_47 (by decide +kernel)

theorem complete_dot_14_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 48 k) = 984639237778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 48
    fullFactorRow14 fullFactorRow48 full_factor_row14_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_14_48 :
    IntegerResidualGenerated.H0.EntryIdentity 14 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 48
    1887770547152490 19215845270622 984639237778
    (full_gram_row14_query 48) (full_residual_row14_query 48)
    complete_dot_14_48 (by decide +kernel)

theorem complete_dot_14_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 49 k) = (-45535408122091) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 49
    fullFactorRow14 fullFactorRow49 full_factor_row14_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_14_49 :
    IntegerResidualGenerated.H0.EntryIdentity 14 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 49
    (-87300526805747190) 3181333797291 (-45535408122091)
    (full_gram_row14_query 49) (full_residual_row14_query 49)
    complete_dot_14_49 (by decide +kernel)

theorem complete_dot_14_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 50 k) = 984644952887 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 50
    fullFactorRow14 fullFactorRow50 full_factor_row14_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_14_50 :
    IntegerResidualGenerated.H0.EntryIdentity 14 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 50
    1887770547152490 8258832580713 984644952887
    (full_gram_row14_query 50) (full_residual_row14_query 50)
    complete_dot_14_50 (by decide +kernel)

theorem complete_dot_14_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 51 k) = 984653455396 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 51
    fullFactorRow14 fullFactorRow51 full_factor_row14_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_14_51 :
    IntegerResidualGenerated.H0.EntryIdentity 14 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 51
    1887770547152490 (-8042186176596) 984653455396
    (full_gram_row14_query 51) (full_residual_row14_query 51)
    complete_dot_14_51 (by decide +kernel)

theorem complete_dot_14_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 52 k) = 984650962940 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 52
    fullFactorRow14 fullFactorRow52 full_factor_row14_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_14_52 :
    IntegerResidualGenerated.H0.EntryIdentity 14 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 52
    1887770547152490 (-3263647040940) 984650962940
    (full_gram_row14_query 52) (full_residual_row14_query 52)
    complete_dot_14_52 (by decide +kernel)

theorem complete_dot_14_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 53 k) = (-45535404951815) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 53
    fullFactorRow14 fullFactorRow53 full_factor_row14_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_14_53 :
    IntegerResidualGenerated.H0.EntryIdentity 14 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 53
    (-87300526805747190) (-2896722520185) (-45535404951815)
    (full_gram_row14_query 53) (full_residual_row14_query 53)
    complete_dot_14_53 (by decide +kernel)

theorem complete_dot_14_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723921092180) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 54
    fullFactorRow14 fullFactorRow54 full_factor_row14_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_14_54 :
    IntegerResidualGenerated.H0.EntryIdentity 14 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 54
    (-150929568841545780) 11400302808180 (-78723921092180)
    (full_gram_row14_query 54) (full_residual_row14_query 54)
    complete_dot_14_54 (by decide +kernel)

theorem complete_dot_14_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723921092180) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 55
    fullFactorRow14 fullFactorRow55 full_factor_row14_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_14_55 :
    IntegerResidualGenerated.H0.EntryIdentity 14 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 55
    (-150929568841545780) 11400302808180 (-78723921092180)
    (full_gram_row14_query 55) (full_residual_row14_query 55)
    complete_dot_14_55 (by decide +kernel)

theorem complete_dot_14_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723921092180) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 56
    fullFactorRow14 fullFactorRow56 full_factor_row14_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_14_56 :
    IntegerResidualGenerated.H0.EntryIdentity 14 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 56
    (-150929568841545780) 11400302808180 (-78723921092180)
    (full_gram_row14_query 56) (full_residual_row14_query 56)
    complete_dot_14_56 (by decide +kernel)

theorem complete_dot_14_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683522801401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 57
    fullFactorRow14 fullFactorRow57 full_factor_row14_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_14_57 :
    IntegerResidualGenerated.H0.EntryIdentity 14 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 57
    (-181527332438635040) 12159733758601 (-94683522801401)
    (full_gram_row14_query 57) (full_residual_row14_query 57)
    complete_dot_14_57 (by decide +kernel)

theorem complete_dot_14_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 58 k) = 984639237778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 58
    fullFactorRow14 fullFactorRow58 full_factor_row14_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_14_58 :
    IntegerResidualGenerated.H0.EntryIdentity 14 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 58
    1887770547152490 19215845270622 984639237778
    (full_gram_row14_query 58) (full_residual_row14_query 58)
    complete_dot_14_58 (by decide +kernel)

theorem complete_dot_14_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 59 k) = (-45535408122091) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 59
    fullFactorRow14 fullFactorRow59 full_factor_row14_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_14_59 :
    IntegerResidualGenerated.H0.EntryIdentity 14 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 59
    (-87300526805747190) 3181333797291 (-45535408122091)
    (full_gram_row14_query 59) (full_residual_row14_query 59)
    complete_dot_14_59 (by decide +kernel)

theorem complete_dot_14_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 60 k) = 984644952887 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 60
    fullFactorRow14 fullFactorRow60 full_factor_row14_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_14_60 :
    IntegerResidualGenerated.H0.EntryIdentity 14 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 60
    1887770547152490 8258832580713 984644952887
    (full_gram_row14_query 60) (full_residual_row14_query 60)
    complete_dot_14_60 (by decide +kernel)

theorem complete_dot_14_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 61 k) = 984653455396 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 61
    fullFactorRow14 fullFactorRow61 full_factor_row14_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_14_61 :
    IntegerResidualGenerated.H0.EntryIdentity 14 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 61
    1887770547152490 (-8042186176596) 984653455396
    (full_gram_row14_query 61) (full_residual_row14_query 61)
    complete_dot_14_61 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_14_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843242404197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 38
    fullFactorRow14 fullFactorRow38 full_factor_row14_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_14_38 :
    IntegerResidualGenerated.K0.EntryIdentity 14 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 38
    172142765725633560 (-32016643027281) 23843242404197
    (full_gram_row14_query 38) (full_residual_row14_query 38)
    complete_dot_14_38 (by decide +kernel)

theorem complete_dot_14_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 39 k) = 17551927520353 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 39
    fullFactorRow14 fullFactorRow39 full_factor_row14_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_14_39 :
    IntegerResidualGenerated.K0.EntryIdentity 14 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 39
    126720950987036340 18577634800131 17551927520353
    (full_gram_row14_query 39) (full_residual_row14_query 39)
    complete_dot_14_39 (by decide +kernel)

theorem complete_dot_14_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843242035705 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 40
    fullFactorRow14 fullFactorRow40 full_factor_row14_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_14_40 :
    IntegerResidualGenerated.K0.EntryIdentity 14 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 40
    172142765725633560 (-29356214434965) 23843242035705
    (full_gram_row14_query 40) (full_residual_row14_query 40)
    complete_dot_14_40 (by decide +kernel)

theorem complete_dot_14_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843240519831 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 41
    fullFactorRow14 fullFactorRow41 full_factor_row14_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_14_41 :
    IntegerResidualGenerated.K0.EntryIdentity 14 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 41
    172142765725633560 (-18411948258363) 23843240519831
    (full_gram_row14_query 41) (full_residual_row14_query 41)
    complete_dot_14_41 (by decide +kernel)

theorem complete_dot_14_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843235074668 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 42
    fullFactorRow14 fullFactorRow42 full_factor_row14_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_14_42 :
    IntegerResidualGenerated.K0.EntryIdentity 14 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 42
    172142765725633560 20900892549636 23843235074668
    (full_gram_row14_query 42) (full_residual_row14_query 42)
    complete_dot_14_42 (by decide +kernel)

theorem complete_dot_14_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 43 k) = 17551927144038 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 43
    fullFactorRow14 fullFactorRow43 full_factor_row14_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_14_43 :
    IntegerResidualGenerated.K0.EntryIdentity 14 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 43
    126720950987036340 21294543676626 17551927144038
    (full_gram_row14_query 43) (full_residual_row14_query 43)
    complete_dot_14_43 (by decide +kernel)

theorem complete_dot_14_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 44 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 44
    fullFactorRow14 fullFactorRow44 full_factor_row14_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_14_44 :
    IntegerResidualGenerated.K0.EntryIdentity 14 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 44
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 44) (full_residual_row14_query 44)
    complete_dot_14_44 (by decide +kernel)

theorem complete_dot_14_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 45 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 45
    fullFactorRow14 fullFactorRow45 full_factor_row14_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_14_45 :
    IntegerResidualGenerated.K0.EntryIdentity 14 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 45
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 45) (full_residual_row14_query 45)
    complete_dot_14_45 (by decide +kernel)

theorem complete_dot_14_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 46 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 46
    fullFactorRow14 fullFactorRow46 full_factor_row14_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_14_46 :
    IntegerResidualGenerated.K0.EntryIdentity 14 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 46
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 46) (full_residual_row14_query 46)
    complete_dot_14_46 (by decide +kernel)

theorem complete_dot_14_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279384129808) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 47
    fullFactorRow14 fullFactorRow47 full_factor_row14_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_14_47 :
    IntegerResidualGenerated.K0.EntryIdentity 14 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 47
    (-637357154710120020) (-40713103726416) (-88279384129808)
    (full_gram_row14_query 47) (full_residual_row14_query 47)
    complete_dot_14_47 (by decide +kernel)

theorem complete_dot_14_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843242404197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 48
    fullFactorRow14 fullFactorRow48 full_factor_row14_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_14_48 :
    IntegerResidualGenerated.K0.EntryIdentity 14 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 48
    172142765725633560 (-32016643027281) 23843242404197
    (full_gram_row14_query 48) (full_residual_row14_query 48)
    complete_dot_14_48 (by decide +kernel)

theorem complete_dot_14_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 49 k) = 17551927520353 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 49
    fullFactorRow14 fullFactorRow49 full_factor_row14_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_14_49 :
    IntegerResidualGenerated.K0.EntryIdentity 14 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 49
    126720950987036340 18577634800131 17551927520353
    (full_gram_row14_query 49) (full_residual_row14_query 49)
    complete_dot_14_49 (by decide +kernel)

theorem complete_dot_14_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843242035705 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 50
    fullFactorRow14 fullFactorRow50 full_factor_row14_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_14_50 :
    IntegerResidualGenerated.K0.EntryIdentity 14 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 50
    172142765725633560 (-29356214434965) 23843242035705
    (full_gram_row14_query 50) (full_residual_row14_query 50)
    complete_dot_14_50 (by decide +kernel)

theorem complete_dot_14_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843240519831 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 51
    fullFactorRow14 fullFactorRow51 full_factor_row14_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_14_51 :
    IntegerResidualGenerated.K0.EntryIdentity 14 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 51
    172142765725633560 (-18411948258363) 23843240519831
    (full_gram_row14_query 51) (full_residual_row14_query 51)
    complete_dot_14_51 (by decide +kernel)

theorem complete_dot_14_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843235074668 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 52
    fullFactorRow14 fullFactorRow52 full_factor_row14_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_14_52 :
    IntegerResidualGenerated.K0.EntryIdentity 14 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 52
    172142765725633560 20900892549636 23843235074668
    (full_gram_row14_query 52) (full_residual_row14_query 52)
    complete_dot_14_52 (by decide +kernel)

theorem complete_dot_14_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 53 k) = 17551927144038 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 53
    fullFactorRow14 fullFactorRow53 full_factor_row14_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_14_53 :
    IntegerResidualGenerated.K0.EntryIdentity 14 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 53
    126720950987036340 21294543676626 17551927144038
    (full_gram_row14_query 53) (full_residual_row14_query 53)
    complete_dot_14_53 (by decide +kernel)

theorem complete_dot_14_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 54 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 54
    fullFactorRow14 fullFactorRow54 full_factor_row14_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_14_54 :
    IntegerResidualGenerated.K0.EntryIdentity 14 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 54
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 54) (full_residual_row14_query 54)
    complete_dot_14_54 (by decide +kernel)

theorem complete_dot_14_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 55 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 55
    fullFactorRow14 fullFactorRow55 full_factor_row14_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_14_55 :
    IntegerResidualGenerated.K0.EntryIdentity 14 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 55
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 55) (full_residual_row14_query 55)
    complete_dot_14_55 (by decide +kernel)

theorem complete_dot_14_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 56 k) = 57589065189446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 56
    fullFactorRow14 fullFactorRow56 full_factor_row14_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_14_56 :
    IntegerResidualGenerated.K0.EntryIdentity 14 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 56
    415779953383582884 (-24566419231758) 57589065189446
    (full_gram_row14_query 56) (full_residual_row14_query 56)
    complete_dot_14_56 (by decide +kernel)

theorem complete_dot_14_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279384129808) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 57
    fullFactorRow14 fullFactorRow57 full_factor_row14_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_14_57 :
    IntegerResidualGenerated.K0.EntryIdentity 14 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 57
    (-637357154710120020) (-40713103726416) (-88279384129808)
    (full_gram_row14_query 57) (full_residual_row14_query 57)
    complete_dot_14_57 (by decide +kernel)

theorem complete_dot_14_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843242404197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 58
    fullFactorRow14 fullFactorRow58 full_factor_row14_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_14_58 :
    IntegerResidualGenerated.K0.EntryIdentity 14 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 58
    172142765725633560 (-32016643027281) 23843242404197
    (full_gram_row14_query 58) (full_residual_row14_query 58)
    complete_dot_14_58 (by decide +kernel)

theorem complete_dot_14_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 59 k) = 17551927520353 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 59
    fullFactorRow14 fullFactorRow59 full_factor_row14_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_14_59 :
    IntegerResidualGenerated.K0.EntryIdentity 14 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 59
    126720950987036340 18577634800131 17551927520353
    (full_gram_row14_query 59) (full_residual_row14_query 59)
    complete_dot_14_59 (by decide +kernel)

theorem complete_dot_14_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843242035705 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 60
    fullFactorRow14 fullFactorRow60 full_factor_row14_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_14_60 :
    IntegerResidualGenerated.K0.EntryIdentity 14 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 60
    172142765725633560 (-29356214434965) 23843242035705
    (full_gram_row14_query 60) (full_residual_row14_query 60)
    complete_dot_14_60 (by decide +kernel)

theorem complete_dot_14_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843240519831 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 61
    fullFactorRow14 fullFactorRow61 full_factor_row14_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_14_61 :
    IntegerResidualGenerated.K0.EntryIdentity 14 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 61
    172142765725633560 (-18411948258363) 23843240519831
    (full_gram_row14_query 61) (full_residual_row14_query 61)
    complete_dot_14_61 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
