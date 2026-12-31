/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row42Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row42Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_42_42
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row64
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_42_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 42 k) = 538254957486364 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 42
    fullFactorRow42 fullFactorRow42 full_factor_row42_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_42_42 :
    IntegerResidualGenerated.H0.EntryIdentity 42 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 42
    1033860157683250755 1917214935436207836 538254957486364
    (full_gram_row42_query 42) (full_residual_row42_query 42)
    complete_dot_42_42 (by decide +kernel)

theorem complete_dot_42_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 43 k) = 345935838828806 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 43
    fullFactorRow42 fullFactorRow43 full_factor_row42_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_42_43 :
    IntegerResidualGenerated.H0.EntryIdentity 42 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 43
    663228514322475860 (-21815949832006) 345935838828806
    (full_gram_row42_query 43) (full_residual_row42_query 43)
    complete_dot_42_43 (by decide +kernel)

theorem complete_dot_42_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535397287591) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 44
    fullFactorRow42 fullFactorRow44 full_factor_row42_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_42_44 :
    IntegerResidualGenerated.H0.EntryIdentity 42 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 44
    (-87300526805747190) (-17590580437209) (-45535397287591)
    (full_gram_row42_query 44) (full_residual_row42_query 44)
    complete_dot_42_44 (by decide +kernel)

theorem complete_dot_42_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535396007965) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 45
    fullFactorRow42 fullFactorRow45 full_factor_row42_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_42_45 :
    IntegerResidualGenerated.H0.EntryIdentity 42 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 45
    (-87300526805747190) (-20043880684035) (-45535396007965)
    (full_gram_row42_query 45) (full_residual_row42_query 45)
    complete_dot_42_45 (by decide +kernel)

theorem complete_dot_42_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535387089823) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 46
    fullFactorRow42 fullFactorRow46 full_factor_row42_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_42_46 :
    IntegerResidualGenerated.H0.EntryIdentity 42 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 46
    (-87300526805747190) (-37141751444577) (-45535387089823)
    (full_gram_row42_query 46) (full_residual_row42_query 46)
    complete_dot_42_46 (by decide +kernel)

theorem complete_dot_42_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 47 k) = 18031321750399 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 47
    fullFactorRow42 fullFactorRow47 full_factor_row42_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_42_47 :
    IntegerResidualGenerated.H0.EntryIdentity 42 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 47
    34569671460686817 3369500103801 18031321750399
    (full_gram_row42_query 47) (full_residual_row42_query 47)
    complete_dot_42_47 (by decide +kernel)

theorem complete_dot_42_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 48 k) = 984649237214 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 48
    fullFactorRow42 fullFactorRow48 full_factor_row42_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_42_48 :
    IntegerResidualGenerated.H0.EntryIdentity 42 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 48
    1887770547152490 44916571986 984649237214
    (full_gram_row42_query 48) (full_residual_row42_query 48)
    complete_dot_42_48 (by decide +kernel)

theorem complete_dot_42_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 49 k) = 984655513226 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 49
    fullFactorRow42 fullFactorRow49 full_factor_row42_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_42_49 :
    IntegerResidualGenerated.H0.EntryIdentity 42 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 49
    1887770547152490 (-11987459910426) 984655513226
    (full_gram_row42_query 49) (full_residual_row42_query 49)
    complete_dot_42_49 (by decide +kernel)

theorem complete_dot_42_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 50 k) = 984651493328 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 50
    fullFactorRow42 fullFactorRow50 full_factor_row42_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_42_50 :
    IntegerResidualGenerated.H0.EntryIdentity 42 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 50
    1887770547152490 (-4280507444928) 984651493328
    (full_gram_row42_query 50) (full_residual_row42_query 50)
    complete_dot_42_50 (by decide +kernel)

theorem complete_dot_42_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 51 k) = 164242047865493 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 51
    fullFactorRow42 fullFactorRow51 full_factor_row42_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_42_51 :
    IntegerResidualGenerated.H0.EntryIdentity 42 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 51
    314885014005015168 (-4404755877093) 164242047865493
    (full_gram_row42_query 51) (full_residual_row42_query 51)
    complete_dot_42_51 (by decide +kernel)

theorem complete_dot_42_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 52 k) = 345935828117470 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 52
    fullFactorRow42 fullFactorRow52 full_factor_row42_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_42_52 :
    IntegerResidualGenerated.H0.EntryIdentity 42 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 52
    663228514322475860 (-1280165741470) 345935828117470
    (full_gram_row42_query 52) (full_residual_row42_query 52)
    complete_dot_42_52 (by decide +kernel)

theorem complete_dot_42_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 53 k) = 164242052360150 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 53
    fullFactorRow42 fullFactorRow53 full_factor_row42_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_42_53 :
    IntegerResidualGenerated.H0.EntryIdentity 42 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 53
    314885014005015168 (-13021916772150) 164242052360150
    (full_gram_row42_query 53) (full_residual_row42_query 53)
    complete_dot_42_53 (by decide +kernel)

theorem complete_dot_42_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 54 k) = 984650953263 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 54
    fullFactorRow42 fullFactorRow54 full_factor_row42_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_42_54 :
    IntegerResidualGenerated.H0.EntryIdentity 42 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 54
    1887770547152490 (-3245094286863) 984650953263
    (full_gram_row42_query 54) (full_residual_row42_query 54)
    complete_dot_42_54 (by decide +kernel)

theorem complete_dot_42_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 55 k) = 984652232889 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 55
    fullFactorRow42 fullFactorRow55 full_factor_row42_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_42_55 :
    IntegerResidualGenerated.H0.EntryIdentity 42 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 55
    1887770547152490 (-5698394533689) 984652232889
    (full_gram_row42_query 55) (full_residual_row42_query 55)
    complete_dot_42_55 (by decide +kernel)

theorem complete_dot_42_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 56 k) = 984661151031 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 56
    fullFactorRow42 fullFactorRow56 full_factor_row42_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_42_56 :
    IntegerResidualGenerated.H0.EntryIdentity 42 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 56
    1887770547152490 (-22796265294231) 984661151031
    (full_gram_row42_query 56) (full_residual_row42_query 56)
    complete_dot_42_56 (by decide +kernel)

theorem complete_dot_42_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031321750399 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 57
    fullFactorRow42 fullFactorRow57 full_factor_row42_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_42_57 :
    IntegerResidualGenerated.H0.EntryIdentity 42 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 57
    34569671460686817 3369500103801 18031321750399
    (full_gram_row42_query 57) (full_residual_row42_query 57)
    complete_dot_42_57 (by decide +kernel)

theorem complete_dot_42_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 58 k) = 984649237214 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 58
    fullFactorRow42 fullFactorRow58 full_factor_row42_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_42_58 :
    IntegerResidualGenerated.H0.EntryIdentity 42 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 58
    1887770547152490 44916571986 984649237214
    (full_gram_row42_query 58) (full_residual_row42_query 58)
    complete_dot_42_58 (by decide +kernel)

theorem complete_dot_42_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 59 k) = 984655513226 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 59
    fullFactorRow42 fullFactorRow59 full_factor_row42_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_42_59 :
    IntegerResidualGenerated.H0.EntryIdentity 42 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 59
    1887770547152490 (-11987459910426) 984655513226
    (full_gram_row42_query 59) (full_residual_row42_query 59)
    complete_dot_42_59 (by decide +kernel)

theorem complete_dot_42_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 60 k) = 984651493328 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 60
    fullFactorRow42 fullFactorRow60 full_factor_row42_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_42_60 :
    IntegerResidualGenerated.H0.EntryIdentity 42 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 60
    1887770547152490 (-4280507444928) 984651493328
    (full_gram_row42_query 60) (full_residual_row42_query 60)
    complete_dot_42_60 (by decide +kernel)

theorem complete_dot_42_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 61 k) = 164242047865493 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 61
    fullFactorRow42 fullFactorRow61 full_factor_row42_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_42_61 :
    IntegerResidualGenerated.H0.EntryIdentity 42 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 61
    314885014005015168 (-4404755877093) 164242047865493
    (full_gram_row42_query 61) (full_residual_row42_query 61)
    complete_dot_42_61 (by decide +kernel)

theorem complete_dot_42_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 62 k) = 345935828117470 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 62
    fullFactorRow42 fullFactorRow62 full_factor_row42_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_42_62 :
    IntegerResidualGenerated.H0.EntryIdentity 42 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 62
    663228514322475860 (-1280165741470) 345935828117470
    (full_gram_row42_query 62) (full_residual_row42_query 62)
    complete_dot_42_62 (by decide +kernel)

theorem complete_dot_42_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 63 k) = 164242052360150 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 63
    fullFactorRow42 fullFactorRow63 full_factor_row42_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_42_63 :
    IntegerResidualGenerated.H0.EntryIdentity 42 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 63
    314885014005015168 (-13021916772150) 164242052360150
    (full_gram_row42_query 63) (full_residual_row42_query 63)
    complete_dot_42_63 (by decide +kernel)

theorem complete_dot_42_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 64 k) = 984650953263 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 64
    fullFactorRow42 fullFactorRow64 full_factor_row42_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_42_64 :
    IntegerResidualGenerated.H0.EntryIdentity 42 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 64
    1887770547152490 (-3245094286863) 984650953263
    (full_gram_row42_query 64) (full_residual_row42_query 64)
    complete_dot_42_64 (by decide +kernel)

theorem complete_dot_42_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 42 k * IntegerResidualGenerated.H0.cnum 65 k) = 984652232889 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 42 65
    fullFactorRow42 factorRow65 full_factor_row42_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_42_65 :
    IntegerResidualGenerated.H0.EntryIdentity 42 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 42 65
    1887770547152490 (-5698394533689) 984652232889
    (full_gram_row42_query 65) (full_residual_row42_query 65)
    complete_dot_42_65 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_42_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 42 k) = 159745037216694 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 42
    fullFactorRow42 fullFactorRow42 full_factor_row42_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_42_42 :
    IntegerResidualGenerated.K0.EntryIdentity 42 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 42
    1160542665345899385 7219758764816894538 159745037216694
    (full_gram_row42_query 42) (full_residual_row42_query 42)
    complete_dot_42_42 (by decide +kernel)

theorem complete_dot_42_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 43 k) = 90385144142386 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 43
    fullFactorRow42 fullFactorRow43 full_factor_row42_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_42_43 :
    IntegerResidualGenerated.K0.EntryIdentity 42 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 43
    652560175251144105 (-48029162493378) 90385144142386
    (full_gram_row42_query 43) (full_residual_row42_query 43)
    complete_dot_42_43 (by decide +kernel)

theorem complete_dot_42_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551931222407 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 44
    fullFactorRow42 fullFactorRow44 full_factor_row42_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_42_44 :
    IntegerResidualGenerated.K0.EntryIdentity 42 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 44
    126720950987036340 (-8150354713611) 17551931222407
    (full_gram_row42_query 44) (full_residual_row42_query 44)
    complete_dot_42_44 (by decide +kernel)

theorem complete_dot_42_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551931862799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 45
    fullFactorRow42 fullFactorRow45 full_factor_row42_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_42_45 :
    IntegerResidualGenerated.K0.EntryIdentity 42 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 45
    126720950987036340 (-12773839584627) 17551931862799
    (full_gram_row42_query 45) (full_residual_row42_query 45)
    complete_dot_42_45 (by decide +kernel)

theorem complete_dot_42_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551926803658 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 46
    fullFactorRow42 fullFactorRow46 full_factor_row42_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_42_46 :
    IntegerResidualGenerated.K0.EntryIdentity 42 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 46
    126720950987036340 23752010010366 17551926803658
    (full_gram_row42_query 46) (full_residual_row42_query 46)
    complete_dot_42_46 (by decide +kernel)

theorem complete_dot_42_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128779224886) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 47
    fullFactorRow42 fullFactorRow47 full_factor_row42_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_42_47 :
    IntegerResidualGenerated.K0.EntryIdentity 42 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 47
    (-470215009082123910) (-7311331039122) (-65128779224886)
    (full_gram_row42_query 47) (full_residual_row42_query 47)
    complete_dot_42_47 (by decide +kernel)

theorem complete_dot_42_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843238534696 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 48
    fullFactorRow42 fullFactorRow48 full_factor_row42_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_42_48 :
    IntegerResidualGenerated.K0.EntryIdentity 42 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 48
    172142765725633560 (-4079724184008) 23843238534696
    (full_gram_row42_query 48) (full_residual_row42_query 48)
    complete_dot_42_48 (by decide +kernel)

theorem complete_dot_42_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843240844153 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 49
    fullFactorRow42 fullFactorRow49 full_factor_row42_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_42_49 :
    IntegerResidualGenerated.K0.EntryIdentity 42 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 49
    172142765725633560 (-20753479477269) 23843240844153
    (full_gram_row42_query 49) (full_residual_row42_query 49)
    complete_dot_42_49 (by decide +kernel)

theorem complete_dot_42_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843242422701 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 50
    fullFactorRow42 fullFactorRow50 full_factor_row42_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_42_50 :
    IntegerResidualGenerated.K0.EntryIdentity 42 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 50
    172142765725633560 (-32150237706873) 23843242422701
    (full_gram_row42_query 50) (full_residual_row42_query 50)
    complete_dot_42_50 (by decide +kernel)

theorem complete_dot_42_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 51 k) = 30028043716478 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 51
    fullFactorRow42 fullFactorRow51 full_factor_row42_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_42_51 :
    IntegerResidualGenerated.K0.EntryIdentity 42 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 51
    216795638824744320 (-20442303199494) 30028043716478
    (full_gram_row42_query 51) (full_residual_row42_query 51)
    complete_dot_42_51 (by decide +kernel)

theorem complete_dot_42_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 52 k) = 90385130493446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 52
    fullFactorRow42 fullFactorRow52 full_factor_row42_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_42_52 :
    IntegerResidualGenerated.K0.EntryIdentity 42 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 52
    652560175251144105 50513085997242 90385130493446
    (full_gram_row42_query 52) (full_residual_row42_query 52)
    complete_dot_42_52 (by decide +kernel)

theorem complete_dot_42_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 53 k) = 30028044184233 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 53
    fullFactorRow42 fullFactorRow53 full_factor_row42_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_42_53 :
    IntegerResidualGenerated.K0.EntryIdentity 42 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 53
    216795638824744320 (-23819388119109) 30028044184233
    (full_gram_row42_query 53) (full_residual_row42_query 53)
    complete_dot_42_53 (by decide +kernel)

theorem complete_dot_42_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843238816786 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 54
    fullFactorRow42 fullFactorRow54 full_factor_row42_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_42_54 :
    IntegerResidualGenerated.K0.EntryIdentity 42 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 54
    172142765725633560 (-6116349949578) 23843238816786
    (full_gram_row42_query 54) (full_residual_row42_query 54)
    complete_dot_42_54 (by decide +kernel)

theorem complete_dot_42_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843239457178 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 55
    fullFactorRow42 fullFactorRow55 full_factor_row42_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_42_55 :
    IntegerResidualGenerated.K0.EntryIdentity 42 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 55
    172142765725633560 (-10739834820594) 23843239457178
    (full_gram_row42_query 55) (full_residual_row42_query 55)
    complete_dot_42_55 (by decide +kernel)

theorem complete_dot_42_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843234398037 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 56
    fullFactorRow42 fullFactorRow56 full_factor_row42_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_42_56 :
    IntegerResidualGenerated.K0.EntryIdentity 42 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 56
    172142765725633560 25786014774399 23843234398037
    (full_gram_row42_query 56) (full_residual_row42_query 56)
    complete_dot_42_56 (by decide +kernel)

theorem complete_dot_42_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128779224886) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 57
    fullFactorRow42 fullFactorRow57 full_factor_row42_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_42_57 :
    IntegerResidualGenerated.K0.EntryIdentity 42 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 57
    (-470215009082123910) (-7311331039122) (-65128779224886)
    (full_gram_row42_query 57) (full_residual_row42_query 57)
    complete_dot_42_57 (by decide +kernel)

theorem complete_dot_42_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843238534696 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 58
    fullFactorRow42 fullFactorRow58 full_factor_row42_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_42_58 :
    IntegerResidualGenerated.K0.EntryIdentity 42 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 58
    172142765725633560 (-4079724184008) 23843238534696
    (full_gram_row42_query 58) (full_residual_row42_query 58)
    complete_dot_42_58 (by decide +kernel)

theorem complete_dot_42_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843240844153 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 59
    fullFactorRow42 fullFactorRow59 full_factor_row42_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_42_59 :
    IntegerResidualGenerated.K0.EntryIdentity 42 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 59
    172142765725633560 (-20753479477269) 23843240844153
    (full_gram_row42_query 59) (full_residual_row42_query 59)
    complete_dot_42_59 (by decide +kernel)

theorem complete_dot_42_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843242422701 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 60
    fullFactorRow42 fullFactorRow60 full_factor_row42_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_42_60 :
    IntegerResidualGenerated.K0.EntryIdentity 42 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 60
    172142765725633560 (-32150237706873) 23843242422701
    (full_gram_row42_query 60) (full_residual_row42_query 60)
    complete_dot_42_60 (by decide +kernel)

theorem complete_dot_42_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 61 k) = 30028043716478 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 61
    fullFactorRow42 fullFactorRow61 full_factor_row42_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_42_61 :
    IntegerResidualGenerated.K0.EntryIdentity 42 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 61
    216795638824744320 (-20442303199494) 30028043716478
    (full_gram_row42_query 61) (full_residual_row42_query 61)
    complete_dot_42_61 (by decide +kernel)

theorem complete_dot_42_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 62 k) = 90385130493446 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 62
    fullFactorRow42 fullFactorRow62 full_factor_row42_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_42_62 :
    IntegerResidualGenerated.K0.EntryIdentity 42 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 62
    652560175251144105 50513085997242 90385130493446
    (full_gram_row42_query 62) (full_residual_row42_query 62)
    complete_dot_42_62 (by decide +kernel)

theorem complete_dot_42_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 63 k) = 30028044184233 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 63
    fullFactorRow42 fullFactorRow63 full_factor_row42_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_42_63 :
    IntegerResidualGenerated.K0.EntryIdentity 42 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 63
    216795638824744320 (-23819388119109) 30028044184233
    (full_gram_row42_query 63) (full_residual_row42_query 63)
    complete_dot_42_63 (by decide +kernel)

theorem complete_dot_42_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843238816786 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 64
    fullFactorRow42 fullFactorRow64 full_factor_row42_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_42_64 :
    IntegerResidualGenerated.K0.EntryIdentity 42 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 64
    172142765725633560 (-6116349949578) 23843238816786
    (full_gram_row42_query 64) (full_residual_row42_query 64)
    complete_dot_42_64 (by decide +kernel)

theorem complete_dot_42_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 42 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843239457178 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 42 65
    fullFactorRow42 fullFactorRow65 full_factor_row42_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_42_65 :
    IntegerResidualGenerated.K0.EntryIdentity 42 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 42 65
    172142765725633560 (-10739834820594) 23843239457178
    (full_gram_row42_query 65) (full_residual_row42_query 65)
    complete_dot_42_65 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
