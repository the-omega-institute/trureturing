/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row43Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row43Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_43_43
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_43_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 43 k) = 538254963595894 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 43
    fullFactorRow43 fullFactorRow43 full_factor_row43_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_43_43 :
    IntegerResidualGenerated.H0.EntryIdentity 43 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 43
    1033860157683250755 1917203222239182306 538254963595894
    (full_gram_row43_query 43) (full_residual_row43_query 43)
    complete_dot_43_43 (by decide +kernel)

theorem complete_dot_43_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535394216166) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 44
    fullFactorRow43 fullFactorRow44 full_factor_row43_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_43_44 :
    IntegerResidualGenerated.H0.EntryIdentity 43 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 44
    (-87300526805747190) (-23479119518634) (-45535394216166)
    (full_gram_row43_query 44) (full_residual_row43_query 44)
    complete_dot_43_44 (by decide +kernel)

theorem complete_dot_43_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535398548445) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 45
    fullFactorRow43 fullFactorRow45 full_factor_row43_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_43_45 :
    IntegerResidualGenerated.H0.EntryIdentity 43 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 45
    (-87300526805747190) (-15173269887555) (-45535398548445)
    (full_gram_row43_query 45) (full_residual_row43_query 45)
    complete_dot_43_45 (by decide +kernel)

theorem complete_dot_43_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535388427506) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 46
    fullFactorRow43 fullFactorRow46 full_factor_row43_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_43_46 :
    IntegerResidualGenerated.H0.EntryIdentity 43 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 46
    (-87300526805747190) (-34577144259294) (-45535388427506)
    (full_gram_row43_query 46) (full_residual_row43_query 46)
    complete_dot_43_46 (by decide +kernel)

theorem complete_dot_43_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 47 k) = 18031316261576 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 47
    fullFactorRow43 fullFactorRow47 full_factor_row43_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_43_47 :
    IntegerResidualGenerated.H0.EntryIdentity 43 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 47
    34569671460686817 13892677048224 18031316261576
    (full_gram_row43_query 47) (full_residual_row43_query 47)
    complete_dot_43_47 (by decide +kernel)

theorem complete_dot_43_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 48 k) = 984647789279 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 48
    fullFactorRow43 fullFactorRow48 full_factor_row43_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_43_48 :
    IntegerResidualGenerated.H0.EntryIdentity 43 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 48
    1887770547152490 2820899001921 984647789279
    (full_gram_row43_query 48) (full_residual_row43_query 48)
    complete_dot_43_48 (by decide +kernel)

theorem complete_dot_43_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 49 k) = 984654670763 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 49
    fullFactorRow43 fullFactorRow49 full_factor_row43_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_43_49 :
    IntegerResidualGenerated.H0.EntryIdentity 43 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 49
    1887770547152490 (-10372289004363) 984654670763
    (full_gram_row43_query 49) (full_residual_row43_query 49)
    complete_dot_43_49 (by decide +kernel)

theorem complete_dot_43_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 50 k) = 984651257652 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 50
    fullFactorRow43 fullFactorRow50 full_factor_row43_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_43_50 :
    IntegerResidualGenerated.H0.EntryIdentity 43 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 50
    1887770547152490 (-3828669182052) 984651257652
    (full_gram_row43_query 50) (full_residual_row43_query 50)
    complete_dot_43_50 (by decide +kernel)

theorem complete_dot_43_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 51 k) = 164242043937152 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 51
    fullFactorRow43 fullFactorRow51 full_factor_row43_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_43_51 :
    IntegerResidualGenerated.H0.EntryIdentity 43 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 51
    314885014005015168 3126663416448 164242043937152
    (full_gram_row43_query 51) (full_residual_row43_query 51)
    complete_dot_43_51 (by decide +kernel)

theorem complete_dot_43_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 52 k) = 164242057405276 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 52
    fullFactorRow43 fullFactorRow52 full_factor_row43_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_43_52 :
    IntegerResidualGenerated.H0.EntryIdentity 43 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 52
    314885014005015168 (-22694437384476) 164242057405276
    (full_gram_row43_query 52) (full_residual_row43_query 52)
    complete_dot_43_52 (by decide +kernel)

theorem complete_dot_43_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 53 k) = 345935824529806 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 53
    fullFactorRow43 fullFactorRow53 full_factor_row43_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_43_53 :
    IntegerResidualGenerated.H0.EntryIdentity 43 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 53
    663228514322475860 5598107266994 345935824529806
    (full_gram_row43_query 53) (full_residual_row43_query 53)
    complete_dot_43_53 (by decide +kernel)

theorem complete_dot_43_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 54 k) = 984660624708 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 54
    fullFactorRow43 fullFactorRow54 full_factor_row43_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_43_54 :
    IntegerResidualGenerated.H0.EntryIdentity 43 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 54
    1887770547152490 (-21787198312308) 984660624708
    (full_gram_row43_query 54) (full_residual_row43_query 54)
    complete_dot_43_54 (by decide +kernel)

theorem complete_dot_43_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 55 k) = 984656292429 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 55
    fullFactorRow43 fullFactorRow55 full_factor_row43_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_43_55 :
    IntegerResidualGenerated.H0.EntryIdentity 43 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 55
    1887770547152490 (-13481348681229) 984656292429
    (full_gram_row43_query 55) (full_residual_row43_query 55)
    complete_dot_43_55 (by decide +kernel)

theorem complete_dot_43_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 56 k) = 984666413368 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 56
    fullFactorRow43 fullFactorRow56 full_factor_row43_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_43_56 :
    IntegerResidualGenerated.H0.EntryIdentity 43 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 56
    1887770547152490 (-32885223052968) 984666413368
    (full_gram_row43_query 56) (full_residual_row43_query 56)
    complete_dot_43_56 (by decide +kernel)

theorem complete_dot_43_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031316261576 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 57
    fullFactorRow43 fullFactorRow57 full_factor_row43_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_43_57 :
    IntegerResidualGenerated.H0.EntryIdentity 43 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 57
    34569671460686817 13892677048224 18031316261576
    (full_gram_row43_query 57) (full_residual_row43_query 57)
    complete_dot_43_57 (by decide +kernel)

theorem complete_dot_43_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 58 k) = 984647789279 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 58
    fullFactorRow43 fullFactorRow58 full_factor_row43_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_43_58 :
    IntegerResidualGenerated.H0.EntryIdentity 43 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 58
    1887770547152490 2820899001921 984647789279
    (full_gram_row43_query 58) (full_residual_row43_query 58)
    complete_dot_43_58 (by decide +kernel)

theorem complete_dot_43_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 59 k) = 984654670763 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 59
    fullFactorRow43 fullFactorRow59 full_factor_row43_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_43_59 :
    IntegerResidualGenerated.H0.EntryIdentity 43 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 59
    1887770547152490 (-10372289004363) 984654670763
    (full_gram_row43_query 59) (full_residual_row43_query 59)
    complete_dot_43_59 (by decide +kernel)

theorem complete_dot_43_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 60 k) = 984651257652 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 60
    fullFactorRow43 fullFactorRow60 full_factor_row43_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_43_60 :
    IntegerResidualGenerated.H0.EntryIdentity 43 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 60
    1887770547152490 (-3828669182052) 984651257652
    (full_gram_row43_query 60) (full_residual_row43_query 60)
    complete_dot_43_60 (by decide +kernel)

theorem complete_dot_43_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 61 k) = 164242043937152 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 61
    fullFactorRow43 fullFactorRow61 full_factor_row43_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_43_61 :
    IntegerResidualGenerated.H0.EntryIdentity 43 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 61
    314885014005015168 3126663416448 164242043937152
    (full_gram_row43_query 61) (full_residual_row43_query 61)
    complete_dot_43_61 (by decide +kernel)

theorem complete_dot_43_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 62 k) = 164242057405276 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 62
    fullFactorRow43 fullFactorRow62 full_factor_row43_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_43_62 :
    IntegerResidualGenerated.H0.EntryIdentity 43 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 62
    314885014005015168 (-22694437384476) 164242057405276
    (full_gram_row43_query 62) (full_residual_row43_query 62)
    complete_dot_43_62 (by decide +kernel)

theorem complete_dot_43_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 63 k) = 345935824529806 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 63
    fullFactorRow43 fullFactorRow63 full_factor_row43_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_43_63 :
    IntegerResidualGenerated.H0.EntryIdentity 43 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 63
    663228514322475860 5598107266994 345935824529806
    (full_gram_row43_query 63) (full_residual_row43_query 63)
    complete_dot_43_63 (by decide +kernel)

theorem complete_dot_43_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 64 k) = 984660624708 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 64
    fullFactorRow43 fullFactorRow64 full_factor_row43_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_43_64 :
    IntegerResidualGenerated.H0.EntryIdentity 43 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 64
    1887770547152490 (-21787198312308) 984660624708
    (full_gram_row43_query 64) (full_residual_row43_query 64)
    complete_dot_43_64 (by decide +kernel)

theorem complete_dot_43_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 65 k) = 984656292429 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 65
    fullFactorRow43 factorRow65 full_factor_row43_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_43_65 :
    IntegerResidualGenerated.H0.EntryIdentity 43 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 65
    1887770547152490 (-13481348681229) 984656292429
    (full_gram_row43_query 65) (full_residual_row43_query 65)
    complete_dot_43_65 (by decide +kernel)

theorem complete_dot_43_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 43 k * IntegerResidualGenerated.H0.cnum 66 k) = 984666413368 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 43 66
    fullFactorRow43 factorRow66 full_factor_row43_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_43_66 :
    IntegerResidualGenerated.H0.EntryIdentity 43 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 43 66
    1887770547152490 (-32885223052968) 984666413368
    (full_gram_row43_query 66) (full_residual_row43_query 66)
    complete_dot_43_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_43_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 43 k) = 159745046961435 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 43
    fullFactorRow43 fullFactorRow43 full_factor_row43_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_43_43 :
    IntegerResidualGenerated.K0.EntryIdentity 43 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 43
    1160542665345899385 7219688409998930745 159745046961435
    (full_gram_row43_query 43) (full_residual_row43_query 43)
    complete_dot_43_43 (by decide +kernel)

theorem complete_dot_43_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551929023264 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 44
    fullFactorRow43 fullFactorRow44 full_factor_row43_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_43_44 :
    IntegerResidualGenerated.K0.EntryIdentity 43 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 44
    126720950987036340 7726958540928 17551929023264
    (full_gram_row43_query 44) (full_residual_row43_query 44)
    complete_dot_43_44 (by decide +kernel)

theorem complete_dot_43_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551931003692 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 45
    fullFactorRow43 fullFactorRow45 full_factor_row43_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_43_45 :
    IntegerResidualGenerated.K0.EntryIdentity 43 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 45
    126720950987036340 (-6571282061916) 17551931003692
    (full_gram_row43_query 45) (full_residual_row43_query 45)
    complete_dot_43_45 (by decide +kernel)

theorem complete_dot_43_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551926417136 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 46
    fullFactorRow43 fullFactorRow46 full_factor_row43_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_43_46 :
    IntegerResidualGenerated.K0.EntryIdentity 43 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 46
    126720950987036340 26542611109872 17551926417136
    (full_gram_row43_query 46) (full_residual_row43_query 46)
    complete_dot_43_46 (by decide +kernel)

theorem complete_dot_43_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128777502067) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 47
    fullFactorRow43 fullFactorRow47 full_factor_row43_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_43_47 :
    IntegerResidualGenerated.K0.EntryIdentity 43 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 47
    (-470215009082123910) (-19749693139209) (-65128777502067)
    (full_gram_row43_query 47) (full_residual_row43_query 47)
    complete_dot_43_47 (by decide +kernel)

theorem complete_dot_43_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843239510761 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 48
    fullFactorRow43 fullFactorRow48 full_factor_row43_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_43_48 :
    IntegerResidualGenerated.K0.EntryIdentity 43 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 48
    172142765725633560 (-11126691917253) 23843239510761
    (full_gram_row43_query 48) (full_residual_row43_query 48)
    complete_dot_43_48 (by decide +kernel)

theorem complete_dot_43_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843239897123 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 49
    fullFactorRow43 fullFactorRow49 full_factor_row43_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_43_49 :
    IntegerResidualGenerated.K0.EntryIdentity 43 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 49
    172142765725633560 (-13916137853079) 23843239897123
    (full_gram_row43_query 49) (full_residual_row43_query 49)
    complete_dot_43_49 (by decide +kernel)

theorem complete_dot_43_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843241790035 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 50
    fullFactorRow43 fullFactorRow50 full_factor_row43_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_43_50 :
    IntegerResidualGenerated.K0.EntryIdentity 43 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 50
    172142765725633560 (-27582532802055) 23843241790035
    (full_gram_row43_query 50) (full_residual_row43_query 50)
    complete_dot_43_50 (by decide +kernel)

theorem complete_dot_43_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 51 k) = 30028047969222 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 51
    fullFactorRow43 fullFactorRow51 full_factor_row43_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_43_51 :
    IntegerResidualGenerated.K0.EntryIdentity 43 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 51
    216795638824744320 (-51146149506606) 30028047969222
    (full_gram_row43_query 51) (full_residual_row43_query 51)
    complete_dot_43_51 (by decide +kernel)

theorem complete_dot_43_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 52 k) = 30028041754158 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 52
    fullFactorRow43 fullFactorRow52 full_factor_row43_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_43_52 :
    IntegerResidualGenerated.K0.EntryIdentity 43 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 52
    216795638824744320 (-6274798246134) 30028041754158
    (full_gram_row43_query 52) (full_residual_row43_query 52)
    complete_dot_43_52 (by decide +kernel)

theorem complete_dot_43_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 53 k) = 90385143640334 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 53
    fullFactorRow43 fullFactorRow53 full_factor_row43_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_43_53 :
    IntegerResidualGenerated.K0.EntryIdentity 43 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 53
    652560175251144105 (-44404461019182) 90385143640334
    (full_gram_row43_query 53) (full_residual_row43_query 53)
    complete_dot_43_53 (by decide +kernel)

theorem complete_dot_43_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843238067853 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 54
    fullFactorRow43 fullFactorRow54 full_factor_row43_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_43_54 :
    IntegerResidualGenerated.K0.EntryIdentity 43 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 54
    172142765725633560 (-709223697369) 23843238067853
    (full_gram_row43_query 54) (full_residual_row43_query 54)
    complete_dot_43_54 (by decide +kernel)

theorem complete_dot_43_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843240048281 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 55
    fullFactorRow43 fullFactorRow55 full_factor_row43_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_43_55 :
    IntegerResidualGenerated.K0.EntryIdentity 43 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 55
    172142765725633560 (-15007464300213) 23843240048281
    (full_gram_row43_query 55) (full_residual_row43_query 55)
    complete_dot_43_55 (by decide +kernel)

theorem complete_dot_43_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843235461725 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 56
    fullFactorRow43 fullFactorRow56 full_factor_row43_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_43_56 :
    IntegerResidualGenerated.K0.EntryIdentity 43 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 56
    172142765725633560 18106428871575 23843235461725
    (full_gram_row43_query 56) (full_residual_row43_query 56)
    complete_dot_43_56 (by decide +kernel)

theorem complete_dot_43_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128777502067) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 57
    fullFactorRow43 fullFactorRow57 full_factor_row43_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_43_57 :
    IntegerResidualGenerated.K0.EntryIdentity 43 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 57
    (-470215009082123910) (-19749693139209) (-65128777502067)
    (full_gram_row43_query 57) (full_residual_row43_query 57)
    complete_dot_43_57 (by decide +kernel)

theorem complete_dot_43_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843239510761 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 58
    fullFactorRow43 fullFactorRow58 full_factor_row43_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_43_58 :
    IntegerResidualGenerated.K0.EntryIdentity 43 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 58
    172142765725633560 (-11126691917253) 23843239510761
    (full_gram_row43_query 58) (full_residual_row43_query 58)
    complete_dot_43_58 (by decide +kernel)

theorem complete_dot_43_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843239897123 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 59
    fullFactorRow43 fullFactorRow59 full_factor_row43_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_43_59 :
    IntegerResidualGenerated.K0.EntryIdentity 43 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 59
    172142765725633560 (-13916137853079) 23843239897123
    (full_gram_row43_query 59) (full_residual_row43_query 59)
    complete_dot_43_59 (by decide +kernel)

theorem complete_dot_43_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843241790035 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 60
    fullFactorRow43 fullFactorRow60 full_factor_row43_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_43_60 :
    IntegerResidualGenerated.K0.EntryIdentity 43 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 60
    172142765725633560 (-27582532802055) 23843241790035
    (full_gram_row43_query 60) (full_residual_row43_query 60)
    complete_dot_43_60 (by decide +kernel)

theorem complete_dot_43_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 61 k) = 30028047969222 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 61
    fullFactorRow43 fullFactorRow61 full_factor_row43_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_43_61 :
    IntegerResidualGenerated.K0.EntryIdentity 43 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 61
    216795638824744320 (-51146149506606) 30028047969222
    (full_gram_row43_query 61) (full_residual_row43_query 61)
    complete_dot_43_61 (by decide +kernel)

theorem complete_dot_43_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 62 k) = 30028041754158 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 62
    fullFactorRow43 fullFactorRow62 full_factor_row43_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_43_62 :
    IntegerResidualGenerated.K0.EntryIdentity 43 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 62
    216795638824744320 (-6274798246134) 30028041754158
    (full_gram_row43_query 62) (full_residual_row43_query 62)
    complete_dot_43_62 (by decide +kernel)

theorem complete_dot_43_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 63 k) = 90385143640334 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 63
    fullFactorRow43 fullFactorRow63 full_factor_row43_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_43_63 :
    IntegerResidualGenerated.K0.EntryIdentity 43 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 63
    652560175251144105 (-44404461019182) 90385143640334
    (full_gram_row43_query 63) (full_residual_row43_query 63)
    complete_dot_43_63 (by decide +kernel)

theorem complete_dot_43_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 64 k) = 23843238067853 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 64
    fullFactorRow43 fullFactorRow64 full_factor_row43_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_43_64 :
    IntegerResidualGenerated.K0.EntryIdentity 43 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 64
    172142765725633560 (-709223697369) 23843238067853
    (full_gram_row43_query 64) (full_residual_row43_query 64)
    complete_dot_43_64 (by decide +kernel)

theorem complete_dot_43_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 65 k) = 23843240048281 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 65
    fullFactorRow43 fullFactorRow65 full_factor_row43_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_43_65 :
    IntegerResidualGenerated.K0.EntryIdentity 43 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 65
    172142765725633560 (-15007464300213) 23843240048281
    (full_gram_row43_query 65) (full_residual_row43_query 65)
    complete_dot_43_65 (by decide +kernel)

theorem complete_dot_43_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 43 k * IntegerResidualGenerated.K0.cnum 66 k) = 23843235461725 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 43 66
    fullFactorRow43 fullFactorRow66 full_factor_row43_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_43_66 :
    IntegerResidualGenerated.K0.EntryIdentity 43 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 43 66
    172142765725633560 18106428871575 23843235461725
    (full_gram_row43_query 66) (full_residual_row43_query 66)
    complete_dot_43_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
