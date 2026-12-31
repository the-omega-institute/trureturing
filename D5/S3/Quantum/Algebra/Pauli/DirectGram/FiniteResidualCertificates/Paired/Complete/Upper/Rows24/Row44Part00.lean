/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row44Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row44Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_44_44
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.FactorRow66
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row65
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row66

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_44_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 44 k) = 538254976969367 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 44
    fullFactorRow44 fullFactorRow44 full_factor_row44_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_44_44 :
    IntegerResidualGenerated.H0.EntryIdentity 44 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 44
    1033860157683250755 1917177582603373233 538254976969367
    (full_gram_row44_query 44) (full_residual_row44_query 44)
    complete_dot_44_44 (by decide +kernel)

theorem complete_dot_44_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 45 k) = 345935830826692 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 45
    fullFactorRow44 fullFactorRow45 full_factor_row44_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_44_45 :
    IntegerResidualGenerated.H0.EntryIdentity 44 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 45
    663228514322475860 (-6474288869092) 345935830826692
    (full_gram_row44_query 45) (full_residual_row44_query 45)
    complete_dot_44_45 (by decide +kernel)

theorem complete_dot_44_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 46 k) = 345935817655979 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 46
    fullFactorRow44 fullFactorRow46 full_factor_row44_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_44_46 :
    IntegerResidualGenerated.H0.EntryIdentity 44 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 46
    663228514322475860 18776615265221 345935817655979
    (full_gram_row44_query 46) (full_residual_row44_query 46)
    complete_dot_44_46 (by decide +kernel)

theorem complete_dot_44_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 47 k) = 18031328289348 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 47
    fullFactorRow44 fullFactorRow47 full_factor_row44_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_44_47 :
    IntegerResidualGenerated.H0.EntryIdentity 44 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 47
    34569671460686817 (-9166979457948) 18031328289348
    (full_gram_row44_query 47) (full_residual_row44_query 47)
    complete_dot_44_47 (by decide +kernel)

theorem complete_dot_44_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 48 k) = 984648750632 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 48
    fullFactorRow44 fullFactorRow48 full_factor_row44_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_44_48 :
    IntegerResidualGenerated.H0.EntryIdentity 44 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 48
    1887770547152490 977792068968 984648750632
    (full_gram_row44_query 48) (full_residual_row44_query 48)
    complete_dot_44_48 (by decide +kernel)

theorem complete_dot_44_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 49 k) = 984647075931 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 49
    fullFactorRow44 fullFactorRow49 full_factor_row44_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_44_49 :
    IntegerResidualGenerated.H0.EntryIdentity 44 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 49
    1887770547152490 4188530500869 984647075931
    (full_gram_row44_query 49) (full_residual_row44_query 49)
    complete_dot_44_49 (by decide +kernel)

theorem complete_dot_44_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 50 k) = 984645593315 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 50
    fullFactorRow44 fullFactorRow50 full_factor_row44_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_44_50 :
    IntegerResidualGenerated.H0.EntryIdentity 44 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 50
    1887770547152490 7031003378685 984645593315
    (full_gram_row44_query 50) (full_residual_row44_query 50)
    complete_dot_44_50 (by decide +kernel)

theorem complete_dot_44_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 51 k) = 984655767122 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 51
    fullFactorRow44 fullFactorRow51 full_factor_row44_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_44_51 :
    IntegerResidualGenerated.H0.EntryIdentity 44 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 51
    1887770547152490 (-12474229575522) 984655767122
    (full_gram_row44_query 51) (full_residual_row44_query 51)
    complete_dot_44_51 (by decide +kernel)

theorem complete_dot_44_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 52 k) = 984643134912 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 52
    fullFactorRow44 fullFactorRow52 full_factor_row44_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_44_52 :
    IntegerResidualGenerated.H0.EntryIdentity 44 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 52
    1887770547152490 11744256068688 984643134912
    (full_gram_row44_query 52) (full_residual_row44_query 52)
    complete_dot_44_52 (by decide +kernel)

theorem complete_dot_44_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 53 k) = 984651802810 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 53
    fullFactorRow44 fullFactorRow53 full_factor_row44_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_44_53 :
    IntegerResidualGenerated.H0.EntryIdentity 44 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 53
    1887770547152490 (-4873846644810) 984651802810
    (full_gram_row44_query 53) (full_residual_row44_query 53)
    complete_dot_44_53 (by decide +kernel)

theorem complete_dot_44_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 54 k) = 345935839092986 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 54
    fullFactorRow44 fullFactorRow54 full_factor_row44_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_44_54 :
    IntegerResidualGenerated.H0.EntryIdentity 44 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 54
    663228514322475860 (-22322435992186) 345935839092986
    (full_gram_row44_query 54) (full_residual_row44_query 54)
    complete_dot_44_54 (by decide +kernel)

theorem complete_dot_44_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 55 k) = 164242051613953 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 55
    fullFactorRow44 fullFactorRow55 full_factor_row44_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_44_55 :
    IntegerResidualGenerated.H0.EntryIdentity 44 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 55
    314885014005015168 (-11591307137553) 164242051613953
    (full_gram_row44_query 55) (full_residual_row44_query 55)
    complete_dot_44_55 (by decide +kernel)

theorem complete_dot_44_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 56 k) = 164242038443240 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 56
    fullFactorRow44 fullFactorRow56 full_factor_row44_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_44_56 :
    IntegerResidualGenerated.H0.EntryIdentity 44 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 56
    314885014005015168 13659596996760 164242038443240
    (full_gram_row44_query 56) (full_residual_row44_query 56)
    complete_dot_44_56 (by decide +kernel)

theorem complete_dot_44_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031328289348 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 57
    fullFactorRow44 fullFactorRow57 full_factor_row44_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_44_57 :
    IntegerResidualGenerated.H0.EntryIdentity 44 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 57
    34569671460686817 (-9166979457948) 18031328289348
    (full_gram_row44_query 57) (full_residual_row44_query 57)
    complete_dot_44_57 (by decide +kernel)

theorem complete_dot_44_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 58 k) = 984648750632 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 58
    fullFactorRow44 fullFactorRow58 full_factor_row44_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_44_58 :
    IntegerResidualGenerated.H0.EntryIdentity 44 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 58
    1887770547152490 977792068968 984648750632
    (full_gram_row44_query 58) (full_residual_row44_query 58)
    complete_dot_44_58 (by decide +kernel)

theorem complete_dot_44_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 59 k) = 984647075931 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 59
    fullFactorRow44 fullFactorRow59 full_factor_row44_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_44_59 :
    IntegerResidualGenerated.H0.EntryIdentity 44 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 59
    1887770547152490 4188530500869 984647075931
    (full_gram_row44_query 59) (full_residual_row44_query 59)
    complete_dot_44_59 (by decide +kernel)

theorem complete_dot_44_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 60 k) = 984645593315 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 60
    fullFactorRow44 fullFactorRow60 full_factor_row44_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_44_60 :
    IntegerResidualGenerated.H0.EntryIdentity 44 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 60
    1887770547152490 7031003378685 984645593315
    (full_gram_row44_query 60) (full_residual_row44_query 60)
    complete_dot_44_60 (by decide +kernel)

theorem complete_dot_44_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 61 k) = 984655767122 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 61
    fullFactorRow44 fullFactorRow61 full_factor_row44_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_44_61 :
    IntegerResidualGenerated.H0.EntryIdentity 44 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 61
    1887770547152490 (-12474229575522) 984655767122
    (full_gram_row44_query 61) (full_residual_row44_query 61)
    complete_dot_44_61 (by decide +kernel)

theorem complete_dot_44_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 62 k) = 984643134912 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 62
    fullFactorRow44 fullFactorRow62 full_factor_row44_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_44_62 :
    IntegerResidualGenerated.H0.EntryIdentity 44 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 62
    1887770547152490 11744256068688 984643134912
    (full_gram_row44_query 62) (full_residual_row44_query 62)
    complete_dot_44_62 (by decide +kernel)

theorem complete_dot_44_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 63 k) = 984651802810 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 63
    fullFactorRow44 fullFactorRow63 full_factor_row44_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_44_63 :
    IntegerResidualGenerated.H0.EntryIdentity 44 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 63
    1887770547152490 (-4873846644810) 984651802810
    (full_gram_row44_query 63) (full_residual_row44_query 63)
    complete_dot_44_63 (by decide +kernel)

theorem complete_dot_44_64 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 64 k) = 345935839092986 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 64
    fullFactorRow44 fullFactorRow64 full_factor_row44_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_44_64 :
    IntegerResidualGenerated.H0.EntryIdentity 44 64 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 64
    663228514322475860 (-22322435992186) 345935839092986
    (full_gram_row44_query 64) (full_residual_row44_query 64)
    complete_dot_44_64 (by decide +kernel)

theorem complete_dot_44_65 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 65 k) = 164242051613953 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 65
    fullFactorRow44 factorRow65 full_factor_row44_query factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_44_65 :
    IntegerResidualGenerated.H0.EntryIdentity 44 65 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 65
    314885014005015168 (-11591307137553) 164242051613953
    (full_gram_row44_query 65) (full_residual_row44_query 65)
    complete_dot_44_65 (by decide +kernel)

theorem complete_dot_44_66 :
    (∑ k, IntegerResidualGenerated.H0.cnum 44 k * IntegerResidualGenerated.H0.cnum 66 k) = 164242038443240 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 44 66
    fullFactorRow44 factorRow66 full_factor_row44_query factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_44_66 :
    IntegerResidualGenerated.H0.EntryIdentity 44 66 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 44 66
    314885014005015168 13659596996760 164242038443240
    (full_gram_row44_query 66) (full_residual_row44_query 66)
    complete_dot_44_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_44_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 44 k) = 159745041778114 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 44
    fullFactorRow44 fullFactorRow44 full_factor_row44_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_44_44 :
    IntegerResidualGenerated.K0.EntryIdentity 44 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 44
    1160542665345899385 7219725832399936878 159745041778114
    (full_gram_row44_query 44) (full_residual_row44_query 44)
    complete_dot_44_44 (by decide +kernel)

theorem complete_dot_44_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 45 k) = 90385142095900 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 45
    fullFactorRow44 fullFactorRow45 full_factor_row44_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_44_45 :
    IntegerResidualGenerated.K0.EntryIdentity 44 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 45
    652560175251144105 (-33253998125700) 90385142095900
    (full_gram_row44_query 45) (full_residual_row44_query 45)
    complete_dot_44_45 (by decide +kernel)

theorem complete_dot_44_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 46 k) = 90385141939844 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 46
    fullFactorRow44 fullFactorRow46 full_factor_row44_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_44_46 :
    IntegerResidualGenerated.K0.EntryIdentity 44 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 46
    652560175251144105 (-32127309230412) 90385141939844
    (full_gram_row44_query 46) (full_residual_row44_query 46)
    complete_dot_44_46 (by decide +kernel)

theorem complete_dot_44_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128773500837) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 47
    fullFactorRow44 fullFactorRow47 full_factor_row44_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_44_47 :
    IntegerResidualGenerated.K0.EntryIdentity 44 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 47
    (-470215009082123910) (-48637665459999) (-65128773500837)
    (full_gram_row44_query 47) (full_residual_row44_query 47)
    complete_dot_44_47 (by decide +kernel)

theorem complete_dot_44_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843236998592 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 48
    fullFactorRow44 fullFactorRow48 full_factor_row44_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_44_48 :
    IntegerResidualGenerated.K0.EntryIdentity 44 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 48
    172142765725633560 7010598000384 23843236998592
    (full_gram_row44_query 48) (full_residual_row44_query 48)
    complete_dot_44_48 (by decide +kernel)

theorem complete_dot_44_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843230400182 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 49
    fullFactorRow44 fullFactorRow49 full_factor_row44_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_44_49 :
    IntegerResidualGenerated.K0.EntryIdentity 44 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 49
    172142765725633560 54649620361314 23843230400182
    (full_gram_row44_query 49) (full_residual_row44_query 49)
    complete_dot_44_49 (by decide +kernel)

theorem complete_dot_44_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843235316641 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 50
    fullFactorRow44 fullFactorRow50 full_factor_row44_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_44_50 :
    IntegerResidualGenerated.K0.EntryIdentity 44 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 50
    172142765725633560 19153902417507 23843235316641
    (full_gram_row44_query 50) (full_residual_row44_query 50)
    complete_dot_44_50 (by decide +kernel)

theorem complete_dot_44_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843228562491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 51
    fullFactorRow44 fullFactorRow51 full_factor_row44_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_44_51 :
    IntegerResidualGenerated.K0.EntryIdentity 44 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 51
    172142765725633560 67917332225457 23843228562491
    (full_gram_row44_query 51) (full_residual_row44_query 51)
    complete_dot_44_51 (by decide +kernel)

theorem complete_dot_44_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843238558537 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 52
    fullFactorRow44 fullFactorRow52 full_factor_row44_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_44_52 :
    IntegerResidualGenerated.K0.EntryIdentity 44 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 52
    172142765725633560 (-4251850792101) 23843238558537
    (full_gram_row44_query 52) (full_residual_row44_query 52)
    complete_dot_44_52 (by decide +kernel)

theorem complete_dot_44_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843234681671 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 53
    fullFactorRow44 fullFactorRow53 full_factor_row44_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_44_53 :
    IntegerResidualGenerated.K0.EntryIdentity 44 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 53
    172142765725633560 23738241679317 23843234681671
    (full_gram_row44_query 53) (full_residual_row44_query 53)
    complete_dot_44_53 (by decide +kernel)

theorem complete_dot_44_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 54 k) = 90385131703959 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 54
    fullFactorRow44 fullFactorRow54 full_factor_row44_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_44_54 :
    IntegerResidualGenerated.K0.EntryIdentity 44 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 54
    652560175251144105 41773456923693 90385131703959
    (full_gram_row44_query 54) (full_residual_row44_query 54)
    complete_dot_44_54 (by decide +kernel)

theorem complete_dot_44_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 55 k) = 30028041758643 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 55
    fullFactorRow44 fullFactorRow55 full_factor_row44_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_44_55 :
    IntegerResidualGenerated.K0.EntryIdentity 44 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 55
    216795638824744320 (-6307178928039) 30028041758643
    (full_gram_row44_query 55) (full_residual_row44_query 55)
    complete_dot_44_55 (by decide +kernel)

theorem complete_dot_44_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 56 k) = 30028041602587 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 56
    fullFactorRow44 fullFactorRow56 full_factor_row44_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_44_56 :
    IntegerResidualGenerated.K0.EntryIdentity 44 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 56
    216795638824744320 (-5180490032751) 30028041602587
    (full_gram_row44_query 56) (full_residual_row44_query 56)
    complete_dot_44_56 (by decide +kernel)

theorem complete_dot_44_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128773500837) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 57
    fullFactorRow44 fullFactorRow57 full_factor_row44_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_44_57 :
    IntegerResidualGenerated.K0.EntryIdentity 44 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 57
    (-470215009082123910) (-48637665459999) (-65128773500837)
    (full_gram_row44_query 57) (full_residual_row44_query 57)
    complete_dot_44_57 (by decide +kernel)

theorem complete_dot_44_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 58 k) = 23843236998592 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 58
    fullFactorRow44 fullFactorRow58 full_factor_row44_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_44_58 :
    IntegerResidualGenerated.K0.EntryIdentity 44 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 58
    172142765725633560 7010598000384 23843236998592
    (full_gram_row44_query 58) (full_residual_row44_query 58)
    complete_dot_44_58 (by decide +kernel)

theorem complete_dot_44_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 59 k) = 23843230400182 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 59
    fullFactorRow44 fullFactorRow59 full_factor_row44_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_44_59 :
    IntegerResidualGenerated.K0.EntryIdentity 44 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 59
    172142765725633560 54649620361314 23843230400182
    (full_gram_row44_query 59) (full_residual_row44_query 59)
    complete_dot_44_59 (by decide +kernel)

theorem complete_dot_44_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 60 k) = 23843235316641 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 60
    fullFactorRow44 fullFactorRow60 full_factor_row44_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_44_60 :
    IntegerResidualGenerated.K0.EntryIdentity 44 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 60
    172142765725633560 19153902417507 23843235316641
    (full_gram_row44_query 60) (full_residual_row44_query 60)
    complete_dot_44_60 (by decide +kernel)

theorem complete_dot_44_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843228562491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 61
    fullFactorRow44 fullFactorRow61 full_factor_row44_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_44_61 :
    IntegerResidualGenerated.K0.EntryIdentity 44 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 61
    172142765725633560 67917332225457 23843228562491
    (full_gram_row44_query 61) (full_residual_row44_query 61)
    complete_dot_44_61 (by decide +kernel)

theorem complete_dot_44_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 62 k) = 23843238558537 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 62
    fullFactorRow44 fullFactorRow62 full_factor_row44_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_44_62 :
    IntegerResidualGenerated.K0.EntryIdentity 44 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 62
    172142765725633560 (-4251850792101) 23843238558537
    (full_gram_row44_query 62) (full_residual_row44_query 62)
    complete_dot_44_62 (by decide +kernel)

theorem complete_dot_44_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 63 k) = 23843234681671 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 63
    fullFactorRow44 fullFactorRow63 full_factor_row44_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_44_63 :
    IntegerResidualGenerated.K0.EntryIdentity 44 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 63
    172142765725633560 23738241679317 23843234681671
    (full_gram_row44_query 63) (full_residual_row44_query 63)
    complete_dot_44_63 (by decide +kernel)

theorem complete_dot_44_64 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 64 k) = 90385131703959 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 64
    fullFactorRow44 fullFactorRow64 full_factor_row44_query full_factor_row64_query).trans
    (by decide +kernel)

theorem full_entry_44_64 :
    IntegerResidualGenerated.K0.EntryIdentity 44 64 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 64
    652560175251144105 41773456923693 90385131703959
    (full_gram_row44_query 64) (full_residual_row44_query 64)
    complete_dot_44_64 (by decide +kernel)

theorem complete_dot_44_65 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 65 k) = 30028041758643 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 65
    fullFactorRow44 fullFactorRow65 full_factor_row44_query full_factor_row65_query).trans
    (by decide +kernel)

theorem full_entry_44_65 :
    IntegerResidualGenerated.K0.EntryIdentity 44 65 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 65
    216795638824744320 (-6307178928039) 30028041758643
    (full_gram_row44_query 65) (full_residual_row44_query 65)
    complete_dot_44_65 (by decide +kernel)

theorem complete_dot_44_66 :
    (∑ k, IntegerResidualGenerated.K0.cnum 44 k * IntegerResidualGenerated.K0.cnum 66 k) = 30028041602587 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 44 66
    fullFactorRow44 fullFactorRow66 full_factor_row44_query full_factor_row66_query).trans
    (by decide +kernel)

theorem full_entry_44_66 :
    IntegerResidualGenerated.K0.EntryIdentity 44 66 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 44 66
    216795638824744320 (-5180490032751) 30028041602587
    (full_gram_row44_query 66) (full_residual_row44_query 66)
    complete_dot_44_66 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
