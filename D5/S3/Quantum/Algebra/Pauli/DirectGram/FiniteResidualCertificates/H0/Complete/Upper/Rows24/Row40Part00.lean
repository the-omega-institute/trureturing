/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row40Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_40_40 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row40Part00.full_entry_40_40
   digest: Exact full_entry_40_40 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row52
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_40_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 40 k) = 538254956559008 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 40
    fullFactorRow40 fullFactorRow40 full_factor_row40_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_40_40 :
    IntegerResidualGenerated.H0.EntryIdentity 40 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 40
    1033860157683250755 1917216713364058392 538254956559008
    (full_gram_row40_query 40) (full_residual_row40_query 40)
    complete_dot_40_40 (by decide +kernel)

theorem complete_dot_40_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535413448920) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 41
    fullFactorRow40 fullFactorRow41 full_factor_row40_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_40_41 :
    IntegerResidualGenerated.H0.EntryIdentity 40 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 41
    (-87300526805747190) 13393935682920 (-45535413448920)
    (full_gram_row40_query 41) (full_residual_row40_query 41)
    complete_dot_40_41 (by decide +kernel)

theorem complete_dot_40_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535407339884) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 42
    fullFactorRow40 fullFactorRow42 full_factor_row40_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_40_42 :
    IntegerResidualGenerated.H0.EntryIdentity 40 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 42
    (-87300526805747190) 1681685754684 (-45535407339884)
    (full_gram_row40_query 42) (full_residual_row40_query 42)
    complete_dot_40_42 (by decide +kernel)

theorem complete_dot_40_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535409163412) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 43
    fullFactorRow40 fullFactorRow43 full_factor_row40_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_40_43 :
    IntegerResidualGenerated.H0.EntryIdentity 40 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 43
    (-87300526805747190) 5177755459812 (-45535409163412)
    (full_gram_row40_query 43) (full_residual_row40_query 43)
    complete_dot_40_43 (by decide +kernel)

theorem complete_dot_40_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535411030122) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 44
    fullFactorRow40 fullFactorRow44 full_factor_row40_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_40_44 :
    IntegerResidualGenerated.H0.EntryIdentity 40 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 44
    (-87300526805747190) 8756613738522 (-45535411030122)
    (full_gram_row40_query 44) (full_residual_row40_query 44)
    complete_dot_40_44 (by decide +kernel)

theorem complete_dot_40_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535404656571) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 45
    fullFactorRow40 fullFactorRow45 full_factor_row40_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_40_45 :
    IntegerResidualGenerated.H0.EntryIdentity 40 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 45
    (-87300526805747190) (-3462764612229) (-45535404656571)
    (full_gram_row40_query 45) (full_residual_row40_query 45)
    complete_dot_40_45 (by decide +kernel)

theorem complete_dot_40_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535407320720) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 46
    fullFactorRow40 fullFactorRow46 full_factor_row40_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_40_46 :
    IntegerResidualGenerated.H0.EntryIdentity 40 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 46
    (-87300526805747190) 1644944514720 (-45535407320720)
    (full_gram_row40_query 46) (full_residual_row40_query 46)
    complete_dot_40_46 (by decide +kernel)

theorem complete_dot_40_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 47 k) = 18031326008798 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 47
    fullFactorRow40 fullFactorRow47 full_factor_row40_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_40_47 :
    IntegerResidualGenerated.H0.EntryIdentity 40 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 47
    34569671460686817 (-4794706717398) 18031326008798
    (full_gram_row40_query 47) (full_residual_row40_query 47)
    complete_dot_40_47 (by decide +kernel)

theorem complete_dot_40_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 48 k) = 164242042347408 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 48
    fullFactorRow40 fullFactorRow48 full_factor_row40_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_40_48 :
    IntegerResidualGenerated.H0.EntryIdentity 40 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 48
    314885014005015168 6174522202992 164242042347408
    (full_gram_row40_query 48) (full_residual_row40_query 48)
    complete_dot_40_48 (by decide +kernel)

theorem complete_dot_40_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 49 k) = 164242042426341 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 49
    fullFactorRow40 fullFactorRow49 full_factor_row40_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_40_49 :
    IntegerResidualGenerated.H0.EntryIdentity 40 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 49
    314885014005015168 6023191776459 164242042426341
    (full_gram_row40_query 49) (full_residual_row40_query 49)
    complete_dot_40_49 (by decide +kernel)

theorem complete_dot_40_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 50 k) = 345935812811454 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 50
    fullFactorRow40 fullFactorRow50 full_factor_row40_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_40_50 :
    IntegerResidualGenerated.H0.EntryIdentity 40 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 50
    663228514322475860 28064543439746 345935812811454
    (full_gram_row40_query 50) (full_residual_row40_query 50)
    complete_dot_40_50 (by decide +kernel)

theorem complete_dot_40_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 51 k) = 984644431920 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 51
    fullFactorRow40 fullFactorRow51 full_factor_row40_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_40_51 :
    IntegerResidualGenerated.H0.EntryIdentity 40 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 51
    1887770547152490 9257631034080 984644431920
    (full_gram_row40_query 51) (full_residual_row40_query 51)
    complete_dot_40_51 (by decide +kernel)

theorem complete_dot_40_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 52 k) = 984650540956 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 52
    fullFactorRow40 fullFactorRow52 full_factor_row40_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_40_52 :
    IntegerResidualGenerated.H0.EntryIdentity 40 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 52
    1887770547152490 (-2454618894156) 984650540956
    (full_gram_row40_query 52) (full_residual_row40_query 52)
    complete_dot_40_52 (by decide +kernel)

theorem complete_dot_40_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 53 k) = 984648717428 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 53
    fullFactorRow40 fullFactorRow53 full_factor_row40_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_40_53 :
    IntegerResidualGenerated.H0.EntryIdentity 40 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 53
    1887770547152490 1041450810972 984648717428
    (full_gram_row40_query 53) (full_residual_row40_query 53)
    complete_dot_40_53 (by decide +kernel)

theorem complete_dot_40_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 54 k) = 984646850718 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 54
    fullFactorRow40 fullFactorRow54 full_factor_row40_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_40_54 :
    IntegerResidualGenerated.H0.EntryIdentity 40 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 54
    1887770547152490 4620309089682 984646850718
    (full_gram_row40_query 54) (full_residual_row40_query 54)
    complete_dot_40_54 (by decide +kernel)

theorem complete_dot_40_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 55 k) = 984653224269 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 55
    fullFactorRow40 fullFactorRow55 full_factor_row40_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_40_55 :
    IntegerResidualGenerated.H0.EntryIdentity 40 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 55
    1887770547152490 (-7599069261069) 984653224269
    (full_gram_row40_query 55) (full_residual_row40_query 55)
    complete_dot_40_55 (by decide +kernel)

theorem complete_dot_40_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 56 k) = 984650560120 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 56
    fullFactorRow40 fullFactorRow56 full_factor_row40_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_40_56 :
    IntegerResidualGenerated.H0.EntryIdentity 40 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 56
    1887770547152490 (-2491360134120) 984650560120
    (full_gram_row40_query 56) (full_residual_row40_query 56)
    complete_dot_40_56 (by decide +kernel)

theorem complete_dot_40_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031326008798 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 57
    fullFactorRow40 fullFactorRow57 full_factor_row40_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_40_57 :
    IntegerResidualGenerated.H0.EntryIdentity 40 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 57
    34569671460686817 (-4794706717398) 18031326008798
    (full_gram_row40_query 57) (full_residual_row40_query 57)
    complete_dot_40_57 (by decide +kernel)

theorem complete_dot_40_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 58 k) = 164242042347408 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 58
    fullFactorRow40 fullFactorRow58 full_factor_row40_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_40_58 :
    IntegerResidualGenerated.H0.EntryIdentity 40 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 58
    314885014005015168 6174522202992 164242042347408
    (full_gram_row40_query 58) (full_residual_row40_query 58)
    complete_dot_40_58 (by decide +kernel)

theorem complete_dot_40_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 59 k) = 164242042426341 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 59
    fullFactorRow40 fullFactorRow59 full_factor_row40_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_40_59 :
    IntegerResidualGenerated.H0.EntryIdentity 40 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 59
    314885014005015168 6023191776459 164242042426341
    (full_gram_row40_query 59) (full_residual_row40_query 59)
    complete_dot_40_59 (by decide +kernel)

theorem complete_dot_40_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 60 k) = 345935812811454 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 60
    fullFactorRow40 fullFactorRow60 full_factor_row40_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_40_60 :
    IntegerResidualGenerated.H0.EntryIdentity 40 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 60
    663228514322475860 28064543439746 345935812811454
    (full_gram_row40_query 60) (full_residual_row40_query 60)
    complete_dot_40_60 (by decide +kernel)

theorem complete_dot_40_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 61 k) = 984644431920 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 61
    fullFactorRow40 fullFactorRow61 full_factor_row40_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_40_61 :
    IntegerResidualGenerated.H0.EntryIdentity 40 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 61
    1887770547152490 9257631034080 984644431920
    (full_gram_row40_query 61) (full_residual_row40_query 61)
    complete_dot_40_61 (by decide +kernel)

theorem complete_dot_40_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 62 k) = 984650540956 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 62
    fullFactorRow40 fullFactorRow62 full_factor_row40_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_40_62 :
    IntegerResidualGenerated.H0.EntryIdentity 40 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 62
    1887770547152490 (-2454618894156) 984650540956
    (full_gram_row40_query 62) (full_residual_row40_query 62)
    complete_dot_40_62 (by decide +kernel)

theorem complete_dot_40_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 40 k * IntegerResidualGenerated.H0.cnum 63 k) = 984648717428 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 40 63
    fullFactorRow40 fullFactorRow63 full_factor_row40_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_40_63 :
    IntegerResidualGenerated.H0.EntryIdentity 40 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 40 63
    1887770547152490 1041450810972 984648717428
    (full_gram_row40_query 63) (full_residual_row40_query 63)
    complete_dot_40_63 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
