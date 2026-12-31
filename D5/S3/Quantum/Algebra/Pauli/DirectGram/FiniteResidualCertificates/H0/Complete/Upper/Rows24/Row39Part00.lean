/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row39Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_39_39 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row39Part00.full_entry_39_39
   digest: Exact full_entry_39_39 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row39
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_39_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 39 k) = 538254957721553 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 39
    fullFactorRow39 fullFactorRow39 full_factor_row39_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_39_39 :
    IntegerResidualGenerated.H0.EntryIdentity 39 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 39
    1033860157683250755 1917214484531621847 538254957721553
    (full_gram_row39_query 39) (full_residual_row39_query 39)
    complete_dot_39_39 (by decide +kernel)

theorem complete_dot_39_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 40 k) = 345935827603814 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 40
    fullFactorRow39 fullFactorRow40 full_factor_row39_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_39_40 :
    IntegerResidualGenerated.H0.EntryIdentity 39 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 40
    663228514322475860 (-295383944614) 345935827603814
    (full_gram_row39_query 40) (full_residual_row39_query 40)
    complete_dot_39_40 (by decide +kernel)

theorem complete_dot_39_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535406247851) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 41
    fullFactorRow39 fullFactorRow41 full_factor_row39_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_39_41 :
    IntegerResidualGenerated.H0.EntryIdentity 39 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 41
    (-87300526805747190) (-411961004949) (-45535406247851)
    (full_gram_row39_query 41) (full_residual_row39_query 41)
    complete_dot_39_41 (by decide +kernel)

theorem complete_dot_39_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535403400904) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 42
    fullFactorRow39 fullFactorRow42 full_factor_row39_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_39_42 :
    IntegerResidualGenerated.H0.EntryIdentity 39 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 42
    (-87300526805747190) (-5870130640296) (-45535403400904)
    (full_gram_row39_query 42) (full_residual_row39_query 42)
    complete_dot_39_42 (by decide +kernel)

theorem complete_dot_39_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535405831219) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 43
    fullFactorRow39 fullFactorRow43 full_factor_row39_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_39_43 :
    IntegerResidualGenerated.H0.EntryIdentity 39 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 43
    (-87300526805747190) (-1210728291981) (-45535405831219)
    (full_gram_row39_query 43) (full_residual_row39_query 43)
    complete_dot_39_43 (by decide +kernel)

theorem complete_dot_39_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535409628424) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 44
    fullFactorRow39 fullFactorRow44 full_factor_row39_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_39_44 :
    IntegerResidualGenerated.H0.EntryIdentity 39 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 44
    (-87300526805747190) 6069276931224 (-45535409628424)
    (full_gram_row39_query 44) (full_residual_row39_query 44)
    complete_dot_39_44 (by decide +kernel)

theorem complete_dot_39_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535410230984) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 45
    fullFactorRow39 fullFactorRow45 full_factor_row39_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_39_45 :
    IntegerResidualGenerated.H0.EntryIdentity 39 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 45
    (-87300526805747190) 7224505565784 (-45535410230984)
    (full_gram_row39_query 45) (full_residual_row39_query 45)
    complete_dot_39_45 (by decide +kernel)

theorem complete_dot_39_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535413807527) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 46
    fullFactorRow39 fullFactorRow46 full_factor_row39_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_39_46 :
    IntegerResidualGenerated.H0.EntryIdentity 39 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 46
    (-87300526805747190) 14081457381927 (-45535413807527)
    (full_gram_row39_query 46) (full_residual_row39_query 46)
    complete_dot_39_46 (by decide +kernel)

theorem complete_dot_39_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 47 k) = 18031326746104 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 47
    fullFactorRow39 fullFactorRow47 full_factor_row39_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_39_47 :
    IntegerResidualGenerated.H0.EntryIdentity 39 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 47
    34569671460686817 (-6208270517904) 18031326746104
    (full_gram_row39_query 47) (full_residual_row39_query 47)
    complete_dot_39_47 (by decide +kernel)

theorem complete_dot_39_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 48 k) = 164242031694505 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 48
    fullFactorRow39 fullFactorRow48 full_factor_row39_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_39_48 :
    IntegerResidualGenerated.H0.EntryIdentity 39 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 48
    314885014005015168 26598278487495 164242031694505
    (full_gram_row39_query 48) (full_residual_row39_query 48)
    complete_dot_39_48 (by decide +kernel)

theorem complete_dot_39_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 49 k) = 345935814656718 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 49
    fullFactorRow39 fullFactorRow49 full_factor_row39_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_39_49 :
    IntegerResidualGenerated.H0.EntryIdentity 39 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 49
    663228514322475860 24526801453682 345935814656718
    (full_gram_row39_query 49) (full_residual_row39_query 49)
    complete_dot_39_49 (by decide +kernel)

theorem complete_dot_39_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 50 k) = 164242038856975 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 50
    fullFactorRow39 fullFactorRow50 full_factor_row39_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_39_50 :
    IntegerResidualGenerated.H0.EntryIdentity 39 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 50
    314885014005015168 12866383841025 164242038856975
    (full_gram_row39_query 50) (full_residual_row39_query 50)
    complete_dot_39_50 (by decide +kernel)

theorem complete_dot_39_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 51 k) = 984652354672 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 51
    fullFactorRow39 fullFactorRow51 full_factor_row39_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_39_51 :
    IntegerResidualGenerated.H0.EntryIdentity 39 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 51
    1887770547152490 (-5931877023072) 984652354672
    (full_gram_row39_query 51) (full_residual_row39_query 51)
    complete_dot_39_51 (by decide +kernel)

theorem complete_dot_39_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 52 k) = 984655201619 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 52
    fullFactorRow39 fullFactorRow52 full_factor_row39_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_39_52 :
    IntegerResidualGenerated.H0.EntryIdentity 39 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 52
    1887770547152490 (-11390046658419) 984655201619
    (full_gram_row39_query 52) (full_residual_row39_query 52)
    complete_dot_39_52 (by decide +kernel)

theorem complete_dot_39_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 53 k) = 984652771304 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 53
    fullFactorRow39 fullFactorRow53 full_factor_row39_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_39_53 :
    IntegerResidualGenerated.H0.EntryIdentity 39 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 53
    1887770547152490 (-6730644310104) 984652771304
    (full_gram_row39_query 53) (full_residual_row39_query 53)
    complete_dot_39_53 (by decide +kernel)

theorem complete_dot_39_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 54 k) = 984648974099 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 54
    fullFactorRow39 fullFactorRow54 full_factor_row39_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_39_54 :
    IntegerResidualGenerated.H0.EntryIdentity 39 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 54
    1887770547152490 549360913101 984648974099
    (full_gram_row39_query 54) (full_residual_row39_query 54)
    complete_dot_39_54 (by decide +kernel)

theorem complete_dot_39_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 55 k) = 984648371539 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 55
    fullFactorRow39 fullFactorRow55 full_factor_row39_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_39_55 :
    IntegerResidualGenerated.H0.EntryIdentity 39 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 55
    1887770547152490 1704589547661 984648371539
    (full_gram_row39_query 55) (full_residual_row39_query 55)
    complete_dot_39_55 (by decide +kernel)

theorem complete_dot_39_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 56 k) = 984644794996 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 56
    fullFactorRow39 fullFactorRow56 full_factor_row39_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_39_56 :
    IntegerResidualGenerated.H0.EntryIdentity 39 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 56
    1887770547152490 8561541363804 984644794996
    (full_gram_row39_query 56) (full_residual_row39_query 56)
    complete_dot_39_56 (by decide +kernel)

theorem complete_dot_39_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031326746104 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 57
    fullFactorRow39 fullFactorRow57 full_factor_row39_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_39_57 :
    IntegerResidualGenerated.H0.EntryIdentity 39 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 57
    34569671460686817 (-6208270517904) 18031326746104
    (full_gram_row39_query 57) (full_residual_row39_query 57)
    complete_dot_39_57 (by decide +kernel)

theorem complete_dot_39_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 58 k) = 164242031694505 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 58
    fullFactorRow39 fullFactorRow58 full_factor_row39_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_39_58 :
    IntegerResidualGenerated.H0.EntryIdentity 39 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 58
    314885014005015168 26598278487495 164242031694505
    (full_gram_row39_query 58) (full_residual_row39_query 58)
    complete_dot_39_58 (by decide +kernel)

theorem complete_dot_39_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 59 k) = 345935814656718 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 59
    fullFactorRow39 fullFactorRow59 full_factor_row39_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_39_59 :
    IntegerResidualGenerated.H0.EntryIdentity 39 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 59
    663228514322475860 24526801453682 345935814656718
    (full_gram_row39_query 59) (full_residual_row39_query 59)
    complete_dot_39_59 (by decide +kernel)

theorem complete_dot_39_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 60 k) = 164242038856975 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 60
    fullFactorRow39 fullFactorRow60 full_factor_row39_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_39_60 :
    IntegerResidualGenerated.H0.EntryIdentity 39 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 60
    314885014005015168 12866383841025 164242038856975
    (full_gram_row39_query 60) (full_residual_row39_query 60)
    complete_dot_39_60 (by decide +kernel)

theorem complete_dot_39_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 61 k) = 984652354672 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 61
    fullFactorRow39 fullFactorRow61 full_factor_row39_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_39_61 :
    IntegerResidualGenerated.H0.EntryIdentity 39 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 61
    1887770547152490 (-5931877023072) 984652354672
    (full_gram_row39_query 61) (full_residual_row39_query 61)
    complete_dot_39_61 (by decide +kernel)

theorem complete_dot_39_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 39 k * IntegerResidualGenerated.H0.cnum 62 k) = 984655201619 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 39 62
    fullFactorRow39 fullFactorRow62 full_factor_row39_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_39_62 :
    IntegerResidualGenerated.H0.EntryIdentity 39 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 39 62
    1887770547152490 (-11390046658419) 984655201619
    (full_gram_row39_query 62) (full_residual_row39_query 62)
    complete_dot_39_62 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
