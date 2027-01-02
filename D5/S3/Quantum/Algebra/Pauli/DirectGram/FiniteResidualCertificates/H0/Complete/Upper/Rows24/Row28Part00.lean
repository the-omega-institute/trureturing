/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row28Part00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_28_28 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Upper/Rows24/Row28Part00.full_entry_28_28
   digest: Exact full_entry_28_28 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.Row38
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_28_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 28 k) = 538254942932086 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 28
    fullFactorRow28 fullFactorRow28 full_factor_row28_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_28_28 :
    IntegerResidualGenerated.H0.EntryIdentity 28 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 28
    1033860157683250755 1917242838912543714 538254942932086
    (full_gram_row28_query 28) (full_residual_row28_query 28)
    complete_dot_28_28 (by decide +kernel)

theorem complete_dot_28_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 29 k) = 345935821568697 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 29
    fullFactorRow28 fullFactorRow29 full_factor_row28_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_28_29 :
    IntegerResidualGenerated.H0.EntryIdentity 28 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 29
    663228514322475860 11275148402903 345935821568697
    (full_gram_row28_query 29) (full_residual_row28_query 29)
    complete_dot_28_29 (by decide +kernel)

theorem complete_dot_28_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031316192270 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 30
    fullFactorRow28 fullFactorRow30 full_factor_row28_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_28_30 :
    IntegerResidualGenerated.H0.EntryIdentity 28 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 30
    34569671460686817 14025550580730 18031316192270
    (full_gram_row28_query 30) (full_residual_row28_query 30)
    complete_dot_28_30 (by decide +kernel)

theorem complete_dot_28_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 31 k) = 984653501904 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 31
    fullFactorRow28 fullFactorRow31 full_factor_row28_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_28_31 :
    IntegerResidualGenerated.H0.EntryIdentity 28 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 31
    1887770547152490 (-8131351360704) 984653501904
    (full_gram_row28_query 31) (full_residual_row28_query 31)
    complete_dot_28_31 (by decide +kernel)

theorem complete_dot_28_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 32 k) = 984655767582 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 32
    fullFactorRow28 fullFactorRow32 full_factor_row28_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_28_32 :
    IntegerResidualGenerated.H0.EntryIdentity 28 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 32
    1887770547152490 (-12475111487982) 984655767582
    (full_gram_row28_query 32) (full_residual_row28_query 32)
    complete_dot_28_32 (by decide +kernel)

theorem complete_dot_28_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 33 k) = 984649923515 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 33
    fullFactorRow28 fullFactorRow33 full_factor_row28_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_28_33 :
    IntegerResidualGenerated.H0.EntryIdentity 28 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 33
    1887770547152490 (-1270860391515) 984649923515
    (full_gram_row28_query 33) (full_residual_row28_query 33)
    complete_dot_28_33 (by decide +kernel)

theorem complete_dot_28_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 34 k) = 164242041638967 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 34
    fullFactorRow28 fullFactorRow34 full_factor_row28_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_28_34 :
    IntegerResidualGenerated.H0.EntryIdentity 28 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 34
    314885014005015168 7532745996633 164242041638967
    (full_gram_row28_query 34) (full_residual_row28_query 34)
    complete_dot_28_34 (by decide +kernel)

theorem complete_dot_28_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 35 k) = 345935810698335 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 35
    fullFactorRow28 fullFactorRow35 full_factor_row28_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_28_35 :
    IntegerResidualGenerated.H0.EntryIdentity 28 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 35
    663228514322475860 32115817299665 345935810698335
    (full_gram_row28_query 35) (full_residual_row28_query 35)
    complete_dot_28_35 (by decide +kernel)

theorem complete_dot_28_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 36 k) = 164242037682002 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 36
    fullFactorRow28 fullFactorRow36 full_factor_row28_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_28_36 :
    IntegerResidualGenerated.H0.EntryIdentity 28 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 36
    314885014005015168 15119043251598 164242037682002
    (full_gram_row28_query 36) (full_residual_row28_query 36)
    complete_dot_28_36 (by decide +kernel)

theorem complete_dot_28_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683534075436) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 37
    fullFactorRow28 fullFactorRow37 full_factor_row28_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_28_37 :
    IntegerResidualGenerated.H0.EntryIdentity 28 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 37
    (-181527332438635040) 33774324934636 (-94683534075436)
    (full_gram_row28_query 37) (full_residual_row28_query 37)
    complete_dot_28_37 (by decide +kernel)

theorem complete_dot_28_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723915934226) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 38
    fullFactorRow28 fullFactorRow38 full_factor_row28_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_28_38 :
    IntegerResidualGenerated.H0.EntryIdentity 28 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 38
    (-150929568841545780) 1511468241426 (-78723915934226)
    (full_gram_row28_query 38) (full_residual_row28_query 38)
    complete_dot_28_38 (by decide +kernel)

theorem complete_dot_28_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723918804506) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 39
    fullFactorRow28 fullFactorRow39 full_factor_row28_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_28_39 :
    IntegerResidualGenerated.H0.EntryIdentity 28 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 39
    (-150929568841545780) 7014371927706 (-78723918804506)
    (full_gram_row28_query 39) (full_residual_row28_query 39)
    complete_dot_28_39 (by decide +kernel)

theorem complete_dot_28_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723916241331) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 40
    fullFactorRow28 fullFactorRow40 full_factor_row28_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_28_40 :
    IntegerResidualGenerated.H0.EntryIdentity 28 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 40
    (-150929568841545780) 2100250254531 (-78723916241331)
    (full_gram_row28_query 40) (full_residual_row28_query 40)
    complete_dot_28_40 (by decide +kernel)

theorem complete_dot_28_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 41 k) = 984656652066 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 41
    fullFactorRow28 fullFactorRow41 full_factor_row28_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_28_41 :
    IntegerResidualGenerated.H0.EntryIdentity 28 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 41
    1887770547152490 (-14170845097266) 984656652066
    (full_gram_row28_query 41) (full_residual_row28_query 41)
    complete_dot_28_41 (by decide +kernel)

theorem complete_dot_28_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535398977383) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 42
    fullFactorRow28 fullFactorRow42 full_factor_row28_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_28_42 :
    IntegerResidualGenerated.H0.EntryIdentity 28 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 42
    (-87300526805747190) (-14350909525017) (-45535398977383)
    (full_gram_row28_query 42) (full_residual_row28_query 42)
    complete_dot_28_42 (by decide +kernel)

theorem complete_dot_28_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 43 k) = 984653902122 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 43
    fullFactorRow28 fullFactorRow43 full_factor_row28_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_28_43 :
    IntegerResidualGenerated.H0.EntryIdentity 28 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 43
    1887770547152490 (-8898649710522) 984653902122
    (full_gram_row28_query 43) (full_residual_row28_query 43)
    complete_dot_28_43 (by decide +kernel)

theorem complete_dot_28_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 44 k) = 984653672960 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 44
    fullFactorRow28 fullFactorRow44 full_factor_row28_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_28_44 :
    IntegerResidualGenerated.H0.EntryIdentity 28 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 44
    1887770547152490 (-8459300094960) 984653672960
    (full_gram_row28_query 44) (full_residual_row28_query 44)
    complete_dot_28_44 (by decide +kernel)

theorem complete_dot_28_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535406876695) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 45
    fullFactorRow28 fullFactorRow45 full_factor_row28_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_28_45 :
    IntegerResidualGenerated.H0.EntryIdentity 28 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 45
    (-87300526805747190) 793659340695 (-45535406876695)
    (full_gram_row28_query 45) (full_residual_row28_query 45)
    complete_dot_28_45 (by decide +kernel)

theorem complete_dot_28_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 46 k) = 984649652778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 46
    fullFactorRow28 fullFactorRow46 full_factor_row28_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_28_46 :
    IntegerResidualGenerated.H0.EntryIdentity 28 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 46
    1887770547152490 (-751803144378) 984649652778
    (full_gram_row28_query 46) (full_residual_row28_query 46)
    complete_dot_28_46 (by decide +kernel)

theorem complete_dot_28_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683534075436) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 47
    fullFactorRow28 fullFactorRow47 full_factor_row28_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_28_47 :
    IntegerResidualGenerated.H0.EntryIdentity 28 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 47
    (-181527332438635040) 33774324934636 (-94683534075436)
    (full_gram_row28_query 47) (full_residual_row28_query 47)
    complete_dot_28_47 (by decide +kernel)

theorem complete_dot_28_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723915934226) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 48
    fullFactorRow28 fullFactorRow48 full_factor_row28_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_28_48 :
    IntegerResidualGenerated.H0.EntryIdentity 28 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 48
    (-150929568841545780) 1511468241426 (-78723915934226)
    (full_gram_row28_query 48) (full_residual_row28_query 48)
    complete_dot_28_48 (by decide +kernel)

theorem complete_dot_28_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723918804506) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 49
    fullFactorRow28 fullFactorRow49 full_factor_row28_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_28_49 :
    IntegerResidualGenerated.H0.EntryIdentity 28 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 49
    (-150929568841545780) 7014371927706 (-78723918804506)
    (full_gram_row28_query 49) (full_residual_row28_query 49)
    complete_dot_28_49 (by decide +kernel)

theorem complete_dot_28_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723916241331) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 50
    fullFactorRow28 fullFactorRow50 full_factor_row28_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_28_50 :
    IntegerResidualGenerated.H0.EntryIdentity 28 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 50
    (-150929568841545780) 2100250254531 (-78723916241331)
    (full_gram_row28_query 50) (full_residual_row28_query 50)
    complete_dot_28_50 (by decide +kernel)

theorem complete_dot_28_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 28 k * IntegerResidualGenerated.H0.cnum 51 k) = 984656652066 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 28 51
    fullFactorRow28 fullFactorRow51 full_factor_row28_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_28_51 :
    IntegerResidualGenerated.H0.EntryIdentity 28 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 28 51
    1887770547152490 (-14170845097266) 984656652066
    (full_gram_row28_query 51) (full_residual_row28_query 51)
    complete_dot_28_51 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
