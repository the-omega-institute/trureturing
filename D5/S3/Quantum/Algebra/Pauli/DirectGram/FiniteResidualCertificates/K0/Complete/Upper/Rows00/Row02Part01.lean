/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row02Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_02_26 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row02Part01.full_entry_02_26
   digest: Exact full_entry_02_26 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row02

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_02_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 26 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 26
    fullFactorRow02 fullFactorRow26 full_factor_row02_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_02_26 :
    IntegerResidualGenerated.K0.EntryIdentity 2 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 26
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 26) (full_residual_row02_query 26)
    complete_dot_02_26 (by decide +kernel)

theorem complete_dot_02_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 27 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 27
    fullFactorRow02 fullFactorRow27 full_factor_row02_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_02_27 :
    IntegerResidualGenerated.K0.EntryIdentity 2 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 27
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 27) (full_residual_row02_query 27)
    complete_dot_02_27 (by decide +kernel)

theorem complete_dot_02_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 28 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 28
    fullFactorRow02 fullFactorRow28 full_factor_row02_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_02_28 :
    IntegerResidualGenerated.K0.EntryIdentity 2 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 28
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 28) (full_residual_row02_query 28)
    complete_dot_02_28 (by decide +kernel)

theorem complete_dot_02_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 29 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 29
    fullFactorRow02 fullFactorRow29 full_factor_row02_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_02_29 :
    IntegerResidualGenerated.K0.EntryIdentity 2 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 29
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 29) (full_residual_row02_query 29)
    complete_dot_02_29 (by decide +kernel)

theorem complete_dot_02_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 30 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 30
    fullFactorRow02 fullFactorRow30 full_factor_row02_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_02_30 :
    IntegerResidualGenerated.K0.EntryIdentity 2 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 30
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 30) (full_residual_row02_query 30)
    complete_dot_02_30 (by decide +kernel)

theorem complete_dot_02_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 31 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 31
    fullFactorRow02 fullFactorRow31 full_factor_row02_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_02_31 :
    IntegerResidualGenerated.K0.EntryIdentity 2 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 31
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 31) (full_residual_row02_query 31)
    complete_dot_02_31 (by decide +kernel)

theorem complete_dot_02_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 32 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 32
    fullFactorRow02 fullFactorRow32 full_factor_row02_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_02_32 :
    IntegerResidualGenerated.K0.EntryIdentity 2 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 32
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 32) (full_residual_row02_query 32)
    complete_dot_02_32 (by decide +kernel)

theorem complete_dot_02_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 33 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 33
    fullFactorRow02 fullFactorRow33 full_factor_row02_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_02_33 :
    IntegerResidualGenerated.K0.EntryIdentity 2 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 33
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 33) (full_residual_row02_query 33)
    complete_dot_02_33 (by decide +kernel)

theorem complete_dot_02_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 34 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 34
    fullFactorRow02 fullFactorRow34 full_factor_row02_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_02_34 :
    IntegerResidualGenerated.K0.EntryIdentity 2 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 34
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 34) (full_residual_row02_query 34)
    complete_dot_02_34 (by decide +kernel)

theorem complete_dot_02_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 35 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 35
    fullFactorRow02 fullFactorRow35 full_factor_row02_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_02_35 :
    IntegerResidualGenerated.K0.EntryIdentity 2 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 35
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 35) (full_residual_row02_query 35)
    complete_dot_02_35 (by decide +kernel)

theorem complete_dot_02_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 36 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 36
    fullFactorRow02 fullFactorRow36 full_factor_row02_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_02_36 :
    IntegerResidualGenerated.K0.EntryIdentity 2 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 36
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 36) (full_residual_row02_query 36)
    complete_dot_02_36 (by decide +kernel)

theorem complete_dot_02_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 37
    fullFactorRow02 fullFactorRow37 full_factor_row02_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_02_37 :
    IntegerResidualGenerated.K0.EntryIdentity 2 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 37
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 37) (full_residual_row02_query 37)
    complete_dot_02_37 (by decide +kernel)

theorem complete_dot_02_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 38 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 38
    fullFactorRow02 fullFactorRow38 full_factor_row02_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_02_38 :
    IntegerResidualGenerated.K0.EntryIdentity 2 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 38
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 38) (full_residual_row02_query 38)
    complete_dot_02_38 (by decide +kernel)

theorem complete_dot_02_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 39 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 39
    fullFactorRow02 fullFactorRow39 full_factor_row02_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_02_39 :
    IntegerResidualGenerated.K0.EntryIdentity 2 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 39
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 39) (full_residual_row02_query 39)
    complete_dot_02_39 (by decide +kernel)

theorem complete_dot_02_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 40 k) = (-65128780336696) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 40
    fullFactorRow02 fullFactorRow40 full_factor_row02_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_02_40 :
    IntegerResidualGenerated.K0.EntryIdentity 2 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 40
    (-470215009082123910) 715684780008 (-65128780336696)
    (full_gram_row02_query 40) (full_residual_row02_query 40)
    complete_dot_02_40 (by decide +kernel)

theorem complete_dot_02_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 41 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 41
    fullFactorRow02 fullFactorRow41 full_factor_row02_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_02_41 :
    IntegerResidualGenerated.K0.EntryIdentity 2 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 41
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 41) (full_residual_row02_query 41)
    complete_dot_02_41 (by decide +kernel)

theorem complete_dot_02_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 42 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 42
    fullFactorRow02 fullFactorRow42 full_factor_row02_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_02_42 :
    IntegerResidualGenerated.K0.EntryIdentity 2 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 42
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 42) (full_residual_row02_query 42)
    complete_dot_02_42 (by decide +kernel)

theorem complete_dot_02_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 43 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 43
    fullFactorRow02 fullFactorRow43 full_factor_row02_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_02_43 :
    IntegerResidualGenerated.K0.EntryIdentity 2 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 43
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 43) (full_residual_row02_query 43)
    complete_dot_02_43 (by decide +kernel)

theorem complete_dot_02_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 44 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 44
    fullFactorRow02 fullFactorRow44 full_factor_row02_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_02_44 :
    IntegerResidualGenerated.K0.EntryIdentity 2 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 44
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 44) (full_residual_row02_query 44)
    complete_dot_02_44 (by decide +kernel)

theorem complete_dot_02_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 45 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 45
    fullFactorRow02 fullFactorRow45 full_factor_row02_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_02_45 :
    IntegerResidualGenerated.K0.EntryIdentity 2 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 45
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 45) (full_residual_row02_query 45)
    complete_dot_02_45 (by decide +kernel)

theorem complete_dot_02_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 46 k) = (-88279383928004) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 46
    fullFactorRow02 fullFactorRow46 full_factor_row02_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_02_46 :
    IntegerResidualGenerated.K0.EntryIdentity 2 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 46
    (-637357154710120020) (-42170082796908) (-88279383928004)
    (full_gram_row02_query 46) (full_residual_row02_query 46)
    complete_dot_02_46 (by decide +kernel)

theorem complete_dot_02_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798660874979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 47
    fullFactorRow02 fullFactorRow47 full_factor_row02_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_02_47 :
    IntegerResidualGenerated.K0.EntryIdentity 2 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 47
    1428061476628975320 45407645560233 197798660874979
    (full_gram_row02_query 47) (full_residual_row02_query 47)
    complete_dot_02_47 (by decide +kernel)

theorem complete_dot_02_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 48 k) = (-65128782677984) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 48
    fullFactorRow02 fullFactorRow48 full_factor_row02_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_02_48 :
    IntegerResidualGenerated.K0.EntryIdentity 2 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 48
    (-470215009082123910) 17619252667632 (-65128782677984)
    (full_gram_row02_query 48) (full_residual_row02_query 48)
    complete_dot_02_48 (by decide +kernel)

theorem complete_dot_02_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 2 k * IntegerResidualGenerated.K0.cnum 49 k) = (-112905099183986) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 2 49
    fullFactorRow02 fullFactorRow49 full_factor_row02_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_02_49 :
    IntegerResidualGenerated.K0.EntryIdentity 2 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 2 49
    (-815149241816210840) (-55165346684822) (-112905099183986)
    (full_gram_row02_query 49) (full_residual_row02_query 49)
    complete_dot_02_49 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
