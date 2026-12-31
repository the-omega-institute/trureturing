/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row10Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row10Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_10_10
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row24
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row25
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row26
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row27
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row28
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_10_10 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 10 k) = 538254971296291 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 10
    fullFactorRow10 fullFactorRow10 full_factor_row10_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_10_10 :
    IntegerResidualGenerated.H0.EntryIdentity 10 10 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 10
    1033860157683250755 1917188459030353509 538254971296291
    (full_gram_row10_query 10) (full_residual_row10_query 10)
    complete_dot_10_10 (by decide +kernel)

theorem complete_dot_10_11 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 11 k) = 345935831451497 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 11
    fullFactorRow10 fullFactorRow11 full_factor_row10_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_10_11 :
    IntegerResidualGenerated.H0.EntryIdentity 10 11 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 11
    663228514322475860 (-7672165639897) 345935831451497
    (full_gram_row10_query 11) (full_residual_row10_query 11)
    complete_dot_10_11 (by decide +kernel)

theorem complete_dot_10_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 12 k) = 18031316855322 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 12
    fullFactorRow10 fullFactorRow12 full_factor_row10_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_10_12 :
    IntegerResidualGenerated.H0.EntryIdentity 10 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 12
    34569671460686817 12754346623278 18031316855322
    (full_gram_row10_query 12) (full_residual_row10_query 12)
    complete_dot_10_12 (by decide +kernel)

theorem complete_dot_10_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 13 k) = 164242029864753 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 13
    fullFactorRow10 fullFactorRow13 full_factor_row10_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_10_13 :
    IntegerResidualGenerated.H0.EntryIdentity 10 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 13
    314885014005015168 30106280851647 164242029864753
    (full_gram_row10_query 13) (full_residual_row10_query 13)
    complete_dot_10_13 (by decide +kernel)

theorem complete_dot_10_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 14 k) = 345935840227088 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 14
    fullFactorRow10 fullFactorRow14 full_factor_row10_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_10_14 :
    IntegerResidualGenerated.H0.EntryIdentity 10 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 14
    663228514322475860 (-24496737480688) 345935840227088
    (full_gram_row10_query 14) (full_residual_row10_query 14)
    complete_dot_10_14 (by decide +kernel)

theorem complete_dot_10_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 15 k) = 164242061612476 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 15
    fullFactorRow10 fullFactorRow15 full_factor_row10_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_10_15 :
    IntegerResidualGenerated.H0.EntryIdentity 10 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 15
    314885014005015168 (-30760485431676) 164242061612476
    (full_gram_row10_query 15) (full_residual_row10_query 15)
    complete_dot_10_15 (by decide +kernel)

theorem complete_dot_10_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 16 k) = (-94683523282288) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 16
    fullFactorRow10 fullFactorRow16 full_factor_row10_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_10_16 :
    IntegerResidualGenerated.H0.EntryIdentity 10 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 16
    (-181527332438635040) 13081690795888 (-94683523282288)
    (full_gram_row10_query 16) (full_residual_row10_query 16)
    complete_dot_10_16 (by decide +kernel)

theorem complete_dot_10_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 17 k) = 984636869278 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 17
    fullFactorRow10 fullFactorRow17 full_factor_row10_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_10_17 :
    IntegerResidualGenerated.H0.EntryIdentity 10 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 17
    1887770547152490 23756735839122 984636869278
    (full_gram_row10_query 17) (full_residual_row10_query 17)
    complete_dot_10_17 (by decide +kernel)

theorem complete_dot_10_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 18 k) = (-45535407019187) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 18
    fullFactorRow10 fullFactorRow18 full_factor_row10_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_10_18 :
    IntegerResidualGenerated.H0.EntryIdentity 10 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 18
    (-87300526805747190) 1066845145587 (-45535407019187)
    (full_gram_row10_query 18) (full_residual_row10_query 18)
    complete_dot_10_18 (by decide +kernel)

theorem complete_dot_10_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 19 k) = 984645273957 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 19
    fullFactorRow10 fullFactorRow19 full_factor_row10_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_10_19 :
    IntegerResidualGenerated.H0.EntryIdentity 10 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 19
    1887770547152490 7643276855643 984645273957
    (full_gram_row10_query 19) (full_residual_row10_query 19)
    complete_dot_10_19 (by decide +kernel)

theorem complete_dot_10_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 20 k) = 984655557067 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 20
    fullFactorRow10 fullFactorRow20 full_factor_row10_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_10_20 :
    IntegerResidualGenerated.H0.EntryIdentity 10 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 20
    1887770547152490 (-12071511919467) 984655557067
    (full_gram_row10_query 20) (full_residual_row10_query 20)
    complete_dot_10_20 (by decide +kernel)

theorem complete_dot_10_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 21 k) = (-45535401970835) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 21
    fullFactorRow10 fullFactorRow21 full_factor_row10_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_10_21 :
    IntegerResidualGenerated.H0.EntryIdentity 10 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 21
    (-87300526805747190) (-8611860357165) (-45535401970835)
    (full_gram_row10_query 21) (full_residual_row10_query 21)
    complete_dot_10_21 (by decide +kernel)

theorem complete_dot_10_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 22 k) = 984642801819 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 22
    fullFactorRow10 fullFactorRow22 full_factor_row10_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_10_22 :
    IntegerResidualGenerated.H0.EntryIdentity 10 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 22
    1887770547152490 12382862301381 984642801819
    (full_gram_row10_query 22) (full_residual_row10_query 22)
    complete_dot_10_22 (by decide +kernel)

theorem complete_dot_10_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 23 k) = (-94683523282288) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 23
    fullFactorRow10 fullFactorRow23 full_factor_row10_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_10_23 :
    IntegerResidualGenerated.H0.EntryIdentity 10 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 23
    (-181527332438635040) 13081690795888 (-94683523282288)
    (full_gram_row10_query 23) (full_residual_row10_query 23)
    complete_dot_10_23 (by decide +kernel)

theorem complete_dot_10_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 24 k) = 984636869278 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 24
    fullFactorRow10 fullFactorRow24 full_factor_row10_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_10_24 :
    IntegerResidualGenerated.H0.EntryIdentity 10 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 24
    1887770547152490 23756735839122 984636869278
    (full_gram_row10_query 24) (full_residual_row10_query 24)
    complete_dot_10_24 (by decide +kernel)

theorem complete_dot_10_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 25 k) = (-45535407019187) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 25
    fullFactorRow10 fullFactorRow25 full_factor_row10_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_10_25 :
    IntegerResidualGenerated.H0.EntryIdentity 10 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 25
    (-87300526805747190) 1066845145587 (-45535407019187)
    (full_gram_row10_query 25) (full_residual_row10_query 25)
    complete_dot_10_25 (by decide +kernel)

theorem complete_dot_10_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 26 k) = 984645273957 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 26
    fullFactorRow10 fullFactorRow26 full_factor_row10_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_10_26 :
    IntegerResidualGenerated.H0.EntryIdentity 10 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 26
    1887770547152490 7643276855643 984645273957
    (full_gram_row10_query 26) (full_residual_row10_query 26)
    complete_dot_10_26 (by decide +kernel)

theorem complete_dot_10_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 27 k) = 984655557067 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 27
    fullFactorRow10 fullFactorRow27 full_factor_row10_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_10_27 :
    IntegerResidualGenerated.H0.EntryIdentity 10 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 27
    1887770547152490 (-12071511919467) 984655557067
    (full_gram_row10_query 27) (full_residual_row10_query 27)
    complete_dot_10_27 (by decide +kernel)

theorem complete_dot_10_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 28 k) = (-45535401970835) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 28
    fullFactorRow10 fullFactorRow28 full_factor_row10_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_10_28 :
    IntegerResidualGenerated.H0.EntryIdentity 10 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 28
    (-87300526805747190) (-8611860357165) (-45535401970835)
    (full_gram_row10_query 28) (full_residual_row10_query 28)
    complete_dot_10_28 (by decide +kernel)

theorem complete_dot_10_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 29 k) = 984642801819 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 29
    fullFactorRow10 fullFactorRow29 full_factor_row10_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_10_29 :
    IntegerResidualGenerated.H0.EntryIdentity 10 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 29
    1887770547152490 12382862301381 984642801819
    (full_gram_row10_query 29) (full_residual_row10_query 29)
    complete_dot_10_29 (by decide +kernel)

theorem complete_dot_10_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 30 k) = (-94683523282288) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 30
    fullFactorRow10 fullFactorRow30 full_factor_row10_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_10_30 :
    IntegerResidualGenerated.H0.EntryIdentity 10 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 30
    (-181527332438635040) 13081690795888 (-94683523282288)
    (full_gram_row10_query 30) (full_residual_row10_query 30)
    complete_dot_10_30 (by decide +kernel)

theorem complete_dot_10_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 31 k) = 984636869278 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 31
    fullFactorRow10 fullFactorRow31 full_factor_row10_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_10_31 :
    IntegerResidualGenerated.H0.EntryIdentity 10 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 31
    1887770547152490 23756735839122 984636869278
    (full_gram_row10_query 31) (full_residual_row10_query 31)
    complete_dot_10_31 (by decide +kernel)

theorem complete_dot_10_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 32 k) = (-45535407019187) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 32
    fullFactorRow10 fullFactorRow32 full_factor_row10_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_10_32 :
    IntegerResidualGenerated.H0.EntryIdentity 10 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 32
    (-87300526805747190) 1066845145587 (-45535407019187)
    (full_gram_row10_query 32) (full_residual_row10_query 32)
    complete_dot_10_32 (by decide +kernel)

theorem complete_dot_10_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 10 k * IntegerResidualGenerated.H0.cnum 33 k) = 984645273957 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 10 33
    fullFactorRow10 fullFactorRow33 full_factor_row10_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_10_33 :
    IntegerResidualGenerated.H0.EntryIdentity 10 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 10 33
    1887770547152490 7643276855643 984645273957
    (full_gram_row10_query 33) (full_residual_row10_query 33)
    complete_dot_10_33 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_10_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 10 k) = 159745027571159 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 10
    fullFactorRow10 fullFactorRow10 full_factor_row10_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_10_10 :
    IntegerResidualGenerated.K0.EntryIdentity 10 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 10
    1160542665345899385 7219828403390058093 159745027571159
    (full_gram_row10_query 10) (full_residual_row10_query 10)
    complete_dot_10_10 (by decide +kernel)

theorem complete_dot_10_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 11 k) = 90385139319287 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 11
    fullFactorRow10 fullFactorRow11 full_factor_row10_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_10_11 :
    IntegerResidualGenerated.K0.EntryIdentity 10 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 11
    652560175251144105 (-13207482556851) 90385139319287
    (full_gram_row10_query 11) (full_residual_row10_query 11)
    complete_dot_10_11 (by decide +kernel)

theorem complete_dot_10_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 12 k) = (-65128769390289) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 12
    fullFactorRow10 fullFactorRow12 full_factor_row10_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_10_12 :
    IntegerResidualGenerated.K0.EntryIdentity 10 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 12
    (-470215009082123910) (-78314888925603) (-65128769390289)
    (full_gram_row10_query 12) (full_residual_row10_query 12)
    complete_dot_10_12 (by decide +kernel)

theorem complete_dot_10_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 13 k) = 30028037230770 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 13
    fullFactorRow10 fullFactorRow13 full_factor_row10_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_10_13 :
    IntegerResidualGenerated.K0.EntryIdentity 10 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 13
    216795638824744320 26383036304790 30028037230770
    (full_gram_row10_query 13) (full_residual_row10_query 13)
    complete_dot_10_13 (by decide +kernel)

theorem complete_dot_10_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 14 k) = 90385127674999 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 14
    fullFactorRow10 fullFactorRow14 full_factor_row10_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_10_14 :
    IntegerResidualGenerated.K0.EntryIdentity 10 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 14
    652560175251144105 70861633549773 90385127674999
    (full_gram_row10_query 14) (full_residual_row10_query 14)
    complete_dot_10_14 (by decide +kernel)

theorem complete_dot_10_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 15 k) = 30028041715138 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 15
    fullFactorRow10 fullFactorRow15 full_factor_row10_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_10_15 :
    IntegerResidualGenerated.K0.EntryIdentity 10 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 15
    216795638824744320 (-5993082703674) 30028041715138
    (full_gram_row10_query 15) (full_residual_row10_query 15)
    complete_dot_10_15 (by decide +kernel)

theorem complete_dot_10_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279391539264) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 16
    fullFactorRow10 fullFactorRow16 full_factor_row10_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_10_16 :
    IntegerResidualGenerated.K0.EntryIdentity 10 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 16
    (-637357154710120020) 12781486647072 (-88279391539264)
    (full_gram_row10_query 16) (full_residual_row10_query 16)
    complete_dot_10_16 (by decide +kernel)

theorem complete_dot_10_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 17 k) = 23843244672338 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 17
    fullFactorRow10 fullFactorRow17 full_factor_row10_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_10_17 :
    IntegerResidualGenerated.K0.EntryIdentity 10 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 17
    172142765725633560 (-48392106179274) 23843244672338
    (full_gram_row10_query 17) (full_residual_row10_query 17)
    complete_dot_10_17 (by decide +kernel)

theorem complete_dot_10_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 18 k) = 17551923975036 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 18
    fullFactorRow10 fullFactorRow18 full_factor_row10_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_10_18 :
    IntegerResidualGenerated.K0.EntryIdentity 10 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 18
    126720950987036340 44174018753172 17551923975036
    (full_gram_row10_query 18) (full_residual_row10_query 18)
    complete_dot_10_18 (by decide +kernel)

theorem complete_dot_10_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 19 k) = 23843240955461 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 19
    fullFactorRow10 fullFactorRow19 full_factor_row10_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_10_19 :
    IntegerResidualGenerated.K0.EntryIdentity 10 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 19
    172142765725633560 (-21557097970353) 23843240955461
    (full_gram_row10_query 19) (full_residual_row10_query 19)
    complete_dot_10_19 (by decide +kernel)

theorem complete_dot_10_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 20 k) = 23843239750530 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 20
    fullFactorRow10 fullFactorRow20 full_factor_row10_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_10_20 :
    IntegerResidualGenerated.K0.EntryIdentity 10 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 20
    172142765725633560 (-12857769669690) 23843239750530
    (full_gram_row10_query 20) (full_residual_row10_query 20)
    complete_dot_10_20 (by decide +kernel)

theorem complete_dot_10_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 21 k) = 17551926671395 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 21
    fullFactorRow10 fullFactorRow21 full_factor_row10_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_10_21 :
    IntegerResidualGenerated.K0.EntryIdentity 10 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 21
    126720950987036340 24706918846665 17551926671395
    (full_gram_row10_query 21) (full_residual_row10_query 21)
    complete_dot_10_21 (by decide +kernel)

theorem complete_dot_10_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 22 k) = 23843237675139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 22
    fullFactorRow10 fullFactorRow22 full_factor_row10_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_10_22 :
    IntegerResidualGenerated.K0.EntryIdentity 10 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 22
    172142765725633560 2126082236553 23843237675139
    (full_gram_row10_query 22) (full_residual_row10_query 22)
    complete_dot_10_22 (by decide +kernel)

theorem complete_dot_10_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279391539264) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 23
    fullFactorRow10 fullFactorRow23 full_factor_row10_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_10_23 :
    IntegerResidualGenerated.K0.EntryIdentity 10 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 23
    (-637357154710120020) 12781486647072 (-88279391539264)
    (full_gram_row10_query 23) (full_residual_row10_query 23)
    complete_dot_10_23 (by decide +kernel)

theorem complete_dot_10_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843244672338 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 24
    fullFactorRow10 fullFactorRow24 full_factor_row10_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_10_24 :
    IntegerResidualGenerated.K0.EntryIdentity 10 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 24
    172142765725633560 (-48392106179274) 23843244672338
    (full_gram_row10_query 24) (full_residual_row10_query 24)
    complete_dot_10_24 (by decide +kernel)

theorem complete_dot_10_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 25 k) = 17551923975036 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 25
    fullFactorRow10 fullFactorRow25 full_factor_row10_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_10_25 :
    IntegerResidualGenerated.K0.EntryIdentity 10 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 25
    126720950987036340 44174018753172 17551923975036
    (full_gram_row10_query 25) (full_residual_row10_query 25)
    complete_dot_10_25 (by decide +kernel)

theorem complete_dot_10_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843240955461 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 26
    fullFactorRow10 fullFactorRow26 full_factor_row10_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_10_26 :
    IntegerResidualGenerated.K0.EntryIdentity 10 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 26
    172142765725633560 (-21557097970353) 23843240955461
    (full_gram_row10_query 26) (full_residual_row10_query 26)
    complete_dot_10_26 (by decide +kernel)

theorem complete_dot_10_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843239750530 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 27
    fullFactorRow10 fullFactorRow27 full_factor_row10_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_10_27 :
    IntegerResidualGenerated.K0.EntryIdentity 10 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 27
    172142765725633560 (-12857769669690) 23843239750530
    (full_gram_row10_query 27) (full_residual_row10_query 27)
    complete_dot_10_27 (by decide +kernel)

theorem complete_dot_10_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 28 k) = 17551926671395 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 28
    fullFactorRow10 fullFactorRow28 full_factor_row10_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_10_28 :
    IntegerResidualGenerated.K0.EntryIdentity 10 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 28
    126720950987036340 24706918846665 17551926671395
    (full_gram_row10_query 28) (full_residual_row10_query 28)
    complete_dot_10_28 (by decide +kernel)

theorem complete_dot_10_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843237675139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 29
    fullFactorRow10 fullFactorRow29 full_factor_row10_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_10_29 :
    IntegerResidualGenerated.K0.EntryIdentity 10 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 29
    172142765725633560 2126082236553 23843237675139
    (full_gram_row10_query 29) (full_residual_row10_query 29)
    complete_dot_10_29 (by decide +kernel)

theorem complete_dot_10_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279391539264) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 30
    fullFactorRow10 fullFactorRow30 full_factor_row10_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_10_30 :
    IntegerResidualGenerated.K0.EntryIdentity 10 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 30
    (-637357154710120020) 12781486647072 (-88279391539264)
    (full_gram_row10_query 30) (full_residual_row10_query 30)
    complete_dot_10_30 (by decide +kernel)

theorem complete_dot_10_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843244672338 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 31
    fullFactorRow10 fullFactorRow31 full_factor_row10_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_10_31 :
    IntegerResidualGenerated.K0.EntryIdentity 10 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 31
    172142765725633560 (-48392106179274) 23843244672338
    (full_gram_row10_query 31) (full_residual_row10_query 31)
    complete_dot_10_31 (by decide +kernel)

theorem complete_dot_10_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 32 k) = 17551923975036 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 32
    fullFactorRow10 fullFactorRow32 full_factor_row10_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_10_32 :
    IntegerResidualGenerated.K0.EntryIdentity 10 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 32
    126720950987036340 44174018753172 17551923975036
    (full_gram_row10_query 32) (full_residual_row10_query 32)
    complete_dot_10_32 (by decide +kernel)

theorem complete_dot_10_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 10 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843240955461 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 10 33
    fullFactorRow10 fullFactorRow33 full_factor_row10_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_10_33 :
    IntegerResidualGenerated.K0.EntryIdentity 10 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 10 33
    172142765725633560 (-21557097970353) 23843240955461
    (full_gram_row10_query 33) (full_residual_row10_query 33)
    complete_dot_10_33 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
