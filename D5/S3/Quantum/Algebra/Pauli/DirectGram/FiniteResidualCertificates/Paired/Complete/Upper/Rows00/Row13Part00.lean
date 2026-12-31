/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row13Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row13Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_13_13
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_13_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 13 k) = 538254957996875 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 13
    fullFactorRow13 fullFactorRow13 full_factor_row13_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_13_13 :
    IntegerResidualGenerated.H0.EntryIdentity 13 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 13
    1033860157683250755 1917213956684008125 538254957996875
    (full_gram_row13_query 13) (full_residual_row13_query 13)
    complete_dot_13_13 (by decide +kernel)

theorem complete_dot_13_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 14 k) = 345935820842318 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 14
    fullFactorRow13 fullFactorRow14 full_factor_row13_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_13_14 :
    IntegerResidualGenerated.H0.EntryIdentity 13 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 14
    663228514322475860 12667762948082 345935820842318
    (full_gram_row13_query 14) (full_residual_row13_query 14)
    complete_dot_13_14 (by decide +kernel)

theorem complete_dot_13_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 15 k) = 345935824661426 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 15
    fullFactorRow13 fullFactorRow15 full_factor_row13_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_13_15 :
    IntegerResidualGenerated.H0.EntryIdentity 13 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 15
    663228514322475860 5345765271374 345935824661426
    (full_gram_row13_query 15) (full_residual_row13_query 15)
    complete_dot_13_15 (by decide +kernel)

theorem complete_dot_13_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 16 k) = (-94683516885669) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 16
    fullFactorRow13 fullFactorRow16 full_factor_row13_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_13_16 :
    IntegerResidualGenerated.H0.EntryIdentity 13 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 16
    (-181527332438635040) 818086452469 (-94683516885669)
    (full_gram_row13_query 16) (full_residual_row13_query 16)
    complete_dot_13_16 (by decide +kernel)

theorem complete_dot_13_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 17 k) = (-45535402804137) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 17
    fullFactorRow13 fullFactorRow17 full_factor_row13_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_13_17 :
    IntegerResidualGenerated.H0.EntryIdentity 13 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 17
    (-87300526805747190) (-7014252929463) (-45535402804137)
    (full_gram_row13_query 17) (full_residual_row13_query 17)
    complete_dot_13_17 (by decide +kernel)

theorem complete_dot_13_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 18 k) = 984648522541 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 18
    fullFactorRow13 fullFactorRow18 full_factor_row13_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_13_18 :
    IntegerResidualGenerated.H0.EntryIdentity 13 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 18
    1887770547152490 1415088362259 984648522541
    (full_gram_row13_query 18) (full_residual_row13_query 18)
    complete_dot_13_18 (by decide +kernel)

theorem complete_dot_13_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 19 k) = 984653029221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 19
    fullFactorRow13 fullFactorRow19 full_factor_row13_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_13_19 :
    IntegerResidualGenerated.H0.EntryIdentity 13 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 19
    1887770547152490 (-7225123040421) 984653029221
    (full_gram_row13_query 19) (full_residual_row13_query 19)
    complete_dot_13_19 (by decide +kernel)

theorem complete_dot_13_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 20 k) = 984660796436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 20
    fullFactorRow13 fullFactorRow20 full_factor_row13_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_13_20 :
    IntegerResidualGenerated.H0.EntryIdentity 13 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 20
    1887770547152490 (-22116435405636) 984660796436
    (full_gram_row13_query 20) (full_residual_row13_query 20)
    complete_dot_13_20 (by decide +kernel)

theorem complete_dot_13_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 21 k) = 984652765662 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 21
    fullFactorRow13 fullFactorRow21 full_factor_row13_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_13_21 :
    IntegerResidualGenerated.H0.EntryIdentity 13 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 21
    1887770547152490 (-6719827462062) 984652765662
    (full_gram_row13_query 21) (full_residual_row13_query 21)
    complete_dot_13_21 (by decide +kernel)

theorem complete_dot_13_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 22 k) = (-45535410369938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 22
    fullFactorRow13 fullFactorRow22 full_factor_row13_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_13_22 :
    IntegerResidualGenerated.H0.EntryIdentity 13 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 22
    (-87300526805747190) 7490908313538 (-45535410369938)
    (full_gram_row13_query 22) (full_residual_row13_query 22)
    complete_dot_13_22 (by decide +kernel)

theorem complete_dot_13_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 23 k) = (-94683516885669) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 23
    fullFactorRow13 fullFactorRow23 full_factor_row13_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_13_23 :
    IntegerResidualGenerated.H0.EntryIdentity 13 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 23
    (-181527332438635040) 818086452469 (-94683516885669)
    (full_gram_row13_query 23) (full_residual_row13_query 23)
    complete_dot_13_23 (by decide +kernel)

theorem complete_dot_13_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 24 k) = (-45535402804137) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 24
    fullFactorRow13 fullFactorRow24 full_factor_row13_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_13_24 :
    IntegerResidualGenerated.H0.EntryIdentity 13 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 24
    (-87300526805747190) (-7014252929463) (-45535402804137)
    (full_gram_row13_query 24) (full_residual_row13_query 24)
    complete_dot_13_24 (by decide +kernel)

theorem complete_dot_13_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 25 k) = 984648522541 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 25
    fullFactorRow13 fullFactorRow25 full_factor_row13_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_13_25 :
    IntegerResidualGenerated.H0.EntryIdentity 13 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 25
    1887770547152490 1415088362259 984648522541
    (full_gram_row13_query 25) (full_residual_row13_query 25)
    complete_dot_13_25 (by decide +kernel)

theorem complete_dot_13_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 26 k) = 984653029221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 26
    fullFactorRow13 fullFactorRow26 full_factor_row13_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_13_26 :
    IntegerResidualGenerated.H0.EntryIdentity 13 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 26
    1887770547152490 (-7225123040421) 984653029221
    (full_gram_row13_query 26) (full_residual_row13_query 26)
    complete_dot_13_26 (by decide +kernel)

theorem complete_dot_13_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 27 k) = 984660796436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 27
    fullFactorRow13 fullFactorRow27 full_factor_row13_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_13_27 :
    IntegerResidualGenerated.H0.EntryIdentity 13 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 27
    1887770547152490 (-22116435405636) 984660796436
    (full_gram_row13_query 27) (full_residual_row13_query 27)
    complete_dot_13_27 (by decide +kernel)

theorem complete_dot_13_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 28 k) = 984652765662 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 28
    fullFactorRow13 fullFactorRow28 full_factor_row13_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_13_28 :
    IntegerResidualGenerated.H0.EntryIdentity 13 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 28
    1887770547152490 (-6719827462062) 984652765662
    (full_gram_row13_query 28) (full_residual_row13_query 28)
    complete_dot_13_28 (by decide +kernel)

theorem complete_dot_13_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 29 k) = (-45535410369938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 29
    fullFactorRow13 fullFactorRow29 full_factor_row13_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_13_29 :
    IntegerResidualGenerated.H0.EntryIdentity 13 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 29
    (-87300526805747190) 7490908313538 (-45535410369938)
    (full_gram_row13_query 29) (full_residual_row13_query 29)
    complete_dot_13_29 (by decide +kernel)

theorem complete_dot_13_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 30 k) = (-94683516885669) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 30
    fullFactorRow13 fullFactorRow30 full_factor_row13_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_13_30 :
    IntegerResidualGenerated.H0.EntryIdentity 13 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 30
    (-181527332438635040) 818086452469 (-94683516885669)
    (full_gram_row13_query 30) (full_residual_row13_query 30)
    complete_dot_13_30 (by decide +kernel)

theorem complete_dot_13_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 31 k) = (-45535402804137) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 31
    fullFactorRow13 fullFactorRow31 full_factor_row13_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_13_31 :
    IntegerResidualGenerated.H0.EntryIdentity 13 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 31
    (-87300526805747190) (-7014252929463) (-45535402804137)
    (full_gram_row13_query 31) (full_residual_row13_query 31)
    complete_dot_13_31 (by decide +kernel)

theorem complete_dot_13_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 32 k) = 984648522541 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 32
    fullFactorRow13 fullFactorRow32 full_factor_row13_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_13_32 :
    IntegerResidualGenerated.H0.EntryIdentity 13 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 32
    1887770547152490 1415088362259 984648522541
    (full_gram_row13_query 32) (full_residual_row13_query 32)
    complete_dot_13_32 (by decide +kernel)

theorem complete_dot_13_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 33 k) = 984653029221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 33
    fullFactorRow13 fullFactorRow33 full_factor_row13_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_13_33 :
    IntegerResidualGenerated.H0.EntryIdentity 13 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 33
    1887770547152490 (-7225123040421) 984653029221
    (full_gram_row13_query 33) (full_residual_row13_query 33)
    complete_dot_13_33 (by decide +kernel)

theorem complete_dot_13_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 34 k) = 984660796436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 34
    fullFactorRow13 fullFactorRow34 full_factor_row13_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_13_34 :
    IntegerResidualGenerated.H0.EntryIdentity 13 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 34
    1887770547152490 (-22116435405636) 984660796436
    (full_gram_row13_query 34) (full_residual_row13_query 34)
    complete_dot_13_34 (by decide +kernel)

theorem complete_dot_13_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 35 k) = 984652765662 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 35
    fullFactorRow13 fullFactorRow35 full_factor_row13_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_13_35 :
    IntegerResidualGenerated.H0.EntryIdentity 13 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 35
    1887770547152490 (-6719827462062) 984652765662
    (full_gram_row13_query 35) (full_residual_row13_query 35)
    complete_dot_13_35 (by decide +kernel)

theorem complete_dot_13_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 13 k * IntegerResidualGenerated.H0.cnum 36 k) = (-45535410369938) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 13 36
    fullFactorRow13 fullFactorRow36 full_factor_row13_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_13_36 :
    IntegerResidualGenerated.H0.EntryIdentity 13 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 13 36
    (-87300526805747190) 7490908313538 (-45535410369938)
    (full_gram_row13_query 36) (full_residual_row13_query 36)
    complete_dot_13_36 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_13_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 13 k) = 159745028953074 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 13
    fullFactorRow13 fullFactorRow13 full_factor_row13_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_13_13 :
    IntegerResidualGenerated.K0.EntryIdentity 13 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 13
    1160542665345899385 7219818426277452798 159745028953074
    (full_gram_row13_query 13) (full_residual_row13_query 13)
    complete_dot_13_13 (by decide +kernel)

theorem complete_dot_13_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 14 k) = 90385136236457 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 14
    fullFactorRow13 fullFactorRow14 full_factor_row13_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_13_14 :
    IntegerResidualGenerated.K0.EntryIdentity 13 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 14
    652560175251144105 9049850240739 90385136236457
    (full_gram_row13_query 14) (full_residual_row13_query 14)
    complete_dot_13_14 (by decide +kernel)

theorem complete_dot_13_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 15 k) = 90385136266278 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 15
    fullFactorRow13 fullFactorRow15 full_factor_row13_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_13_15 :
    IntegerResidualGenerated.K0.EntryIdentity 13 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 15
    652560175251144105 8834549390106 90385136266278
    (full_gram_row13_query 15) (full_residual_row13_query 15)
    complete_dot_13_15 (by decide +kernel)

theorem complete_dot_13_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279383896678) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 16
    fullFactorRow13 fullFactorRow16 full_factor_row13_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_13_16 :
    IntegerResidualGenerated.K0.EntryIdentity 13 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 16
    (-637357154710120020) (-42396249405906) (-88279383896678)
    (full_gram_row13_query 16) (full_residual_row13_query 16)
    complete_dot_13_16 (by decide +kernel)

theorem complete_dot_13_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 17 k) = 17551925712267 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 17
    fullFactorRow13 fullFactorRow17 full_factor_row13_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_13_17 :
    IntegerResidualGenerated.K0.EntryIdentity 13 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 17
    126720950987036340 31631605284609 17551925712267
    (full_gram_row13_query 17) (full_residual_row13_query 17)
    complete_dot_13_17 (by decide +kernel)

theorem complete_dot_13_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 18 k) = 23843241483495 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 18
    fullFactorRow13 fullFactorRow18 full_factor_row13_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_13_18 :
    IntegerResidualGenerated.K0.EntryIdentity 13 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 18
    172142765725633560 (-25369383586635) 23843241483495
    (full_gram_row13_query 18) (full_residual_row13_query 18)
    complete_dot_13_18 (by decide +kernel)

theorem complete_dot_13_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 19 k) = 23843236195720 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 19
    fullFactorRow13 fullFactorRow19 full_factor_row13_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_13_19 :
    IntegerResidualGenerated.K0.EntryIdentity 13 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 19
    172142765725633560 12807151588440 23843236195720
    (full_gram_row13_query 19) (full_residual_row13_query 19)
    complete_dot_13_19 (by decide +kernel)

theorem complete_dot_13_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 20 k) = 23843237487502 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 20
    fullFactorRow13 fullFactorRow20 full_factor_row13_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_13_20 :
    IntegerResidualGenerated.K0.EntryIdentity 13 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 20
    172142765725633560 3480778782954 23843237487502
    (full_gram_row13_query 20) (full_residual_row13_query 20)
    complete_dot_13_20 (by decide +kernel)

theorem complete_dot_13_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 21 k) = 23843240407811 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 21
    fullFactorRow13 fullFactorRow21 full_factor_row13_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_13_21 :
    IntegerResidualGenerated.K0.EntryIdentity 13 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 21
    172142765725633560 (-17603189286903) 23843240407811
    (full_gram_row13_query 21) (full_residual_row13_query 21)
    complete_dot_13_21 (by decide +kernel)

theorem complete_dot_13_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 22 k) = 17551931767909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 22
    fullFactorRow13 fullFactorRow22 full_factor_row13_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_13_22 :
    IntegerResidualGenerated.K0.EntryIdentity 13 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 22
    126720950987036340 (-12088755324657) 17551931767909
    (full_gram_row13_query 22) (full_residual_row13_query 22)
    complete_dot_13_22 (by decide +kernel)

theorem complete_dot_13_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279383896678) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 23
    fullFactorRow13 fullFactorRow23 full_factor_row13_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_13_23 :
    IntegerResidualGenerated.K0.EntryIdentity 13 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 23
    (-637357154710120020) (-42396249405906) (-88279383896678)
    (full_gram_row13_query 23) (full_residual_row13_query 23)
    complete_dot_13_23 (by decide +kernel)

theorem complete_dot_13_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 24 k) = 17551925712267 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 24
    fullFactorRow13 fullFactorRow24 full_factor_row13_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_13_24 :
    IntegerResidualGenerated.K0.EntryIdentity 13 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 24
    126720950987036340 31631605284609 17551925712267
    (full_gram_row13_query 24) (full_residual_row13_query 24)
    complete_dot_13_24 (by decide +kernel)

theorem complete_dot_13_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843241483495 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 25
    fullFactorRow13 fullFactorRow25 full_factor_row13_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_13_25 :
    IntegerResidualGenerated.K0.EntryIdentity 13 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 25
    172142765725633560 (-25369383586635) 23843241483495
    (full_gram_row13_query 25) (full_residual_row13_query 25)
    complete_dot_13_25 (by decide +kernel)

theorem complete_dot_13_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843236195720 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 26
    fullFactorRow13 fullFactorRow26 full_factor_row13_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_13_26 :
    IntegerResidualGenerated.K0.EntryIdentity 13 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 26
    172142765725633560 12807151588440 23843236195720
    (full_gram_row13_query 26) (full_residual_row13_query 26)
    complete_dot_13_26 (by decide +kernel)

theorem complete_dot_13_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843237487502 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 27
    fullFactorRow13 fullFactorRow27 full_factor_row13_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_13_27 :
    IntegerResidualGenerated.K0.EntryIdentity 13 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 27
    172142765725633560 3480778782954 23843237487502
    (full_gram_row13_query 27) (full_residual_row13_query 27)
    complete_dot_13_27 (by decide +kernel)

theorem complete_dot_13_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843240407811 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 28
    fullFactorRow13 fullFactorRow28 full_factor_row13_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_13_28 :
    IntegerResidualGenerated.K0.EntryIdentity 13 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 28
    172142765725633560 (-17603189286903) 23843240407811
    (full_gram_row13_query 28) (full_residual_row13_query 28)
    complete_dot_13_28 (by decide +kernel)

theorem complete_dot_13_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 29 k) = 17551931767909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 29
    fullFactorRow13 fullFactorRow29 full_factor_row13_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_13_29 :
    IntegerResidualGenerated.K0.EntryIdentity 13 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 29
    126720950987036340 (-12088755324657) 17551931767909
    (full_gram_row13_query 29) (full_residual_row13_query 29)
    complete_dot_13_29 (by decide +kernel)

theorem complete_dot_13_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279383896678) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 30
    fullFactorRow13 fullFactorRow30 full_factor_row13_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_13_30 :
    IntegerResidualGenerated.K0.EntryIdentity 13 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 30
    (-637357154710120020) (-42396249405906) (-88279383896678)
    (full_gram_row13_query 30) (full_residual_row13_query 30)
    complete_dot_13_30 (by decide +kernel)

theorem complete_dot_13_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 31 k) = 17551925712267 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 31
    fullFactorRow13 fullFactorRow31 full_factor_row13_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_13_31 :
    IntegerResidualGenerated.K0.EntryIdentity 13 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 31
    126720950987036340 31631605284609 17551925712267
    (full_gram_row13_query 31) (full_residual_row13_query 31)
    complete_dot_13_31 (by decide +kernel)

theorem complete_dot_13_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843241483495 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 32
    fullFactorRow13 fullFactorRow32 full_factor_row13_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_13_32 :
    IntegerResidualGenerated.K0.EntryIdentity 13 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 32
    172142765725633560 (-25369383586635) 23843241483495
    (full_gram_row13_query 32) (full_residual_row13_query 32)
    complete_dot_13_32 (by decide +kernel)

theorem complete_dot_13_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843236195720 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 33
    fullFactorRow13 fullFactorRow33 full_factor_row13_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_13_33 :
    IntegerResidualGenerated.K0.EntryIdentity 13 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 33
    172142765725633560 12807151588440 23843236195720
    (full_gram_row13_query 33) (full_residual_row13_query 33)
    complete_dot_13_33 (by decide +kernel)

theorem complete_dot_13_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843237487502 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 34
    fullFactorRow13 fullFactorRow34 full_factor_row13_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_13_34 :
    IntegerResidualGenerated.K0.EntryIdentity 13 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 34
    172142765725633560 3480778782954 23843237487502
    (full_gram_row13_query 34) (full_residual_row13_query 34)
    complete_dot_13_34 (by decide +kernel)

theorem complete_dot_13_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843240407811 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 35
    fullFactorRow13 fullFactorRow35 full_factor_row13_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_13_35 :
    IntegerResidualGenerated.K0.EntryIdentity 13 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 35
    172142765725633560 (-17603189286903) 23843240407811
    (full_gram_row13_query 35) (full_residual_row13_query 35)
    complete_dot_13_35 (by decide +kernel)

theorem complete_dot_13_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 13 k * IntegerResidualGenerated.K0.cnum 36 k) = 17551931767909 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 13 36
    fullFactorRow13 fullFactorRow36 full_factor_row13_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_13_36 :
    IntegerResidualGenerated.K0.EntryIdentity 13 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 13 36
    126720950987036340 (-12088755324657) 17551931767909
    (full_gram_row13_query 36) (full_residual_row13_query 36)
    complete_dot_13_36 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
