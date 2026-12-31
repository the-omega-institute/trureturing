/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row07Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row07Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_07_07
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row09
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_07_07 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 7 k) = 538254949543536 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 7
    fullFactorRow07 fullFactorRow07 full_factor_row07_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_07_07 :
    IntegerResidualGenerated.H0.EntryIdentity 7 7 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 7
    1033860157683250755 1917230163433992264 538254949543536
    (full_gram_row07_query 7) (full_residual_row07_query 7)
    complete_dot_07_07 (by decide +kernel)

theorem complete_dot_07_08 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 8 k) = 18031328987267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 8
    fullFactorRow07 fullFactorRow08 full_factor_row07_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_07_08 :
    IntegerResidualGenerated.H0.EntryIdentity 7 8 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 8
    34569671460686817 (-10505030462667) 18031328987267
    (full_gram_row07_query 8) (full_residual_row07_query 8)
    complete_dot_07_08 (by decide +kernel)

theorem complete_dot_07_09 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 9 k) = 164242033275613 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 9
    fullFactorRow07 fullFactorRow09 full_factor_row07_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_07_09 :
    IntegerResidualGenerated.H0.EntryIdentity 7 9 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 9
    314885014005015168 23566976648787 164242033275613
    (full_gram_row07_query 9) (full_residual_row07_query 9)
    complete_dot_07_09 (by decide +kernel)

theorem complete_dot_07_10 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 10 k) = 164242052033265 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 10
    fullFactorRow07 fullFactorRow10 full_factor_row07_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_07_10 :
    IntegerResidualGenerated.H0.EntryIdentity 7 10 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 10
    314885014005015168 (-12395212523265) 164242052033265
    (full_gram_row07_query 10) (full_residual_row07_query 10)
    complete_dot_07_10 (by decide +kernel)

theorem complete_dot_07_11 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 11 k) = 345935822606011 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 11
    fullFactorRow07 fullFactorRow11 full_factor_row07_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_07_11 :
    IntegerResidualGenerated.H0.EntryIdentity 7 11 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 11
    663228514322475860 9286408964789 345935822606011
    (full_gram_row07_query 11) (full_residual_row07_query 11)
    complete_dot_07_11 (by decide +kernel)

theorem complete_dot_07_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 12 k) = 18031328987267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 12
    fullFactorRow07 fullFactorRow12 full_factor_row07_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_07_12 :
    IntegerResidualGenerated.H0.EntryIdentity 7 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 12
    34569671460686817 (-10505030462667) 18031328987267
    (full_gram_row07_query 12) (full_residual_row07_query 12)
    complete_dot_07_12 (by decide +kernel)

theorem complete_dot_07_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 13 k) = 164242033275613 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 13
    fullFactorRow07 fullFactorRow13 full_factor_row07_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_07_13 :
    IntegerResidualGenerated.H0.EntryIdentity 7 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 13
    314885014005015168 23566976648787 164242033275613
    (full_gram_row07_query 13) (full_residual_row07_query 13)
    complete_dot_07_13 (by decide +kernel)

theorem complete_dot_07_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 14 k) = 164242052033265 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 14
    fullFactorRow07 fullFactorRow14 full_factor_row07_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_07_14 :
    IntegerResidualGenerated.H0.EntryIdentity 7 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 14
    314885014005015168 (-12395212523265) 164242052033265
    (full_gram_row07_query 14) (full_residual_row07_query 14)
    complete_dot_07_14 (by decide +kernel)

theorem complete_dot_07_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 15 k) = 345935822606011 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 15
    fullFactorRow07 fullFactorRow15 full_factor_row07_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_07_15 :
    IntegerResidualGenerated.H0.EntryIdentity 7 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 15
    663228514322475860 9286408964789 345935822606011
    (full_gram_row07_query 15) (full_residual_row07_query 15)
    complete_dot_07_15 (by decide +kernel)

theorem complete_dot_07_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 16 k) = (-94683521063689) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 16
    fullFactorRow07 fullFactorRow16 full_factor_row07_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_07_16 :
    IntegerResidualGenerated.H0.EntryIdentity 7 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 16
    (-181527332438635040) 8828190574489 (-94683521063689)
    (full_gram_row07_query 16) (full_residual_row07_query 16)
    complete_dot_07_16 (by decide +kernel)

theorem complete_dot_07_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 17 k) = 984645199793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 17
    fullFactorRow07 fullFactorRow17 full_factor_row07_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_07_17 :
    IntegerResidualGenerated.H0.EntryIdentity 7 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 17
    1887770547152490 7785464150607 984645199793
    (full_gram_row07_query 17) (full_residual_row07_query 17)
    complete_dot_07_17 (by decide +kernel)

theorem complete_dot_07_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 18 k) = 984648801444 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 18
    fullFactorRow07 fullFactorRow18 full_factor_row07_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_07_18 :
    IntegerResidualGenerated.H0.EntryIdentity 7 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 18
    1887770547152490 880375251756 984648801444
    (full_gram_row07_query 18) (full_residual_row07_query 18)
    complete_dot_07_18 (by decide +kernel)

theorem complete_dot_07_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 19 k) = (-45535395695406) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 19
    fullFactorRow07 fullFactorRow19 full_factor_row07_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_07_19 :
    IntegerResidualGenerated.H0.EntryIdentity 7 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 19
    (-87300526805747190) (-20643119111394) (-45535395695406)
    (full_gram_row07_query 19) (full_residual_row07_query 19)
    complete_dot_07_19 (by decide +kernel)

theorem complete_dot_07_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 20 k) = (-45535390056052) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 20
    fullFactorRow07 fullFactorRow20 full_factor_row07_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_07_20 :
    IntegerResidualGenerated.H0.EntryIdentity 7 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 20
    (-87300526805747190) (-31454894239548) (-45535390056052)
    (full_gram_row07_query 20) (full_residual_row07_query 20)
    complete_dot_07_20 (by decide +kernel)

theorem complete_dot_07_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 21 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 21
    fullFactorRow07 fullFactorRow21 full_factor_row07_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_07_21 :
    IntegerResidualGenerated.H0.EntryIdentity 7 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 21
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 21) (full_residual_row07_query 21)
    complete_dot_07_21 (by decide +kernel)

theorem complete_dot_07_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 22 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 22
    fullFactorRow07 fullFactorRow22 full_factor_row07_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_07_22 :
    IntegerResidualGenerated.H0.EntryIdentity 7 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 22
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 22) (full_residual_row07_query 22)
    complete_dot_07_22 (by decide +kernel)

theorem complete_dot_07_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 23 k) = (-94683521063689) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 23
    fullFactorRow07 fullFactorRow23 full_factor_row07_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_07_23 :
    IntegerResidualGenerated.H0.EntryIdentity 7 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 23
    (-181527332438635040) 8828190574489 (-94683521063689)
    (full_gram_row07_query 23) (full_residual_row07_query 23)
    complete_dot_07_23 (by decide +kernel)

theorem complete_dot_07_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 24 k) = 984645199793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 24
    fullFactorRow07 fullFactorRow24 full_factor_row07_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_07_24 :
    IntegerResidualGenerated.H0.EntryIdentity 7 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 24
    1887770547152490 7785464150607 984645199793
    (full_gram_row07_query 24) (full_residual_row07_query 24)
    complete_dot_07_24 (by decide +kernel)

theorem complete_dot_07_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 25 k) = 984648801444 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 25
    fullFactorRow07 fullFactorRow25 full_factor_row07_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_07_25 :
    IntegerResidualGenerated.H0.EntryIdentity 7 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 25
    1887770547152490 880375251756 984648801444
    (full_gram_row07_query 25) (full_residual_row07_query 25)
    complete_dot_07_25 (by decide +kernel)

theorem complete_dot_07_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 26 k) = (-45535395695406) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 26
    fullFactorRow07 fullFactorRow26 full_factor_row07_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_07_26 :
    IntegerResidualGenerated.H0.EntryIdentity 7 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 26
    (-87300526805747190) (-20643119111394) (-45535395695406)
    (full_gram_row07_query 26) (full_residual_row07_query 26)
    complete_dot_07_26 (by decide +kernel)

theorem complete_dot_07_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 27 k) = (-45535390056052) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 27
    fullFactorRow07 fullFactorRow27 full_factor_row07_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_07_27 :
    IntegerResidualGenerated.H0.EntryIdentity 7 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 27
    (-87300526805747190) (-31454894239548) (-45535390056052)
    (full_gram_row07_query 27) (full_residual_row07_query 27)
    complete_dot_07_27 (by decide +kernel)

theorem complete_dot_07_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 28 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 28
    fullFactorRow07 fullFactorRow28 full_factor_row07_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_07_28 :
    IntegerResidualGenerated.H0.EntryIdentity 7 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 28
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 28) (full_residual_row07_query 28)
    complete_dot_07_28 (by decide +kernel)

theorem complete_dot_07_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 29 k) = 984649772147 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 29
    fullFactorRow07 fullFactorRow29 full_factor_row07_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_07_29 :
    IntegerResidualGenerated.H0.EntryIdentity 7 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 29
    1887770547152490 (-980657510547) 984649772147
    (full_gram_row07_query 29) (full_residual_row07_query 29)
    complete_dot_07_29 (by decide +kernel)

theorem complete_dot_07_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 7 k * IntegerResidualGenerated.H0.cnum 30 k) = (-94683521063689) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 7 30
    fullFactorRow07 fullFactorRow30 full_factor_row07_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_07_30 :
    IntegerResidualGenerated.H0.EntryIdentity 7 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 7 30
    (-181527332438635040) 8828190574489 (-94683521063689)
    (full_gram_row07_query 30) (full_residual_row07_query 30)
    complete_dot_07_30 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_07_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 7 k) = 159745033202787 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 7
    fullFactorRow07 fullFactorRow07 full_factor_row07_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_07_07 :
    IntegerResidualGenerated.K0.EntryIdentity 7 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 7
    1160542665345899385 7219787744314277649 159745033202787
    (full_gram_row07_query 7) (full_residual_row07_query 7)
    complete_dot_07_07 (by decide +kernel)

theorem complete_dot_07_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 8 k) = (-65128776766215) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 8
    fullFactorRow07 fullFactorRow08 full_factor_row07_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_07_08 :
    IntegerResidualGenerated.K0.EntryIdentity 7 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 8
    (-470215009082123910) (-25062377540805) (-65128776766215)
    (full_gram_row07_query 8) (full_residual_row07_query 8)
    complete_dot_07_08 (by decide +kernel)

theorem complete_dot_07_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 9 k) = 30028047292167 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 9
    fullFactorRow07 fullFactorRow09 full_factor_row07_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_07_09 :
    IntegerResidualGenerated.K0.EntryIdentity 7 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 9
    216795638824744320 (-46257966098091) 30028047292167
    (full_gram_row07_query 9) (full_residual_row07_query 9)
    complete_dot_07_09 (by decide +kernel)

theorem complete_dot_07_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 10 k) = 30028038723032 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 10
    fullFactorRow07 fullFactorRow10 full_factor_row07_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_07_10 :
    IntegerResidualGenerated.K0.EntryIdentity 7 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 10
    216795638824744320 15609243408264 30028038723032
    (full_gram_row07_query 10) (full_residual_row07_query 10)
    complete_dot_07_10 (by decide +kernel)

theorem complete_dot_07_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 11 k) = 90385127881999 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 11
    fullFactorRow07 fullFactorRow11 full_factor_row07_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_07_11 :
    IntegerResidualGenerated.K0.EntryIdentity 7 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 11
    652560175251144105 69367140538773 90385127881999
    (full_gram_row07_query 11) (full_residual_row07_query 11)
    complete_dot_07_11 (by decide +kernel)

theorem complete_dot_07_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 12 k) = (-65128776766215) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 12
    fullFactorRow07 fullFactorRow12 full_factor_row07_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_07_12 :
    IntegerResidualGenerated.K0.EntryIdentity 7 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 12
    (-470215009082123910) (-25062377540805) (-65128776766215)
    (full_gram_row07_query 12) (full_residual_row07_query 12)
    complete_dot_07_12 (by decide +kernel)

theorem complete_dot_07_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 13 k) = 30028047292167 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 13
    fullFactorRow07 fullFactorRow13 full_factor_row07_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_07_13 :
    IntegerResidualGenerated.K0.EntryIdentity 7 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 13
    216795638824744320 (-46257966098091) 30028047292167
    (full_gram_row07_query 13) (full_residual_row07_query 13)
    complete_dot_07_13 (by decide +kernel)

theorem complete_dot_07_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 14 k) = 30028038723032 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 14
    fullFactorRow07 fullFactorRow14 full_factor_row07_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_07_14 :
    IntegerResidualGenerated.K0.EntryIdentity 7 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 14
    216795638824744320 15609243408264 30028038723032
    (full_gram_row07_query 14) (full_residual_row07_query 14)
    complete_dot_07_14 (by decide +kernel)

theorem complete_dot_07_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 15 k) = 90385127881999 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 15
    fullFactorRow07 fullFactorRow15 full_factor_row07_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_07_15 :
    IntegerResidualGenerated.K0.EntryIdentity 7 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 15
    652560175251144105 69367140538773 90385127881999
    (full_gram_row07_query 15) (full_residual_row07_query 15)
    complete_dot_07_15 (by decide +kernel)

theorem complete_dot_07_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279387109439) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 16
    fullFactorRow07 fullFactorRow16 full_factor_row07_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_07_16 :
    IntegerResidualGenerated.K0.EntryIdentity 7 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 16
    (-637357154710120020) (-19200844282653) (-88279387109439)
    (full_gram_row07_query 16) (full_residual_row07_query 16)
    complete_dot_07_16 (by decide +kernel)

theorem complete_dot_07_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 17 k) = 23843236592058 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 17
    fullFactorRow07 fullFactorRow17 full_factor_row07_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_07_17 :
    IntegerResidualGenerated.K0.EntryIdentity 7 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 17
    172142765725633560 9945681197166 23843236592058
    (full_gram_row07_query 17) (full_residual_row07_query 17)
    complete_dot_07_17 (by decide +kernel)

theorem complete_dot_07_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 18 k) = 23843236208553 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 18
    fullFactorRow07 fullFactorRow18 full_factor_row07_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_07_18 :
    IntegerResidualGenerated.K0.EntryIdentity 7 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 18
    172142765725633560 12714500241531 23843236208553
    (full_gram_row07_query 18) (full_residual_row07_query 18)
    complete_dot_07_18 (by decide +kernel)

theorem complete_dot_07_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 19 k) = 17551925337220 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 19
    fullFactorRow07 fullFactorRow19 full_factor_row07_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_07_19 :
    IntegerResidualGenerated.K0.EntryIdentity 7 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 19
    126720950987036340 34339359488940 17551925337220
    (full_gram_row07_query 19) (full_residual_row07_query 19)
    complete_dot_07_19 (by decide +kernel)

theorem complete_dot_07_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 20 k) = 17551932168149 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 20
    fullFactorRow07 fullFactorRow20 full_factor_row07_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_07_20 :
    IntegerResidualGenerated.K0.EntryIdentity 7 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 20
    126720950987036340 (-14978397270177) 17551932168149
    (full_gram_row07_query 20) (full_residual_row07_query 20)
    complete_dot_07_20 (by decide +kernel)

theorem complete_dot_07_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 21 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 21
    fullFactorRow07 fullFactorRow21 full_factor_row07_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_07_21 :
    IntegerResidualGenerated.K0.EntryIdentity 7 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 21
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 21) (full_residual_row07_query 21)
    complete_dot_07_21 (by decide +kernel)

theorem complete_dot_07_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 22 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 22
    fullFactorRow07 fullFactorRow22 full_factor_row07_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_07_22 :
    IntegerResidualGenerated.K0.EntryIdentity 7 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 22
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 22) (full_residual_row07_query 22)
    complete_dot_07_22 (by decide +kernel)

theorem complete_dot_07_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279387109439) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 23
    fullFactorRow07 fullFactorRow23 full_factor_row07_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_07_23 :
    IntegerResidualGenerated.K0.EntryIdentity 7 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 23
    (-637357154710120020) (-19200844282653) (-88279387109439)
    (full_gram_row07_query 23) (full_residual_row07_query 23)
    complete_dot_07_23 (by decide +kernel)

theorem complete_dot_07_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843236592058 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 24
    fullFactorRow07 fullFactorRow24 full_factor_row07_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_07_24 :
    IntegerResidualGenerated.K0.EntryIdentity 7 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 24
    172142765725633560 9945681197166 23843236592058
    (full_gram_row07_query 24) (full_residual_row07_query 24)
    complete_dot_07_24 (by decide +kernel)

theorem complete_dot_07_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843236208553 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 25
    fullFactorRow07 fullFactorRow25 full_factor_row07_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_07_25 :
    IntegerResidualGenerated.K0.EntryIdentity 7 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 25
    172142765725633560 12714500241531 23843236208553
    (full_gram_row07_query 25) (full_residual_row07_query 25)
    complete_dot_07_25 (by decide +kernel)

theorem complete_dot_07_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 26 k) = 17551925337220 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 26
    fullFactorRow07 fullFactorRow26 full_factor_row07_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_07_26 :
    IntegerResidualGenerated.K0.EntryIdentity 7 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 26
    126720950987036340 34339359488940 17551925337220
    (full_gram_row07_query 26) (full_residual_row07_query 26)
    complete_dot_07_26 (by decide +kernel)

theorem complete_dot_07_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 27 k) = 17551932168149 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 27
    fullFactorRow07 fullFactorRow27 full_factor_row07_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_07_27 :
    IntegerResidualGenerated.K0.EntryIdentity 7 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 27
    126720950987036340 (-14978397270177) 17551932168149
    (full_gram_row07_query 27) (full_residual_row07_query 27)
    complete_dot_07_27 (by decide +kernel)

theorem complete_dot_07_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 28
    fullFactorRow07 fullFactorRow28 full_factor_row07_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_07_28 :
    IntegerResidualGenerated.K0.EntryIdentity 7 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 28
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 28) (full_residual_row07_query 28)
    complete_dot_07_28 (by decide +kernel)

theorem complete_dot_07_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843238079808 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 29
    fullFactorRow07 fullFactorRow29 full_factor_row07_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_07_29 :
    IntegerResidualGenerated.K0.EntryIdentity 7 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 29
    172142765725633560 (-795536083584) 23843238079808
    (full_gram_row07_query 29) (full_residual_row07_query 29)
    complete_dot_07_29 (by decide +kernel)

theorem complete_dot_07_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 7 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279387109439) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 7 30
    fullFactorRow07 fullFactorRow30 full_factor_row07_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_07_30 :
    IntegerResidualGenerated.K0.EntryIdentity 7 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 7 30
    (-637357154710120020) (-19200844282653) (-88279387109439)
    (full_gram_row07_query 30) (full_residual_row07_query 30)
    complete_dot_07_30 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
