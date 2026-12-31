/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row14Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row14Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_14_14
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_14_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 14 k) = 538254970731077 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 14
    fullFactorRow14 fullFactorRow14 full_factor_row14_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_14_14 :
    IntegerResidualGenerated.H0.EntryIdentity 14 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 14
    1033860157683250755 1917189542659199523 538254970731077
    (full_gram_row14_query 14) (full_residual_row14_query 14)
    complete_dot_14_14 (by decide +kernel)

theorem complete_dot_14_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 15 k) = 345935840190584 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 15
    fullFactorRow14 fullFactorRow15 full_factor_row14_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_14_15 :
    IntegerResidualGenerated.H0.EntryIdentity 14 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 15
    663228514322475860 (-24426751975384) 345935840190584
    (full_gram_row14_query 15) (full_residual_row14_query 15)
    complete_dot_14_15 (by decide +kernel)

theorem complete_dot_14_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 16 k) = (-94683522801401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 16
    fullFactorRow14 fullFactorRow16 full_factor_row14_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_14_16 :
    IntegerResidualGenerated.H0.EntryIdentity 14 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 16
    (-181527332438635040) 12159733758601 (-94683522801401)
    (full_gram_row14_query 16) (full_residual_row14_query 16)
    complete_dot_14_16 (by decide +kernel)

theorem complete_dot_14_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 17 k) = 984639237778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 17
    fullFactorRow14 fullFactorRow17 full_factor_row14_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_14_17 :
    IntegerResidualGenerated.H0.EntryIdentity 14 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 17
    1887770547152490 19215845270622 984639237778
    (full_gram_row14_query 17) (full_residual_row14_query 17)
    complete_dot_14_17 (by decide +kernel)

theorem complete_dot_14_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 18 k) = (-45535408122091) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 18
    fullFactorRow14 fullFactorRow18 full_factor_row14_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_14_18 :
    IntegerResidualGenerated.H0.EntryIdentity 14 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 18
    (-87300526805747190) 3181333797291 (-45535408122091)
    (full_gram_row14_query 18) (full_residual_row14_query 18)
    complete_dot_14_18 (by decide +kernel)

theorem complete_dot_14_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 19 k) = 984644952887 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 19
    fullFactorRow14 fullFactorRow19 full_factor_row14_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_14_19 :
    IntegerResidualGenerated.H0.EntryIdentity 14 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 19
    1887770547152490 8258832580713 984644952887
    (full_gram_row14_query 19) (full_residual_row14_query 19)
    complete_dot_14_19 (by decide +kernel)

theorem complete_dot_14_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 20 k) = 984653455396 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 20
    fullFactorRow14 fullFactorRow20 full_factor_row14_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_14_20 :
    IntegerResidualGenerated.H0.EntryIdentity 14 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 20
    1887770547152490 (-8042186176596) 984653455396
    (full_gram_row14_query 20) (full_residual_row14_query 20)
    complete_dot_14_20 (by decide +kernel)

theorem complete_dot_14_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 21 k) = 984650962940 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 21
    fullFactorRow14 fullFactorRow21 full_factor_row14_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_14_21 :
    IntegerResidualGenerated.H0.EntryIdentity 14 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 21
    1887770547152490 (-3263647040940) 984650962940
    (full_gram_row14_query 21) (full_residual_row14_query 21)
    complete_dot_14_21 (by decide +kernel)

theorem complete_dot_14_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 22 k) = (-45535404951815) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 22
    fullFactorRow14 fullFactorRow22 full_factor_row14_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_14_22 :
    IntegerResidualGenerated.H0.EntryIdentity 14 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 22
    (-87300526805747190) (-2896722520185) (-45535404951815)
    (full_gram_row14_query 22) (full_residual_row14_query 22)
    complete_dot_14_22 (by decide +kernel)

theorem complete_dot_14_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 23 k) = (-94683522801401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 23
    fullFactorRow14 fullFactorRow23 full_factor_row14_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_14_23 :
    IntegerResidualGenerated.H0.EntryIdentity 14 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 23
    (-181527332438635040) 12159733758601 (-94683522801401)
    (full_gram_row14_query 23) (full_residual_row14_query 23)
    complete_dot_14_23 (by decide +kernel)

theorem complete_dot_14_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 24 k) = 984639237778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 24
    fullFactorRow14 fullFactorRow24 full_factor_row14_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_14_24 :
    IntegerResidualGenerated.H0.EntryIdentity 14 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 24
    1887770547152490 19215845270622 984639237778
    (full_gram_row14_query 24) (full_residual_row14_query 24)
    complete_dot_14_24 (by decide +kernel)

theorem complete_dot_14_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 25 k) = (-45535408122091) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 25
    fullFactorRow14 fullFactorRow25 full_factor_row14_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_14_25 :
    IntegerResidualGenerated.H0.EntryIdentity 14 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 25
    (-87300526805747190) 3181333797291 (-45535408122091)
    (full_gram_row14_query 25) (full_residual_row14_query 25)
    complete_dot_14_25 (by decide +kernel)

theorem complete_dot_14_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 26 k) = 984644952887 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 26
    fullFactorRow14 fullFactorRow26 full_factor_row14_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_14_26 :
    IntegerResidualGenerated.H0.EntryIdentity 14 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 26
    1887770547152490 8258832580713 984644952887
    (full_gram_row14_query 26) (full_residual_row14_query 26)
    complete_dot_14_26 (by decide +kernel)

theorem complete_dot_14_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 27 k) = 984653455396 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 27
    fullFactorRow14 fullFactorRow27 full_factor_row14_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_14_27 :
    IntegerResidualGenerated.H0.EntryIdentity 14 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 27
    1887770547152490 (-8042186176596) 984653455396
    (full_gram_row14_query 27) (full_residual_row14_query 27)
    complete_dot_14_27 (by decide +kernel)

theorem complete_dot_14_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 28 k) = 984650962940 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 28
    fullFactorRow14 fullFactorRow28 full_factor_row14_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_14_28 :
    IntegerResidualGenerated.H0.EntryIdentity 14 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 28
    1887770547152490 (-3263647040940) 984650962940
    (full_gram_row14_query 28) (full_residual_row14_query 28)
    complete_dot_14_28 (by decide +kernel)

theorem complete_dot_14_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 29 k) = (-45535404951815) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 29
    fullFactorRow14 fullFactorRow29 full_factor_row14_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_14_29 :
    IntegerResidualGenerated.H0.EntryIdentity 14 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 29
    (-87300526805747190) (-2896722520185) (-45535404951815)
    (full_gram_row14_query 29) (full_residual_row14_query 29)
    complete_dot_14_29 (by decide +kernel)

theorem complete_dot_14_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 30 k) = (-94683522801401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 30
    fullFactorRow14 fullFactorRow30 full_factor_row14_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_14_30 :
    IntegerResidualGenerated.H0.EntryIdentity 14 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 30
    (-181527332438635040) 12159733758601 (-94683522801401)
    (full_gram_row14_query 30) (full_residual_row14_query 30)
    complete_dot_14_30 (by decide +kernel)

theorem complete_dot_14_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 31 k) = 984639237778 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 31
    fullFactorRow14 fullFactorRow31 full_factor_row14_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_14_31 :
    IntegerResidualGenerated.H0.EntryIdentity 14 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 31
    1887770547152490 19215845270622 984639237778
    (full_gram_row14_query 31) (full_residual_row14_query 31)
    complete_dot_14_31 (by decide +kernel)

theorem complete_dot_14_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 32 k) = (-45535408122091) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 32
    fullFactorRow14 fullFactorRow32 full_factor_row14_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_14_32 :
    IntegerResidualGenerated.H0.EntryIdentity 14 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 32
    (-87300526805747190) 3181333797291 (-45535408122091)
    (full_gram_row14_query 32) (full_residual_row14_query 32)
    complete_dot_14_32 (by decide +kernel)

theorem complete_dot_14_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 33 k) = 984644952887 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 33
    fullFactorRow14 fullFactorRow33 full_factor_row14_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_14_33 :
    IntegerResidualGenerated.H0.EntryIdentity 14 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 33
    1887770547152490 8258832580713 984644952887
    (full_gram_row14_query 33) (full_residual_row14_query 33)
    complete_dot_14_33 (by decide +kernel)

theorem complete_dot_14_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 34 k) = 984653455396 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 34
    fullFactorRow14 fullFactorRow34 full_factor_row14_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_14_34 :
    IntegerResidualGenerated.H0.EntryIdentity 14 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 34
    1887770547152490 (-8042186176596) 984653455396
    (full_gram_row14_query 34) (full_residual_row14_query 34)
    complete_dot_14_34 (by decide +kernel)

theorem complete_dot_14_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 35 k) = 984650962940 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 35
    fullFactorRow14 fullFactorRow35 full_factor_row14_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_14_35 :
    IntegerResidualGenerated.H0.EntryIdentity 14 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 35
    1887770547152490 (-3263647040940) 984650962940
    (full_gram_row14_query 35) (full_residual_row14_query 35)
    complete_dot_14_35 (by decide +kernel)

theorem complete_dot_14_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 36 k) = (-45535404951815) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 36
    fullFactorRow14 fullFactorRow36 full_factor_row14_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_14_36 :
    IntegerResidualGenerated.H0.EntryIdentity 14 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 36
    (-87300526805747190) (-2896722520185) (-45535404951815)
    (full_gram_row14_query 36) (full_residual_row14_query 36)
    complete_dot_14_36 (by decide +kernel)

theorem complete_dot_14_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 14 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683522801401) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 14 37
    fullFactorRow14 fullFactorRow37 full_factor_row14_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_14_37 :
    IntegerResidualGenerated.H0.EntryIdentity 14 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 14 37
    (-181527332438635040) 12159733758601 (-94683522801401)
    (full_gram_row14_query 37) (full_residual_row14_query 37)
    complete_dot_14_37 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_14_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 14 k) = 159745032576810 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 14
    fullFactorRow14 fullFactorRow14 full_factor_row14_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_14_14 :
    IntegerResidualGenerated.K0.EntryIdentity 14 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 14
    1160542665345899385 7219792263726120870 159745032576810
    (full_gram_row14_query 14) (full_residual_row14_query 14)
    complete_dot_14_14 (by decide +kernel)

theorem complete_dot_14_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 15 k) = 90385141017222 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 15
    fullFactorRow14 fullFactorRow15 full_factor_row14_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_14_15 :
    IntegerResidualGenerated.K0.EntryIdentity 14 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 15
    652560175251144105 (-25466187825606) 90385141017222
    (full_gram_row14_query 15) (full_residual_row14_query 15)
    complete_dot_14_15 (by decide +kernel)

theorem complete_dot_14_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279384129808) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 16
    fullFactorRow14 fullFactorRow16 full_factor_row14_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_14_16 :
    IntegerResidualGenerated.K0.EntryIdentity 14 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 16
    (-637357154710120020) (-40713103726416) (-88279384129808)
    (full_gram_row14_query 16) (full_residual_row14_query 16)
    complete_dot_14_16 (by decide +kernel)

theorem complete_dot_14_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 17 k) = 23843242404197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 17
    fullFactorRow14 fullFactorRow17 full_factor_row14_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_14_17 :
    IntegerResidualGenerated.K0.EntryIdentity 14 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 17
    172142765725633560 (-32016643027281) 23843242404197
    (full_gram_row14_query 17) (full_residual_row14_query 17)
    complete_dot_14_17 (by decide +kernel)

theorem complete_dot_14_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 18 k) = 17551927520353 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 18
    fullFactorRow14 fullFactorRow18 full_factor_row14_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_14_18 :
    IntegerResidualGenerated.K0.EntryIdentity 14 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 18
    126720950987036340 18577634800131 17551927520353
    (full_gram_row14_query 18) (full_residual_row14_query 18)
    complete_dot_14_18 (by decide +kernel)

theorem complete_dot_14_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 19 k) = 23843242035705 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 19
    fullFactorRow14 fullFactorRow19 full_factor_row14_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_14_19 :
    IntegerResidualGenerated.K0.EntryIdentity 14 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 19
    172142765725633560 (-29356214434965) 23843242035705
    (full_gram_row14_query 19) (full_residual_row14_query 19)
    complete_dot_14_19 (by decide +kernel)

theorem complete_dot_14_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 20 k) = 23843240519831 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 20
    fullFactorRow14 fullFactorRow20 full_factor_row14_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_14_20 :
    IntegerResidualGenerated.K0.EntryIdentity 14 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 20
    172142765725633560 (-18411948258363) 23843240519831
    (full_gram_row14_query 20) (full_residual_row14_query 20)
    complete_dot_14_20 (by decide +kernel)

theorem complete_dot_14_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 21 k) = 23843235074668 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 21
    fullFactorRow14 fullFactorRow21 full_factor_row14_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_14_21 :
    IntegerResidualGenerated.K0.EntryIdentity 14 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 21
    172142765725633560 20900892549636 23843235074668
    (full_gram_row14_query 21) (full_residual_row14_query 21)
    complete_dot_14_21 (by decide +kernel)

theorem complete_dot_14_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 22 k) = 17551927144038 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 22
    fullFactorRow14 fullFactorRow22 full_factor_row14_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_14_22 :
    IntegerResidualGenerated.K0.EntryIdentity 14 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 22
    126720950987036340 21294543676626 17551927144038
    (full_gram_row14_query 22) (full_residual_row14_query 22)
    complete_dot_14_22 (by decide +kernel)

theorem complete_dot_14_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279384129808) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 23
    fullFactorRow14 fullFactorRow23 full_factor_row14_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_14_23 :
    IntegerResidualGenerated.K0.EntryIdentity 14 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 23
    (-637357154710120020) (-40713103726416) (-88279384129808)
    (full_gram_row14_query 23) (full_residual_row14_query 23)
    complete_dot_14_23 (by decide +kernel)

theorem complete_dot_14_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843242404197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 24
    fullFactorRow14 fullFactorRow24 full_factor_row14_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_14_24 :
    IntegerResidualGenerated.K0.EntryIdentity 14 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 24
    172142765725633560 (-32016643027281) 23843242404197
    (full_gram_row14_query 24) (full_residual_row14_query 24)
    complete_dot_14_24 (by decide +kernel)

theorem complete_dot_14_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 25 k) = 17551927520353 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 25
    fullFactorRow14 fullFactorRow25 full_factor_row14_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_14_25 :
    IntegerResidualGenerated.K0.EntryIdentity 14 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 25
    126720950987036340 18577634800131 17551927520353
    (full_gram_row14_query 25) (full_residual_row14_query 25)
    complete_dot_14_25 (by decide +kernel)

theorem complete_dot_14_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843242035705 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 26
    fullFactorRow14 fullFactorRow26 full_factor_row14_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_14_26 :
    IntegerResidualGenerated.K0.EntryIdentity 14 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 26
    172142765725633560 (-29356214434965) 23843242035705
    (full_gram_row14_query 26) (full_residual_row14_query 26)
    complete_dot_14_26 (by decide +kernel)

theorem complete_dot_14_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843240519831 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 27
    fullFactorRow14 fullFactorRow27 full_factor_row14_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_14_27 :
    IntegerResidualGenerated.K0.EntryIdentity 14 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 27
    172142765725633560 (-18411948258363) 23843240519831
    (full_gram_row14_query 27) (full_residual_row14_query 27)
    complete_dot_14_27 (by decide +kernel)

theorem complete_dot_14_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843235074668 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 28
    fullFactorRow14 fullFactorRow28 full_factor_row14_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_14_28 :
    IntegerResidualGenerated.K0.EntryIdentity 14 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 28
    172142765725633560 20900892549636 23843235074668
    (full_gram_row14_query 28) (full_residual_row14_query 28)
    complete_dot_14_28 (by decide +kernel)

theorem complete_dot_14_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 29 k) = 17551927144038 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 29
    fullFactorRow14 fullFactorRow29 full_factor_row14_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_14_29 :
    IntegerResidualGenerated.K0.EntryIdentity 14 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 29
    126720950987036340 21294543676626 17551927144038
    (full_gram_row14_query 29) (full_residual_row14_query 29)
    complete_dot_14_29 (by decide +kernel)

theorem complete_dot_14_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279384129808) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 30
    fullFactorRow14 fullFactorRow30 full_factor_row14_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_14_30 :
    IntegerResidualGenerated.K0.EntryIdentity 14 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 30
    (-637357154710120020) (-40713103726416) (-88279384129808)
    (full_gram_row14_query 30) (full_residual_row14_query 30)
    complete_dot_14_30 (by decide +kernel)

theorem complete_dot_14_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843242404197 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 31
    fullFactorRow14 fullFactorRow31 full_factor_row14_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_14_31 :
    IntegerResidualGenerated.K0.EntryIdentity 14 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 31
    172142765725633560 (-32016643027281) 23843242404197
    (full_gram_row14_query 31) (full_residual_row14_query 31)
    complete_dot_14_31 (by decide +kernel)

theorem complete_dot_14_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 32 k) = 17551927520353 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 32
    fullFactorRow14 fullFactorRow32 full_factor_row14_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_14_32 :
    IntegerResidualGenerated.K0.EntryIdentity 14 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 32
    126720950987036340 18577634800131 17551927520353
    (full_gram_row14_query 32) (full_residual_row14_query 32)
    complete_dot_14_32 (by decide +kernel)

theorem complete_dot_14_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843242035705 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 33
    fullFactorRow14 fullFactorRow33 full_factor_row14_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_14_33 :
    IntegerResidualGenerated.K0.EntryIdentity 14 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 33
    172142765725633560 (-29356214434965) 23843242035705
    (full_gram_row14_query 33) (full_residual_row14_query 33)
    complete_dot_14_33 (by decide +kernel)

theorem complete_dot_14_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843240519831 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 34
    fullFactorRow14 fullFactorRow34 full_factor_row14_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_14_34 :
    IntegerResidualGenerated.K0.EntryIdentity 14 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 34
    172142765725633560 (-18411948258363) 23843240519831
    (full_gram_row14_query 34) (full_residual_row14_query 34)
    complete_dot_14_34 (by decide +kernel)

theorem complete_dot_14_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843235074668 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 35
    fullFactorRow14 fullFactorRow35 full_factor_row14_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_14_35 :
    IntegerResidualGenerated.K0.EntryIdentity 14 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 35
    172142765725633560 20900892549636 23843235074668
    (full_gram_row14_query 35) (full_residual_row14_query 35)
    complete_dot_14_35 (by decide +kernel)

theorem complete_dot_14_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 36 k) = 17551927144038 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 36
    fullFactorRow14 fullFactorRow36 full_factor_row14_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_14_36 :
    IntegerResidualGenerated.K0.EntryIdentity 14 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 36
    126720950987036340 21294543676626 17551927144038
    (full_gram_row14_query 36) (full_residual_row14_query 36)
    complete_dot_14_36 (by decide +kernel)

theorem complete_dot_14_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 14 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279384129808) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 14 37
    fullFactorRow14 fullFactorRow37 full_factor_row14_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_14_37 :
    IntegerResidualGenerated.K0.EntryIdentity 14 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 14 37
    (-637357154710120020) (-40713103726416) (-88279384129808)
    (full_gram_row14_query 37) (full_residual_row14_query 37)
    complete_dot_14_37 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
