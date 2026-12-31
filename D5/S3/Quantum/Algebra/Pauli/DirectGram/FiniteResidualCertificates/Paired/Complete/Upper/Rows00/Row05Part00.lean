/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row05Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row05Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_05_05
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row06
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_05_05 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 5 k) = 538254958489262 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 5
    fullFactorRow05 fullFactorRow05 full_factor_row05_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_05_05 :
    IntegerResidualGenerated.H0.EntryIdentity 5 5 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 5
    1033860157683250755 1917213012679159338 538254958489262
    (full_gram_row05_query 5) (full_residual_row05_query 5)
    complete_dot_05_05 (by decide +kernel)

theorem complete_dot_05_06 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 6 k) = 345935812070851 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 6
    fullFactorRow05 fullFactorRow06 full_factor_row05_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_05_06 :
    IntegerResidualGenerated.H0.EntryIdentity 5 6 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 6
    663228514322475860 29484428251949 345935812070851
    (full_gram_row05_query 6) (full_residual_row05_query 6)
    complete_dot_05_06 (by decide +kernel)

theorem complete_dot_05_07 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 7 k) = 345935816589447 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 7
    fullFactorRow05 fullFactorRow07 full_factor_row05_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_05_07 :
    IntegerResidualGenerated.H0.EntryIdentity 5 7 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 7
    663228514322475860 20821371482153 345935816589447
    (full_gram_row05_query 7) (full_residual_row05_query 7)
    complete_dot_05_07 (by decide +kernel)

theorem complete_dot_05_08 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 8 k) = 18031330809321 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 8
    fullFactorRow05 fullFactorRow08 full_factor_row05_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_05_08 :
    IntegerResidualGenerated.H0.EntryIdentity 5 8 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 8
    34569671460686817 (-13998274213521) 18031330809321
    (full_gram_row05_query 8) (full_residual_row05_query 8)
    complete_dot_05_08 (by decide +kernel)

theorem complete_dot_05_09 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 9 k) = 345935817902150 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 9
    fullFactorRow05 fullFactorRow09 full_factor_row05_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_05_09 :
    IntegerResidualGenerated.H0.EntryIdentity 5 9 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 9
    663228514322475860 18304655977850 345935817902150
    (full_gram_row05_query 9) (full_residual_row05_query 9)
    complete_dot_05_09 (by decide +kernel)

theorem complete_dot_05_10 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 10 k) = 164242036623741 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 10
    fullFactorRow05 fullFactorRow10 full_factor_row05_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_05_10 :
    IntegerResidualGenerated.H0.EntryIdentity 5 10 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 10
    314885014005015168 17147942299059 164242036623741
    (full_gram_row05_query 10) (full_residual_row05_query 10)
    complete_dot_05_10 (by decide +kernel)

theorem complete_dot_05_11 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 11 k) = 164242041142337 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 11
    fullFactorRow05 fullFactorRow11 full_factor_row05_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_05_11 :
    IntegerResidualGenerated.H0.EntryIdentity 5 11 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 11
    314885014005015168 8484885529263 164242041142337
    (full_gram_row05_query 11) (full_residual_row05_query 11)
    complete_dot_05_11 (by decide +kernel)

theorem complete_dot_05_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 12 k) = 18031330809321 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 12
    fullFactorRow05 fullFactorRow12 full_factor_row05_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_05_12 :
    IntegerResidualGenerated.H0.EntryIdentity 5 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 12
    34569671460686817 (-13998274213521) 18031330809321
    (full_gram_row05_query 12) (full_residual_row05_query 12)
    complete_dot_05_12 (by decide +kernel)

theorem complete_dot_05_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 13 k) = 345935817902150 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 13
    fullFactorRow05 fullFactorRow13 full_factor_row05_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_05_13 :
    IntegerResidualGenerated.H0.EntryIdentity 5 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 13
    663228514322475860 18304655977850 345935817902150
    (full_gram_row05_query 13) (full_residual_row05_query 13)
    complete_dot_05_13 (by decide +kernel)

theorem complete_dot_05_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 14 k) = 164242036623741 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 14
    fullFactorRow05 fullFactorRow14 full_factor_row05_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_05_14 :
    IntegerResidualGenerated.H0.EntryIdentity 5 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 14
    314885014005015168 17147942299059 164242036623741
    (full_gram_row05_query 14) (full_residual_row05_query 14)
    complete_dot_05_14 (by decide +kernel)

theorem complete_dot_05_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 15 k) = 164242041142337 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 15
    fullFactorRow05 fullFactorRow15 full_factor_row05_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_05_15 :
    IntegerResidualGenerated.H0.EntryIdentity 5 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 15
    314885014005015168 8484885529263 164242041142337
    (full_gram_row05_query 15) (full_residual_row05_query 15)
    complete_dot_05_15 (by decide +kernel)

theorem complete_dot_05_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 16 k) = (-94683516231710) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 16
    fullFactorRow05 fullFactorRow16 full_factor_row05_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_05_16 :
    IntegerResidualGenerated.H0.EntryIdentity 5 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 16
    (-181527332438635040) (-435684396290) (-94683516231710)
    (full_gram_row05_query 16) (full_residual_row05_query 16)
    complete_dot_05_16 (by decide +kernel)

theorem complete_dot_05_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 17 k) = (-45535403682543) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 17
    fullFactorRow05 fullFactorRow17 full_factor_row05_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_05_17 :
    IntegerResidualGenerated.H0.EntryIdentity 5 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 17
    (-87300526805747190) (-5330172067857) (-45535403682543)
    (full_gram_row05_query 17) (full_residual_row05_query 17)
    complete_dot_05_17 (by decide +kernel)

theorem complete_dot_05_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 18 k) = 984650746671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 18
    fullFactorRow05 fullFactorRow18 full_factor_row05_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_05_18 :
    IntegerResidualGenerated.H0.EntryIdentity 5 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 18
    1887770547152490 (-2849015897871) 984650746671
    (full_gram_row05_query 18) (full_residual_row05_query 18)
    complete_dot_05_18 (by decide +kernel)

theorem complete_dot_05_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 19 k) = 984655265267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 19
    fullFactorRow05 fullFactorRow19 full_factor_row05_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_05_19 :
    IntegerResidualGenerated.H0.EntryIdentity 5 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 19
    1887770547152490 (-11512072667667) 984655265267
    (full_gram_row05_query 19) (full_residual_row05_query 19)
    complete_dot_05_19 (by decide +kernel)

theorem complete_dot_05_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 20 k) = (-45535392082922) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 20
    fullFactorRow05 fullFactorRow20 full_factor_row05_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_05_20 :
    IntegerResidualGenerated.H0.EntryIdentity 5 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 20
    (-87300526805747190) (-27568977048678) (-45535392082922)
    (full_gram_row05_query 20) (full_residual_row05_query 20)
    complete_dot_05_20 (by decide +kernel)

theorem complete_dot_05_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 21 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 21
    fullFactorRow05 fullFactorRow21 full_factor_row05_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_05_21 :
    IntegerResidualGenerated.H0.EntryIdentity 5 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 21
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 21) (full_residual_row05_query 21)
    complete_dot_05_21 (by decide +kernel)

theorem complete_dot_05_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 22 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 22
    fullFactorRow05 fullFactorRow22 full_factor_row05_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_05_22 :
    IntegerResidualGenerated.H0.EntryIdentity 5 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 22
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 22) (full_residual_row05_query 22)
    complete_dot_05_22 (by decide +kernel)

theorem complete_dot_05_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 23 k) = (-94683516231710) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 23
    fullFactorRow05 fullFactorRow23 full_factor_row05_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_05_23 :
    IntegerResidualGenerated.H0.EntryIdentity 5 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 23
    (-181527332438635040) (-435684396290) (-94683516231710)
    (full_gram_row05_query 23) (full_residual_row05_query 23)
    complete_dot_05_23 (by decide +kernel)

theorem complete_dot_05_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 24 k) = (-45535403682543) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 24
    fullFactorRow05 fullFactorRow24 full_factor_row05_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_05_24 :
    IntegerResidualGenerated.H0.EntryIdentity 5 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 24
    (-87300526805747190) (-5330172067857) (-45535403682543)
    (full_gram_row05_query 24) (full_residual_row05_query 24)
    complete_dot_05_24 (by decide +kernel)

theorem complete_dot_05_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 25 k) = 984650746671 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 25
    fullFactorRow05 fullFactorRow25 full_factor_row05_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_05_25 :
    IntegerResidualGenerated.H0.EntryIdentity 5 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 25
    1887770547152490 (-2849015897871) 984650746671
    (full_gram_row05_query 25) (full_residual_row05_query 25)
    complete_dot_05_25 (by decide +kernel)

theorem complete_dot_05_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 26 k) = 984655265267 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 26
    fullFactorRow05 fullFactorRow26 full_factor_row05_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_05_26 :
    IntegerResidualGenerated.H0.EntryIdentity 5 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 26
    1887770547152490 (-11512072667667) 984655265267
    (full_gram_row05_query 26) (full_residual_row05_query 26)
    complete_dot_05_26 (by decide +kernel)

theorem complete_dot_05_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 27 k) = (-45535392082922) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 27
    fullFactorRow05 fullFactorRow27 full_factor_row05_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_05_27 :
    IntegerResidualGenerated.H0.EntryIdentity 5 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 27
    (-87300526805747190) (-27568977048678) (-45535392082922)
    (full_gram_row05_query 27) (full_residual_row05_query 27)
    complete_dot_05_27 (by decide +kernel)

theorem complete_dot_05_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 5 k * IntegerResidualGenerated.H0.cnum 28 k) = 984645787378 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 5 28
    fullFactorRow05 fullFactorRow28 full_factor_row05_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_05_28 :
    IntegerResidualGenerated.H0.EntryIdentity 5 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 5 28
    1887770547152490 6658945601022 984645787378
    (full_gram_row05_query 28) (full_residual_row05_query 28)
    complete_dot_05_28 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_05_05 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 5 k) = 159745032371506 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 5
    fullFactorRow05 fullFactorRow05 full_factor_row05_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_05_05 :
    IntegerResidualGenerated.K0.EntryIdentity 5 5 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 5
    1160542665345899385 7219793745974396862 159745032371506
    (full_gram_row05_query 5) (full_residual_row05_query 5)
    complete_dot_05_05 (by decide +kernel)

theorem complete_dot_05_06 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 6 k) = 90385146717784 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 6
    fullFactorRow05 fullFactorRow06 full_factor_row05_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_05_06 :
    IntegerResidualGenerated.K0.EntryIdentity 5 6 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 6
    652560175251144105 (-66622951438032) 90385146717784
    (full_gram_row05_query 6) (full_residual_row05_query 6)
    complete_dot_05_06 (by decide +kernel)

theorem complete_dot_05_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 7 k) = 90385144516290 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 7
    fullFactorRow05 fullFactorRow07 full_factor_row05_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_05_07 :
    IntegerResidualGenerated.K0.EntryIdentity 5 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 7
    652560175251144105 (-50728664497170) 90385144516290
    (full_gram_row05_query 7) (full_residual_row05_query 7)
    complete_dot_05_07 (by decide +kernel)

theorem complete_dot_05_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 8 k) = (-65128773154053) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 8
    fullFactorRow05 fullFactorRow08 full_factor_row05_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_05_08 :
    IntegerResidualGenerated.K0.EntryIdentity 5 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 8
    (-470215009082123910) (-51141367220031) (-65128773154053)
    (full_gram_row05_query 8) (full_residual_row05_query 8)
    complete_dot_05_08 (by decide +kernel)

theorem complete_dot_05_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 9 k) = 90385135503877 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 9
    fullFactorRow05 fullFactorRow09 full_factor_row05_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_05_09 :
    IntegerResidualGenerated.K0.EntryIdentity 5 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 9
    652560175251144105 14338911545079 90385135503877
    (full_gram_row05_query 9) (full_residual_row05_query 9)
    complete_dot_05_09 (by decide +kernel)

theorem complete_dot_05_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 10 k) = 30028038630898 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 10
    fullFactorRow05 fullFactorRow10 full_factor_row05_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_05_10 :
    IntegerResidualGenerated.K0.EntryIdentity 5 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 10
    216795638824744320 16274429973846 30028038630898
    (full_gram_row05_query 10) (full_residual_row05_query 10)
    complete_dot_05_10 (by decide +kernel)

theorem complete_dot_05_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 11 k) = 30028036429404 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 11
    fullFactorRow05 fullFactorRow11 full_factor_row05_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_05_11 :
    IntegerResidualGenerated.K0.EntryIdentity 5 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 11
    216795638824744320 32168716914708 30028036429404
    (full_gram_row05_query 11) (full_residual_row05_query 11)
    complete_dot_05_11 (by decide +kernel)

theorem complete_dot_05_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 12 k) = (-65128773154053) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 12
    fullFactorRow05 fullFactorRow12 full_factor_row05_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_05_12 :
    IntegerResidualGenerated.K0.EntryIdentity 5 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 12
    (-470215009082123910) (-51141367220031) (-65128773154053)
    (full_gram_row05_query 12) (full_residual_row05_query 12)
    complete_dot_05_12 (by decide +kernel)

theorem complete_dot_05_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 13 k) = 90385135503877 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 13
    fullFactorRow05 fullFactorRow13 full_factor_row05_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_05_13 :
    IntegerResidualGenerated.K0.EntryIdentity 5 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 13
    652560175251144105 14338911545079 90385135503877
    (full_gram_row05_query 13) (full_residual_row05_query 13)
    complete_dot_05_13 (by decide +kernel)

theorem complete_dot_05_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 14 k) = 30028038630898 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 14
    fullFactorRow05 fullFactorRow14 full_factor_row05_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_05_14 :
    IntegerResidualGenerated.K0.EntryIdentity 5 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 14
    216795638824744320 16274429973846 30028038630898
    (full_gram_row05_query 14) (full_residual_row05_query 14)
    complete_dot_05_14 (by decide +kernel)

theorem complete_dot_05_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 15 k) = 30028036429404 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 15
    fullFactorRow05 fullFactorRow15 full_factor_row05_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_05_15 :
    IntegerResidualGenerated.K0.EntryIdentity 5 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 15
    216795638824744320 32168716914708 30028036429404
    (full_gram_row05_query 15) (full_residual_row05_query 15)
    complete_dot_05_15 (by decide +kernel)

theorem complete_dot_05_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 16 k) = (-88279388405559) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 16
    fullFactorRow05 fullFactorRow16 full_factor_row05_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_05_16 :
    IntegerResidualGenerated.K0.EntryIdentity 5 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 16
    (-637357154710120020) (-9843152101893) (-88279388405559)
    (full_gram_row05_query 16) (full_residual_row05_query 16)
    complete_dot_05_16 (by decide +kernel)

theorem complete_dot_05_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 17 k) = 17551925661142 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 17
    fullFactorRow05 fullFactorRow17 full_factor_row05_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_05_17 :
    IntegerResidualGenerated.K0.EntryIdentity 5 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 17
    126720950987036340 32000716179234 17551925661142
    (full_gram_row05_query 17) (full_residual_row05_query 17)
    complete_dot_05_17 (by decide +kernel)

theorem complete_dot_05_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 18 k) = 23843236806337 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 18
    fullFactorRow05 fullFactorRow18 full_factor_row05_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_05_18 :
    IntegerResidualGenerated.K0.EntryIdentity 5 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 18
    172142765725633560 8398635458499 23843236806337
    (full_gram_row05_query 18) (full_residual_row05_query 18)
    complete_dot_05_18 (by decide +kernel)

theorem complete_dot_05_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 19 k) = 23843234604843 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 19
    fullFactorRow05 fullFactorRow19 full_factor_row05_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_05_19 :
    IntegerResidualGenerated.K0.EntryIdentity 5 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 19
    172142765725633560 24292922399361 23843234604843
    (full_gram_row05_query 19) (full_residual_row05_query 19)
    complete_dot_05_19 (by decide +kernel)

theorem complete_dot_05_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 20 k) = 17551931729006 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 20
    fullFactorRow05 fullFactorRow20 full_factor_row05_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_05_20 :
    IntegerResidualGenerated.K0.EntryIdentity 5 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 20
    126720950987036340 (-11807884495638) 17551931729006
    (full_gram_row05_query 20) (full_residual_row05_query 20)
    complete_dot_05_20 (by decide +kernel)

theorem complete_dot_05_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 21 k) = 23843242004867 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 21
    fullFactorRow05 fullFactorRow21 full_factor_row05_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_05_21 :
    IntegerResidualGenerated.K0.EntryIdentity 5 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 21
    172142765725633560 (-29133571075191) 23843242004867
    (full_gram_row05_query 21) (full_residual_row05_query 21)
    complete_dot_05_21 (by decide +kernel)

theorem complete_dot_05_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 22 k) = 23843242004867 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 22
    fullFactorRow05 fullFactorRow22 full_factor_row05_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_05_22 :
    IntegerResidualGenerated.K0.EntryIdentity 5 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 22
    172142765725633560 (-29133571075191) 23843242004867
    (full_gram_row05_query 22) (full_residual_row05_query 22)
    complete_dot_05_22 (by decide +kernel)

theorem complete_dot_05_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 23 k) = (-88279388405559) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 23
    fullFactorRow05 fullFactorRow23 full_factor_row05_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_05_23 :
    IntegerResidualGenerated.K0.EntryIdentity 5 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 23
    (-637357154710120020) (-9843152101893) (-88279388405559)
    (full_gram_row05_query 23) (full_residual_row05_query 23)
    complete_dot_05_23 (by decide +kernel)

theorem complete_dot_05_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 24 k) = 17551925661142 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 24
    fullFactorRow05 fullFactorRow24 full_factor_row05_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_05_24 :
    IntegerResidualGenerated.K0.EntryIdentity 5 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 24
    126720950987036340 32000716179234 17551925661142
    (full_gram_row05_query 24) (full_residual_row05_query 24)
    complete_dot_05_24 (by decide +kernel)

theorem complete_dot_05_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843236806337 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 25
    fullFactorRow05 fullFactorRow25 full_factor_row05_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_05_25 :
    IntegerResidualGenerated.K0.EntryIdentity 5 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 25
    172142765725633560 8398635458499 23843236806337
    (full_gram_row05_query 25) (full_residual_row05_query 25)
    complete_dot_05_25 (by decide +kernel)

theorem complete_dot_05_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843234604843 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 26
    fullFactorRow05 fullFactorRow26 full_factor_row05_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_05_26 :
    IntegerResidualGenerated.K0.EntryIdentity 5 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 26
    172142765725633560 24292922399361 23843234604843
    (full_gram_row05_query 26) (full_residual_row05_query 26)
    complete_dot_05_26 (by decide +kernel)

theorem complete_dot_05_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 27 k) = 17551931729006 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 27
    fullFactorRow05 fullFactorRow27 full_factor_row05_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_05_27 :
    IntegerResidualGenerated.K0.EntryIdentity 5 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 27
    126720950987036340 (-11807884495638) 17551931729006
    (full_gram_row05_query 27) (full_residual_row05_query 27)
    complete_dot_05_27 (by decide +kernel)

theorem complete_dot_05_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 5 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843242004867 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 5 28
    fullFactorRow05 fullFactorRow28 full_factor_row05_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_05_28 :
    IntegerResidualGenerated.K0.EntryIdentity 5 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 5 28
    172142765725633560 (-29133571075191) 23843242004867
    (full_gram_row05_query 28) (full_residual_row05_query 28)
    complete_dot_05_28 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
