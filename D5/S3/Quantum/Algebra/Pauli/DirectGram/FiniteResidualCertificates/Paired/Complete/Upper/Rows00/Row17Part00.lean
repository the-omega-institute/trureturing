/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row17Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row17Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_17_17
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_17_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 17 k) = 538254976118796 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 17
    fullFactorRow17 fullFactorRow17 full_factor_row17_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_17_17 :
    IntegerResidualGenerated.H0.EntryIdentity 17 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 17
    1033860157683250755 1917179213318945004 538254976118796
    (full_gram_row17_query 17) (full_residual_row17_query 17)
    complete_dot_17_17 (by decide +kernel)

theorem complete_dot_17_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 18 k) = 345935832909760 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 18
    fullFactorRow17 fullFactorRow18 full_factor_row17_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_17_18 :
    IntegerResidualGenerated.H0.EntryIdentity 17 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 18
    663228514322475860 (-10467948921760) 345935832909760
    (full_gram_row17_query 18) (full_residual_row17_query 18)
    complete_dot_17_18 (by decide +kernel)

theorem complete_dot_17_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 19 k) = 345935837629224 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 19
    fullFactorRow17 fullFactorRow19 full_factor_row17_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_17_19 :
    IntegerResidualGenerated.H0.EntryIdentity 17 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 19
    663228514322475860 (-19516110022024) 345935837629224
    (full_gram_row17_query 19) (full_residual_row17_query 19)
    complete_dot_17_19 (by decide +kernel)

theorem complete_dot_17_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 20 k) = (-45535400185086) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 20
    fullFactorRow17 fullFactorRow20 full_factor_row17_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_17_20 :
    IntegerResidualGenerated.H0.EntryIdentity 17 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 20
    (-87300526805747190) (-12035500125714) (-45535400185086)
    (full_gram_row17_query 20) (full_residual_row17_query 20)
    complete_dot_17_20 (by decide +kernel)

theorem complete_dot_17_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 21 k) = (-45535397668413) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 21
    fullFactorRow17 fullFactorRow21 full_factor_row17_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_17_21 :
    IntegerResidualGenerated.H0.EntryIdentity 17 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 21
    (-87300526805747190) (-16860468117987) (-45535397668413)
    (full_gram_row17_query 21) (full_residual_row17_query 21)
    complete_dot_17_21 (by decide +kernel)

theorem complete_dot_17_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 22 k) = (-45535397781794) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 22
    fullFactorRow17 fullFactorRow22 full_factor_row17_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_17_22 :
    IntegerResidualGenerated.H0.EntryIdentity 17 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 22
    (-87300526805747190) (-16643093951406) (-45535397781794)
    (full_gram_row17_query 22) (full_residual_row17_query 22)
    complete_dot_17_22 (by decide +kernel)

theorem complete_dot_17_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 23 k) = 18031328783202 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 23
    fullFactorRow17 fullFactorRow23 full_factor_row17_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_17_23 :
    IntegerResidualGenerated.H0.EntryIdentity 17 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 23
    34569671460686817 (-10113796840602) 18031328783202
    (full_gram_row17_query 23) (full_residual_row17_query 23)
    complete_dot_17_23 (by decide +kernel)

theorem complete_dot_17_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 24 k) = 345935829798464 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 24
    fullFactorRow17 fullFactorRow24 full_factor_row17_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_17_24 :
    IntegerResidualGenerated.H0.EntryIdentity 17 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 24
    663228514322475860 (-4502969119264) 345935829798464
    (full_gram_row17_query 24) (full_residual_row17_query 24)
    complete_dot_17_24 (by decide +kernel)

theorem complete_dot_17_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 25 k) = 164242041186213 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 25
    fullFactorRow17 fullFactorRow25 full_factor_row17_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_17_25 :
    IntegerResidualGenerated.H0.EntryIdentity 17 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 25
    314885014005015168 8400766418187 164242041186213
    (full_gram_row17_query 25) (full_residual_row17_query 25)
    complete_dot_17_25 (by decide +kernel)

theorem complete_dot_17_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 26 k) = 164242045905677 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 26
    fullFactorRow17 fullFactorRow26 full_factor_row17_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_17_26 :
    IntegerResidualGenerated.H0.EntryIdentity 17 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 26
    314885014005015168 (-647394682077) 164242045905677
    (full_gram_row17_query 26) (full_residual_row17_query 26)
    complete_dot_17_26 (by decide +kernel)

theorem complete_dot_17_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 27 k) = 984652654422 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 27
    fullFactorRow17 fullFactorRow27 full_factor_row17_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_17_27 :
    IntegerResidualGenerated.H0.EntryIdentity 17 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 27
    1887770547152490 (-6506558022822) 984652654422
    (full_gram_row17_query 27) (full_residual_row17_query 27)
    complete_dot_17_27 (by decide +kernel)

theorem complete_dot_17_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 28 k) = 984655171095 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 28
    fullFactorRow17 fullFactorRow28 full_factor_row17_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_17_28 :
    IntegerResidualGenerated.H0.EntryIdentity 17 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 28
    1887770547152490 (-11331526015095) 984655171095
    (full_gram_row17_query 28) (full_residual_row17_query 28)
    complete_dot_17_28 (by decide +kernel)

theorem complete_dot_17_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 29 k) = 984655057714 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 29
    fullFactorRow17 fullFactorRow29 full_factor_row17_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_17_29 :
    IntegerResidualGenerated.H0.EntryIdentity 17 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 29
    1887770547152490 (-11114151848514) 984655057714
    (full_gram_row17_query 29) (full_residual_row17_query 29)
    complete_dot_17_29 (by decide +kernel)

theorem complete_dot_17_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031328783202 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 30
    fullFactorRow17 fullFactorRow30 full_factor_row17_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_17_30 :
    IntegerResidualGenerated.H0.EntryIdentity 17 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 30
    34569671460686817 (-10113796840602) 18031328783202
    (full_gram_row17_query 30) (full_residual_row17_query 30)
    complete_dot_17_30 (by decide +kernel)

theorem complete_dot_17_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 31 k) = 345935829798464 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 31
    fullFactorRow17 fullFactorRow31 full_factor_row17_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_17_31 :
    IntegerResidualGenerated.H0.EntryIdentity 17 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 31
    663228514322475860 (-4502969119264) 345935829798464
    (full_gram_row17_query 31) (full_residual_row17_query 31)
    complete_dot_17_31 (by decide +kernel)

theorem complete_dot_17_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 32 k) = 164242041186213 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 32
    fullFactorRow17 fullFactorRow32 full_factor_row17_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_17_32 :
    IntegerResidualGenerated.H0.EntryIdentity 17 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 32
    314885014005015168 8400766418187 164242041186213
    (full_gram_row17_query 32) (full_residual_row17_query 32)
    complete_dot_17_32 (by decide +kernel)

theorem complete_dot_17_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 33 k) = 164242045905677 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 33
    fullFactorRow17 fullFactorRow33 full_factor_row17_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_17_33 :
    IntegerResidualGenerated.H0.EntryIdentity 17 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 33
    314885014005015168 (-647394682077) 164242045905677
    (full_gram_row17_query 33) (full_residual_row17_query 33)
    complete_dot_17_33 (by decide +kernel)

theorem complete_dot_17_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 34 k) = 984652654422 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 34
    fullFactorRow17 fullFactorRow34 full_factor_row17_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_17_34 :
    IntegerResidualGenerated.H0.EntryIdentity 17 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 34
    1887770547152490 (-6506558022822) 984652654422
    (full_gram_row17_query 34) (full_residual_row17_query 34)
    complete_dot_17_34 (by decide +kernel)

theorem complete_dot_17_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 35 k) = 984655171095 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 35
    fullFactorRow17 fullFactorRow35 full_factor_row17_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_17_35 :
    IntegerResidualGenerated.H0.EntryIdentity 17 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 35
    1887770547152490 (-11331526015095) 984655171095
    (full_gram_row17_query 35) (full_residual_row17_query 35)
    complete_dot_17_35 (by decide +kernel)

theorem complete_dot_17_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 36 k) = 984655057714 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 36
    fullFactorRow17 fullFactorRow36 full_factor_row17_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_17_36 :
    IntegerResidualGenerated.H0.EntryIdentity 17 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 36
    1887770547152490 (-11114151848514) 984655057714
    (full_gram_row17_query 36) (full_residual_row17_query 36)
    complete_dot_17_36 (by decide +kernel)

theorem complete_dot_17_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683529252056) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 37
    fullFactorRow17 fullFactorRow37 full_factor_row17_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_17_37 :
    IntegerResidualGenerated.H0.EntryIdentity 17 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 37
    (-181527332438635040) 24526935975256 (-94683529252056)
    (full_gram_row17_query 37) (full_residual_row17_query 37)
    complete_dot_17_37 (by decide +kernel)

theorem complete_dot_17_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 38 k) = (-45535410707475) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 38
    fullFactorRow17 fullFactorRow38 full_factor_row17_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_17_38 :
    IntegerResidualGenerated.H0.EntryIdentity 17 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 38
    (-87300526805747190) 8138034587475 (-45535410707475)
    (full_gram_row17_query 38) (full_residual_row17_query 38)
    complete_dot_17_38 (by decide +kernel)

theorem complete_dot_17_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 39 k) = 984645243329 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 39
    fullFactorRow17 fullFactorRow39 full_factor_row17_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_17_39 :
    IntegerResidualGenerated.H0.EntryIdentity 17 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 39
    1887770547152490 7701996887871 984645243329
    (full_gram_row17_query 39) (full_residual_row17_query 39)
    complete_dot_17_39 (by decide +kernel)

theorem complete_dot_17_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 17 k * IntegerResidualGenerated.H0.cnum 40 k) = 984649962793 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 17 40
    fullFactorRow17 fullFactorRow40 full_factor_row17_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_17_40 :
    IntegerResidualGenerated.H0.EntryIdentity 17 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 17 40
    1887770547152490 (-1346164212393) 984649962793
    (full_gram_row17_query 40) (full_residual_row17_query 40)
    complete_dot_17_40 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_17_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 17 k) = 159745038495599 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 17
    fullFactorRow17 fullFactorRow17 full_factor_row17_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_17_17 :
    IntegerResidualGenerated.K0.EntryIdentity 17 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 17
    1160542665345899385 7219749531413105973 159745038495599
    (full_gram_row17_query 17) (full_residual_row17_query 17)
    complete_dot_17_17 (by decide +kernel)

theorem complete_dot_17_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 18 k) = 90385137759019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 18
    fullFactorRow17 fullFactorRow18 full_factor_row17_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_17_18 :
    IntegerResidualGenerated.K0.EntryIdentity 17 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 18
    652560175251144105 (-1942701777687) 90385137759019
    (full_gram_row17_query 18) (full_residual_row17_query 18)
    complete_dot_17_18 (by decide +kernel)

theorem complete_dot_17_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 19 k) = 90385137040205 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 19
    fullFactorRow17 fullFactorRow19 full_factor_row17_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_17_19 :
    IntegerResidualGenerated.K0.EntryIdentity 17 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 19
    652560175251144105 3246972131535 90385137040205
    (full_gram_row17_query 19) (full_residual_row17_query 19)
    complete_dot_17_19 (by decide +kernel)

theorem complete_dot_17_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 20 k) = 17551925329014 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 20
    fullFactorRow17 fullFactorRow20 full_factor_row17_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_17_20 :
    IntegerResidualGenerated.K0.EntryIdentity 17 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 20
    126720950987036340 34398604946178 17551925329014
    (full_gram_row17_query 20) (full_residual_row17_query 20)
    complete_dot_17_20 (by decide +kernel)

theorem complete_dot_17_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 21 k) = 17551927461413 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 21
    fullFactorRow17 fullFactorRow21 full_factor_row17_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_17_21 :
    IntegerResidualGenerated.K0.EntryIdentity 17 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 21
    126720950987036340 19003168220751 17551927461413
    (full_gram_row17_query 21) (full_residual_row17_query 21)
    complete_dot_17_21 (by decide +kernel)

theorem complete_dot_17_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 22 k) = 17551926570083 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 22
    fullFactorRow17 fullFactorRow22 full_factor_row17_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_17_22 :
    IntegerResidualGenerated.K0.EntryIdentity 17 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 22
    126720950987036340 25438368488841 17551926570083
    (full_gram_row17_query 22) (full_residual_row17_query 22)
    complete_dot_17_22 (by decide +kernel)

theorem complete_dot_17_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 23 k) = (-65128776114749) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 23
    fullFactorRow17 fullFactorRow23 full_factor_row17_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_17_23 :
    IntegerResidualGenerated.K0.EntryIdentity 17 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 23
    (-470215009082123910) (-29765814178023) (-65128776114749)
    (full_gram_row17_query 23) (full_residual_row17_query 23)
    complete_dot_17_23 (by decide +kernel)

theorem complete_dot_17_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 24 k) = 90385140629481 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 24
    fullFactorRow17 fullFactorRow24 full_factor_row17_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_17_24 :
    IntegerResidualGenerated.K0.EntryIdentity 17 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 24
    652560175251144105 (-22666785822813) 90385140629481
    (full_gram_row17_query 24) (full_residual_row17_query 24)
    complete_dot_17_24 (by decide +kernel)

theorem complete_dot_17_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 25 k) = 30028041797693 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 25
    fullFactorRow17 fullFactorRow25 full_factor_row17_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_17_25 :
    IntegerResidualGenerated.K0.EntryIdentity 17 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 25
    216795638824744320 (-6589111063689) 30028041797693
    (full_gram_row17_query 25) (full_residual_row17_query 25)
    complete_dot_17_25 (by decide +kernel)

theorem complete_dot_17_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 26 k) = 30028041078879 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 26
    fullFactorRow17 fullFactorRow26 full_factor_row17_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_17_26 :
    IntegerResidualGenerated.K0.EntryIdentity 17 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 26
    216795638824744320 (-1399437154467) 30028041078879
    (full_gram_row17_query 26) (full_residual_row17_query 26)
    complete_dot_17_26 (by decide +kernel)

theorem complete_dot_17_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843233838740 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 27
    fullFactorRow17 fullFactorRow27 full_factor_row17_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_17_27 :
    IntegerResidualGenerated.K0.EntryIdentity 17 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 27
    172142765725633560 29824012153980 23843233838740
    (full_gram_row17_query 27) (full_residual_row17_query 27)
    complete_dot_17_27 (by decide +kernel)

theorem complete_dot_17_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843235971139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 28
    fullFactorRow17 fullFactorRow28 full_factor_row17_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_17_28 :
    IntegerResidualGenerated.K0.EntryIdentity 17 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 28
    172142765725633560 14428575428553 23843235971139
    (full_gram_row17_query 28) (full_residual_row17_query 28)
    complete_dot_17_28 (by decide +kernel)

theorem complete_dot_17_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843235079809 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 29
    fullFactorRow17 fullFactorRow29 full_factor_row17_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_17_29 :
    IntegerResidualGenerated.K0.EntryIdentity 17 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 29
    172142765725633560 20863775696643 23843235079809
    (full_gram_row17_query 29) (full_residual_row17_query 29)
    complete_dot_17_29 (by decide +kernel)

theorem complete_dot_17_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128776114749) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 30
    fullFactorRow17 fullFactorRow30 full_factor_row17_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_17_30 :
    IntegerResidualGenerated.K0.EntryIdentity 17 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 30
    (-470215009082123910) (-29765814178023) (-65128776114749)
    (full_gram_row17_query 30) (full_residual_row17_query 30)
    complete_dot_17_30 (by decide +kernel)

theorem complete_dot_17_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 31 k) = 90385140629481 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 31
    fullFactorRow17 fullFactorRow31 full_factor_row17_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_17_31 :
    IntegerResidualGenerated.K0.EntryIdentity 17 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 31
    652560175251144105 (-22666785822813) 90385140629481
    (full_gram_row17_query 31) (full_residual_row17_query 31)
    complete_dot_17_31 (by decide +kernel)

theorem complete_dot_17_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 32 k) = 30028041797693 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 32
    fullFactorRow17 fullFactorRow32 full_factor_row17_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_17_32 :
    IntegerResidualGenerated.K0.EntryIdentity 17 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 32
    216795638824744320 (-6589111063689) 30028041797693
    (full_gram_row17_query 32) (full_residual_row17_query 32)
    complete_dot_17_32 (by decide +kernel)

theorem complete_dot_17_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 33 k) = 30028041078879 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 33
    fullFactorRow17 fullFactorRow33 full_factor_row17_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_17_33 :
    IntegerResidualGenerated.K0.EntryIdentity 17 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 33
    216795638824744320 (-1399437154467) 30028041078879
    (full_gram_row17_query 33) (full_residual_row17_query 33)
    complete_dot_17_33 (by decide +kernel)

theorem complete_dot_17_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843233838740 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 34
    fullFactorRow17 fullFactorRow34 full_factor_row17_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_17_34 :
    IntegerResidualGenerated.K0.EntryIdentity 17 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 34
    172142765725633560 29824012153980 23843233838740
    (full_gram_row17_query 34) (full_residual_row17_query 34)
    complete_dot_17_34 (by decide +kernel)

theorem complete_dot_17_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843235971139 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 35
    fullFactorRow17 fullFactorRow35 full_factor_row17_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_17_35 :
    IntegerResidualGenerated.K0.EntryIdentity 17 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 35
    172142765725633560 14428575428553 23843235971139
    (full_gram_row17_query 35) (full_residual_row17_query 35)
    complete_dot_17_35 (by decide +kernel)

theorem complete_dot_17_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843235079809 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 36
    fullFactorRow17 fullFactorRow36 full_factor_row17_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_17_36 :
    IntegerResidualGenerated.K0.EntryIdentity 17 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 36
    172142765725633560 20863775696643 23843235079809
    (full_gram_row17_query 36) (full_residual_row17_query 36)
    complete_dot_17_36 (by decide +kernel)

theorem complete_dot_17_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279388401253) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 37
    fullFactorRow17 fullFactorRow37 full_factor_row17_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_17_37 :
    IntegerResidualGenerated.K0.EntryIdentity 17 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 37
    (-637357154710120020) (-9874240444431) (-88279388401253)
    (full_gram_row17_query 37) (full_residual_row17_query 37)
    complete_dot_17_37 (by decide +kernel)

theorem complete_dot_17_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 38 k) = 17551928901959 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 38
    fullFactorRow17 fullFactorRow38 full_factor_row17_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_17_38 :
    IntegerResidualGenerated.K0.EntryIdentity 17 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 38
    126720950987036340 8602753104693 17551928901959
    (full_gram_row17_query 38) (full_residual_row17_query 38)
    complete_dot_17_38 (by decide +kernel)

theorem complete_dot_17_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843244191211 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 39
    fullFactorRow17 fullFactorRow39 full_factor_row17_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_17_39 :
    IntegerResidualGenerated.K0.EntryIdentity 17 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 39
    172142765725633560 (-44918478455103) 23843244191211
    (full_gram_row17_query 39) (full_residual_row17_query 39)
    complete_dot_17_39 (by decide +kernel)

theorem complete_dot_17_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 17 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843243472397 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 17 40
    fullFactorRow17 fullFactorRow40 full_factor_row17_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_17_40 :
    IntegerResidualGenerated.K0.EntryIdentity 17 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 17 40
    172142765725633560 (-39728804545881) 23843243472397
    (full_gram_row17_query 40) (full_residual_row17_query 40)
    complete_dot_17_40 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
