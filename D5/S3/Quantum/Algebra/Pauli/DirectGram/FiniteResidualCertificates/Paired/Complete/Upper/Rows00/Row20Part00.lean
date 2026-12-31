/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row20Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row20Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_20_20
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_20_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 20 k) = 538254973782961 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 20
    fullFactorRow20 fullFactorRow20 full_factor_row20_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_20_20 :
    IntegerResidualGenerated.H0.EntryIdentity 20 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 20
    1033860157683250755 1917183691584142839 538254973782961
    (full_gram_row20_query 20) (full_residual_row20_query 20)
    complete_dot_20_20 (by decide +kernel)

theorem complete_dot_20_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 21 k) = 345935841687505 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 21
    fullFactorRow20 fullFactorRow21 full_factor_row20_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_20_21 :
    IntegerResidualGenerated.H0.EntryIdentity 20 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 21
    663228514322475860 (-27296650413505) 345935841687505
    (full_gram_row20_query 21) (full_residual_row20_query 21)
    complete_dot_20_21 (by decide +kernel)

theorem complete_dot_20_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 22 k) = 345935839551676 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 22
    fullFactorRow20 fullFactorRow22 full_factor_row20_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_20_22 :
    IntegerResidualGenerated.H0.EntryIdentity 20 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 22
    663228514322475860 (-23201836918876) 345935839551676
    (full_gram_row20_query 22) (full_residual_row20_query 22)
    complete_dot_20_22 (by decide +kernel)

theorem complete_dot_20_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 23 k) = 18031314199967 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 23
    fullFactorRow20 fullFactorRow23 full_factor_row20_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_20_23 :
    IntegerResidualGenerated.H0.EntryIdentity 20 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 23
    34569671460686817 17845195884633 18031314199967
    (full_gram_row20_query 23) (full_residual_row20_query 23)
    complete_dot_20_23 (by decide +kernel)

theorem complete_dot_20_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 24 k) = 984644053416 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 24
    fullFactorRow20 fullFactorRow24 full_factor_row20_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_20_24 :
    IntegerResidualGenerated.H0.EntryIdentity 20 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 24
    1887770547152490 9983299281384 984644053416
    (full_gram_row20_query 24) (full_residual_row20_query 24)
    complete_dot_20_24 (by decide +kernel)

theorem complete_dot_20_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 25 k) = 984649595006 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 25
    fullFactorRow20 fullFactorRow25 full_factor_row20_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_20_25 :
    IntegerResidualGenerated.H0.EntryIdentity 20 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 25
    1887770547152490 (-641042608206) 984649595006
    (full_gram_row20_query 25) (full_residual_row20_query 25)
    complete_dot_20_25 (by decide +kernel)

theorem complete_dot_20_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 26 k) = 984645746853 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 26
    fullFactorRow20 fullFactorRow26 full_factor_row20_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_20_26 :
    IntegerResidualGenerated.H0.EntryIdentity 20 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 26
    1887770547152490 6736640171547 984645746853
    (full_gram_row20_query 26) (full_residual_row20_query 26)
    complete_dot_20_26 (by decide +kernel)

theorem complete_dot_20_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 27 k) = 345935827481384 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 27
    fullFactorRow20 fullFactorRow27 full_factor_row20_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_20_27 :
    IntegerResidualGenerated.H0.EntryIdentity 20 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 27
    663228514322475860 (-60661026184) 345935827481384
    (full_gram_row20_query 27) (full_residual_row20_query 27)
    complete_dot_20_27 (by decide +kernel)

theorem complete_dot_20_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 28 k) = 164242044919868 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 28
    fullFactorRow20 fullFactorRow28 full_factor_row20_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_20_28 :
    IntegerResidualGenerated.H0.EntryIdentity 20 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 28
    314885014005015168 1242599318532 164242044919868
    (full_gram_row20_query 28) (full_residual_row20_query 28)
    complete_dot_20_28 (by decide +kernel)

theorem complete_dot_20_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 29 k) = 164242042784039 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 29
    fullFactorRow20 fullFactorRow29 full_factor_row20_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_20_29 :
    IntegerResidualGenerated.H0.EntryIdentity 20 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 29
    314885014005015168 5337412813161 164242042784039
    (full_gram_row20_query 29) (full_residual_row20_query 29)
    complete_dot_20_29 (by decide +kernel)

theorem complete_dot_20_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031314199967 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 30
    fullFactorRow20 fullFactorRow30 full_factor_row20_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_20_30 :
    IntegerResidualGenerated.H0.EntryIdentity 20 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 30
    34569671460686817 17845195884633 18031314199967
    (full_gram_row20_query 30) (full_residual_row20_query 30)
    complete_dot_20_30 (by decide +kernel)

theorem complete_dot_20_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 31 k) = 984644053416 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 31
    fullFactorRow20 fullFactorRow31 full_factor_row20_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_20_31 :
    IntegerResidualGenerated.H0.EntryIdentity 20 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 31
    1887770547152490 9983299281384 984644053416
    (full_gram_row20_query 31) (full_residual_row20_query 31)
    complete_dot_20_31 (by decide +kernel)

theorem complete_dot_20_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 32 k) = 984649595006 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 32
    fullFactorRow20 fullFactorRow32 full_factor_row20_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_20_32 :
    IntegerResidualGenerated.H0.EntryIdentity 20 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 32
    1887770547152490 (-641042608206) 984649595006
    (full_gram_row20_query 32) (full_residual_row20_query 32)
    complete_dot_20_32 (by decide +kernel)

theorem complete_dot_20_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 33 k) = 984645746853 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 33
    fullFactorRow20 fullFactorRow33 full_factor_row20_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_20_33 :
    IntegerResidualGenerated.H0.EntryIdentity 20 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 33
    1887770547152490 6736640171547 984645746853
    (full_gram_row20_query 33) (full_residual_row20_query 33)
    complete_dot_20_33 (by decide +kernel)

theorem complete_dot_20_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 34 k) = 345935827481384 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 34
    fullFactorRow20 fullFactorRow34 full_factor_row20_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_20_34 :
    IntegerResidualGenerated.H0.EntryIdentity 20 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 34
    663228514322475860 (-60661026184) 345935827481384
    (full_gram_row20_query 34) (full_residual_row20_query 34)
    complete_dot_20_34 (by decide +kernel)

theorem complete_dot_20_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 35 k) = 164242044919868 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 35
    fullFactorRow20 fullFactorRow35 full_factor_row20_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_20_35 :
    IntegerResidualGenerated.H0.EntryIdentity 20 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 35
    314885014005015168 1242599318532 164242044919868
    (full_gram_row20_query 35) (full_residual_row20_query 35)
    complete_dot_20_35 (by decide +kernel)

theorem complete_dot_20_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 36 k) = 164242042784039 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 36
    fullFactorRow20 fullFactorRow36 full_factor_row20_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_20_36 :
    IntegerResidualGenerated.H0.EntryIdentity 20 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 36
    314885014005015168 5337412813161 164242042784039
    (full_gram_row20_query 36) (full_residual_row20_query 36)
    complete_dot_20_36 (by decide +kernel)

theorem complete_dot_20_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683535124224) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 37
    fullFactorRow20 fullFactorRow37 full_factor_row20_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_20_37 :
    IntegerResidualGenerated.H0.EntryIdentity 20 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 37
    (-181527332438635040) 35785062337024 (-94683535124224)
    (full_gram_row20_query 37) (full_residual_row20_query 37)
    complete_dot_20_37 (by decide +kernel)

theorem complete_dot_20_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723908973886) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 38
    fullFactorRow20 fullFactorRow38 full_factor_row20_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_20_38 :
    IntegerResidualGenerated.H0.EntryIdentity 20 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 38
    (-150929568841545780) (-11832902566914) (-78723908973886)
    (full_gram_row20_query 38) (full_residual_row20_query 38)
    complete_dot_20_38 (by decide +kernel)

theorem complete_dot_20_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723904851770) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 39
    fullFactorRow20 fullFactorRow39 full_factor_row20_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_20_39 :
    IntegerResidualGenerated.H0.EntryIdentity 20 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 39
    (-150929568841545780) (-19735827484230) (-78723904851770)
    (full_gram_row20_query 39) (full_residual_row20_query 39)
    complete_dot_20_39 (by decide +kernel)

theorem complete_dot_20_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723910154803) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 40
    fullFactorRow20 fullFactorRow40 full_factor_row20_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_20_40 :
    IntegerResidualGenerated.H0.EntryIdentity 20 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 40
    (-150929568841545780) (-9568847313597) (-78723910154803)
    (full_gram_row20_query 40) (full_residual_row20_query 40)
    complete_dot_20_40 (by decide +kernel)

theorem complete_dot_20_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535401976043) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 41
    fullFactorRow20 fullFactorRow41 full_factor_row20_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_20_41 :
    IntegerResidualGenerated.H0.EntryIdentity 20 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 41
    (-87300526805747190) (-8601875574357) (-45535401976043)
    (full_gram_row20_query 41) (full_residual_row20_query 41)
    complete_dot_20_41 (by decide +kernel)

theorem complete_dot_20_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 42 k) = 984661996221 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 42
    fullFactorRow20 fullFactorRow42 full_factor_row20_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_20_42 :
    IntegerResidualGenerated.H0.EntryIdentity 20 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 42
    1887770547152490 (-24416664407421) 984661996221
    (full_gram_row20_query 42) (full_residual_row20_query 42)
    complete_dot_20_42 (by decide +kernel)

theorem complete_dot_20_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 20 k * IntegerResidualGenerated.H0.cnum 43 k) = 984659860392 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 20 43
    fullFactorRow20 fullFactorRow43 full_factor_row20_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_20_43 :
    IntegerResidualGenerated.H0.EntryIdentity 20 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 20 43
    1887770547152490 (-20321850912792) 984659860392
    (full_gram_row20_query 43) (full_residual_row20_query 43)
    complete_dot_20_43 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_20_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 20 k) = 159745024945069 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 20
    fullFactorRow20 fullFactorRow20 full_factor_row20_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_20_20 :
    IntegerResidualGenerated.K0.EntryIdentity 20 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 20
    1160542665345899385 7219847363163735663 159745024945069
    (full_gram_row20_query 20) (full_residual_row20_query 20)
    complete_dot_20_20 (by decide +kernel)

theorem complete_dot_20_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 21 k) = 90385130819832 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 21
    fullFactorRow20 fullFactorRow21 full_factor_row20_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_20_21 :
    IntegerResidualGenerated.K0.EntryIdentity 20 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 21
    652560175251144105 48156653166864 90385130819832
    (full_gram_row20_query 21) (full_residual_row20_query 21)
    complete_dot_20_21 (by decide +kernel)

theorem complete_dot_20_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 22 k) = 90385133728413 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 22
    fullFactorRow20 fullFactorRow22 full_factor_row20_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_20_22 :
    IntegerResidualGenerated.K0.EntryIdentity 20 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 22
    652560175251144105 27157358594751 90385133728413
    (full_gram_row20_query 22) (full_residual_row20_query 22)
    complete_dot_20_22 (by decide +kernel)

theorem complete_dot_20_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 23 k) = (-65128772879256) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 23
    fullFactorRow20 fullFactorRow23 full_factor_row20_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_20_23 :
    IntegerResidualGenerated.K0.EntryIdentity 20 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 23
    (-470215009082123910) (-53125339181112) (-65128772879256)
    (full_gram_row20_query 23) (full_residual_row20_query 23)
    complete_dot_20_23 (by decide +kernel)

theorem complete_dot_20_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843238908102 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 24
    fullFactorRow20 fullFactorRow24 full_factor_row20_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_20_24 :
    IntegerResidualGenerated.K0.EntryIdentity 20 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 24
    172142765725633560 (-6775630740846) 23843238908102
    (full_gram_row20_query 24) (full_residual_row20_query 24)
    complete_dot_20_24 (by decide +kernel)

theorem complete_dot_20_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843241215427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 25
    fullFactorRow20 fullFactorRow25 full_factor_row20_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_20_25 :
    IntegerResidualGenerated.K0.EntryIdentity 20 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 25
    172142765725633560 (-23433993478071) 23843241215427
    (full_gram_row20_query 25) (full_residual_row20_query 25)
    complete_dot_20_25 (by decide +kernel)

theorem complete_dot_20_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843245273221 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 26
    fullFactorRow20 fullFactorRow26 full_factor_row20_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_20_26 :
    IntegerResidualGenerated.K0.EntryIdentity 20 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 26
    172142765725633560 (-52730345038833) 23843245273221
    (full_gram_row20_query 26) (full_residual_row20_query 26)
    complete_dot_20_26 (by decide +kernel)

theorem complete_dot_20_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 27 k) = 90385136322242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 27
    fullFactorRow20 fullFactorRow27 full_factor_row20_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_20_27 :
    IntegerResidualGenerated.K0.EntryIdentity 20 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 27
    652560175251144105 8430502013934 90385136322242
    (full_gram_row20_query 27) (full_residual_row20_query 27)
    complete_dot_20_27 (by decide +kernel)

theorem complete_dot_20_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 28 k) = 30028040143165 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 28
    fullFactorRow20 fullFactorRow28 full_factor_row20_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_20_28 :
    IntegerResidualGenerated.K0.EntryIdentity 20 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 28
    216795638824744320 5356205518455 30028040143165
    (full_gram_row20_query 28) (full_residual_row20_query 28)
    complete_dot_20_28 (by decide +kernel)

theorem complete_dot_20_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 29 k) = 30028043051746 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 29
    fullFactorRow20 fullFactorRow29 full_factor_row20_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_20_29 :
    IntegerResidualGenerated.K0.EntryIdentity 20 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 29
    216795638824744320 (-15643089053658) 30028043051746
    (full_gram_row20_query 29) (full_residual_row20_query 29)
    complete_dot_20_29 (by decide +kernel)

theorem complete_dot_20_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128772879256) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 30
    fullFactorRow20 fullFactorRow30 full_factor_row20_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_20_30 :
    IntegerResidualGenerated.K0.EntryIdentity 20 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 30
    (-470215009082123910) (-53125339181112) (-65128772879256)
    (full_gram_row20_query 30) (full_residual_row20_query 30)
    complete_dot_20_30 (by decide +kernel)

theorem complete_dot_20_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843238908102 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 31
    fullFactorRow20 fullFactorRow31 full_factor_row20_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_20_31 :
    IntegerResidualGenerated.K0.EntryIdentity 20 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 31
    172142765725633560 (-6775630740846) 23843238908102
    (full_gram_row20_query 31) (full_residual_row20_query 31)
    complete_dot_20_31 (by decide +kernel)

theorem complete_dot_20_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843241215427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 32
    fullFactorRow20 fullFactorRow32 full_factor_row20_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_20_32 :
    IntegerResidualGenerated.K0.EntryIdentity 20 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 32
    172142765725633560 (-23433993478071) 23843241215427
    (full_gram_row20_query 32) (full_residual_row20_query 32)
    complete_dot_20_32 (by decide +kernel)

theorem complete_dot_20_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843245273221 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 33
    fullFactorRow20 fullFactorRow33 full_factor_row20_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_20_33 :
    IntegerResidualGenerated.K0.EntryIdentity 20 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 33
    172142765725633560 (-52730345038833) 23843245273221
    (full_gram_row20_query 33) (full_residual_row20_query 33)
    complete_dot_20_33 (by decide +kernel)

theorem complete_dot_20_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 34 k) = 90385136322242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 34
    fullFactorRow20 fullFactorRow34 full_factor_row20_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_20_34 :
    IntegerResidualGenerated.K0.EntryIdentity 20 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 34
    652560175251144105 8430502013934 90385136322242
    (full_gram_row20_query 34) (full_residual_row20_query 34)
    complete_dot_20_34 (by decide +kernel)

theorem complete_dot_20_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 35 k) = 30028040143165 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 35
    fullFactorRow20 fullFactorRow35 full_factor_row20_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_20_35 :
    IntegerResidualGenerated.K0.EntryIdentity 20 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 35
    216795638824744320 5356205518455 30028040143165
    (full_gram_row20_query 35) (full_residual_row20_query 35)
    complete_dot_20_35 (by decide +kernel)

theorem complete_dot_20_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 36 k) = 30028043051746 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 36
    fullFactorRow20 fullFactorRow36 full_factor_row20_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_20_36 :
    IntegerResidualGenerated.K0.EntryIdentity 20 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 36
    216795638824744320 (-15643089053658) 30028043051746
    (full_gram_row20_query 36) (full_residual_row20_query 36)
    complete_dot_20_36 (by decide +kernel)

theorem complete_dot_20_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279379613751) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 37
    fullFactorRow20 fullFactorRow37 full_factor_row20_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_20_37 :
    IntegerResidualGenerated.K0.EntryIdentity 20 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 37
    (-637357154710120020) (-73318010121477) (-88279379613751)
    (full_gram_row20_query 37) (full_residual_row20_query 37)
    complete_dot_20_37 (by decide +kernel)

theorem complete_dot_20_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589054944449 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 38
    fullFactorRow20 fullFactorRow38 full_factor_row20_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_20_38 :
    IntegerResidualGenerated.K0.EntryIdentity 20 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 38
    415779953383582884 49400133493923 57589054944449
    (full_gram_row20_query 38) (full_residual_row20_query 38)
    complete_dot_20_38 (by decide +kernel)

theorem complete_dot_20_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589052196290 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 39
    fullFactorRow20 fullFactorRow39 full_factor_row20_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_20_39 :
    IntegerResidualGenerated.K0.EntryIdentity 20 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 39
    415779953383582884 69241217641830 57589052196290
    (full_gram_row20_query 39) (full_residual_row20_query 39)
    complete_dot_20_39 (by decide +kernel)

theorem complete_dot_20_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589054031444 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 40
    fullFactorRow20 fullFactorRow40 full_factor_row20_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_20_40 :
    IntegerResidualGenerated.K0.EntryIdentity 20 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 40
    415779953383582884 55991822341788 57589054031444
    (full_gram_row20_query 40) (full_residual_row20_query 40)
    complete_dot_20_40 (by decide +kernel)

theorem complete_dot_20_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 41 k) = 17551932956425 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 41
    fullFactorRow20 fullFactorRow41 full_factor_row20_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_20_41 :
    IntegerResidualGenerated.K0.EntryIdentity 20 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 41
    126720950987036340 (-20669571051525) 17551932956425
    (full_gram_row20_query 41) (full_residual_row20_query 41)
    complete_dot_20_41 (by decide +kernel)

theorem complete_dot_20_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843235654288 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 42
    fullFactorRow20 fullFactorRow42 full_factor_row20_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_20_42 :
    IntegerResidualGenerated.K0.EntryIdentity 20 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 42
    172142765725633560 16716167723376 23843235654288
    (full_gram_row20_query 42) (full_residual_row20_query 42)
    complete_dot_20_42 (by decide +kernel)

theorem complete_dot_20_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 20 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843238562869 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 20 43
    fullFactorRow20 fullFactorRow43 full_factor_row20_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_20_43 :
    IntegerResidualGenerated.K0.EntryIdentity 20 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 20 43
    172142765725633560 (-4283126848737) 23843238562869
    (full_gram_row20_query 43) (full_residual_row20_query 43)
    complete_dot_20_43 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
