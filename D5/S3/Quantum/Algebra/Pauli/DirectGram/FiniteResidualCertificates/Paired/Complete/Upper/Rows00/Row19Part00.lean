/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row19Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row19Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_19_19
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_19_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 19 k) = 538254965681867 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 19
    fullFactorRow19 fullFactorRow19 full_factor_row19_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_19_19 :
    IntegerResidualGenerated.H0.EntryIdentity 19 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 19
    1033860157683250755 1917199223009660733 538254965681867
    (full_gram_row19_query 19) (full_residual_row19_query 19)
    complete_dot_19_19 (by decide +kernel)

theorem complete_dot_19_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 20 k) = (-45535398223009) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 20
    fullFactorRow19 fullFactorRow20 full_factor_row19_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_19_20 :
    IntegerResidualGenerated.H0.EntryIdentity 19 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 20
    (-87300526805747190) (-15797196112191) (-45535398223009)
    (full_gram_row19_query 20) (full_residual_row19_query 20)
    complete_dot_19_20 (by decide +kernel)

theorem complete_dot_19_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 21 k) = (-45535397760853) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 21
    fullFactorRow19 fullFactorRow21 full_factor_row19_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_19_21 :
    IntegerResidualGenerated.H0.EntryIdentity 19 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 21
    (-87300526805747190) (-16683242057547) (-45535397760853)
    (full_gram_row19_query 21) (full_residual_row19_query 21)
    complete_dot_19_21 (by decide +kernel)

theorem complete_dot_19_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 22 k) = (-45535396661975) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 22
    fullFactorRow19 fullFactorRow22 full_factor_row19_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_19_22 :
    IntegerResidualGenerated.H0.EntryIdentity 19 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 22
    (-87300526805747190) (-18790012058025) (-45535396661975)
    (full_gram_row19_query 22) (full_residual_row19_query 22)
    complete_dot_19_22 (by decide +kernel)

theorem complete_dot_19_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 23 k) = 18031327285021 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 23
    fullFactorRow19 fullFactorRow23 full_factor_row19_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_19_23 :
    IntegerResidualGenerated.H0.EntryIdentity 19 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 23
    34569671460686817 (-7241482729221) 18031327285021
    (full_gram_row19_query 23) (full_residual_row19_query 23)
    complete_dot_19_23 (by decide +kernel)

theorem complete_dot_19_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 24 k) = 164242045014134 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 24
    fullFactorRow19 fullFactorRow24 full_factor_row19_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_19_24 :
    IntegerResidualGenerated.H0.EntryIdentity 19 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 24
    314885014005015168 1061872449066 164242045014134
    (full_gram_row19_query 24) (full_residual_row19_query 24)
    complete_dot_19_24 (by decide +kernel)

theorem complete_dot_19_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 25 k) = 164242046621069 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 25
    fullFactorRow19 fullFactorRow25 full_factor_row19_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_19_25 :
    IntegerResidualGenerated.H0.EntryIdentity 19 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 25
    314885014005015168 (-2018944939869) 164242046621069
    (full_gram_row19_query 25) (full_residual_row19_query 25)
    complete_dot_19_25 (by decide +kernel)

theorem complete_dot_19_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 26 k) = 345935819612263 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 26
    fullFactorRow19 fullFactorRow26 full_factor_row19_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_19_26 :
    IntegerResidualGenerated.H0.EntryIdentity 19 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 26
    663228514322475860 15026025624137 345935819612263
    (full_gram_row19_query 26) (full_residual_row19_query 26)
    complete_dot_19_26 (by decide +kernel)

theorem complete_dot_19_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 27 k) = 984650603514 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 27
    fullFactorRow19 fullFactorRow27 full_factor_row19_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_19_27 :
    IntegerResidualGenerated.H0.EntryIdentity 19 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 27
    1887770547152490 (-2574555154314) 984650603514
    (full_gram_row19_query 27) (full_residual_row19_query 27)
    complete_dot_19_27 (by decide +kernel)

theorem complete_dot_19_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 28 k) = 984651065670 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 28
    fullFactorRow19 fullFactorRow28 full_factor_row19_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_19_28 :
    IntegerResidualGenerated.H0.EntryIdentity 19 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 28
    1887770547152490 (-3460601099670) 984651065670
    (full_gram_row19_query 28) (full_residual_row19_query 28)
    complete_dot_19_28 (by decide +kernel)

theorem complete_dot_19_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 29 k) = 984652164548 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 29
    fullFactorRow19 fullFactorRow29 full_factor_row19_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_19_29 :
    IntegerResidualGenerated.H0.EntryIdentity 19 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 29
    1887770547152490 (-5567371100148) 984652164548
    (full_gram_row19_query 29) (full_residual_row19_query 29)
    complete_dot_19_29 (by decide +kernel)

theorem complete_dot_19_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031327285021 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 30
    fullFactorRow19 fullFactorRow30 full_factor_row19_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_19_30 :
    IntegerResidualGenerated.H0.EntryIdentity 19 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 30
    34569671460686817 (-7241482729221) 18031327285021
    (full_gram_row19_query 30) (full_residual_row19_query 30)
    complete_dot_19_30 (by decide +kernel)

theorem complete_dot_19_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 31 k) = 164242045014134 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 31
    fullFactorRow19 fullFactorRow31 full_factor_row19_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_19_31 :
    IntegerResidualGenerated.H0.EntryIdentity 19 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 31
    314885014005015168 1061872449066 164242045014134
    (full_gram_row19_query 31) (full_residual_row19_query 31)
    complete_dot_19_31 (by decide +kernel)

theorem complete_dot_19_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 32 k) = 164242046621069 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 32
    fullFactorRow19 fullFactorRow32 full_factor_row19_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_19_32 :
    IntegerResidualGenerated.H0.EntryIdentity 19 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 32
    314885014005015168 (-2018944939869) 164242046621069
    (full_gram_row19_query 32) (full_residual_row19_query 32)
    complete_dot_19_32 (by decide +kernel)

theorem complete_dot_19_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 33 k) = 345935819612263 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 33
    fullFactorRow19 fullFactorRow33 full_factor_row19_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_19_33 :
    IntegerResidualGenerated.H0.EntryIdentity 19 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 33
    663228514322475860 15026025624137 345935819612263
    (full_gram_row19_query 33) (full_residual_row19_query 33)
    complete_dot_19_33 (by decide +kernel)

theorem complete_dot_19_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 34 k) = 984650603514 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 34
    fullFactorRow19 fullFactorRow34 full_factor_row19_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_19_34 :
    IntegerResidualGenerated.H0.EntryIdentity 19 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 34
    1887770547152490 (-2574555154314) 984650603514
    (full_gram_row19_query 34) (full_residual_row19_query 34)
    complete_dot_19_34 (by decide +kernel)

theorem complete_dot_19_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 35 k) = 984651065670 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 35
    fullFactorRow19 fullFactorRow35 full_factor_row19_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_19_35 :
    IntegerResidualGenerated.H0.EntryIdentity 19 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 35
    1887770547152490 (-3460601099670) 984651065670
    (full_gram_row19_query 35) (full_residual_row19_query 35)
    complete_dot_19_35 (by decide +kernel)

theorem complete_dot_19_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 36 k) = 984652164548 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 36
    fullFactorRow19 fullFactorRow36 full_factor_row19_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_19_36 :
    IntegerResidualGenerated.H0.EntryIdentity 19 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 36
    1887770547152490 (-5567371100148) 984652164548
    (full_gram_row19_query 36) (full_residual_row19_query 36)
    complete_dot_19_36 (by decide +kernel)

theorem complete_dot_19_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683527434530) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 37
    fullFactorRow19 fullFactorRow37 full_factor_row19_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_19_37 :
    IntegerResidualGenerated.H0.EntryIdentity 19 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 37
    (-181527332438635040) 21042373310530 (-94683527434530)
    (full_gram_row19_query 37) (full_residual_row19_query 37)
    complete_dot_19_37 (by decide +kernel)

theorem complete_dot_19_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 38 k) = 984638261872 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 38
    fullFactorRow19 fullFactorRow38 full_factor_row19_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_19_38 :
    IntegerResidualGenerated.H0.EntryIdentity 19 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 38
    1887770547152490 21086853229728 984638261872
    (full_gram_row19_query 38) (full_residual_row19_query 38)
    complete_dot_19_38 (by decide +kernel)

theorem complete_dot_19_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 39 k) = 984652754607 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 39
    fullFactorRow19 fullFactorRow39 full_factor_row19_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_19_39 :
    IntegerResidualGenerated.H0.EntryIdentity 19 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 39
    1887770547152490 (-6698632805007) 984652754607
    (full_gram_row19_query 39) (full_residual_row19_query 39)
    complete_dot_19_39 (by decide +kernel)

theorem complete_dot_19_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 40 k) = (-45535408669223) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 40
    fullFactorRow19 fullFactorRow40 full_factor_row19_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_19_40 :
    IntegerResidualGenerated.H0.EntryIdentity 19 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 40
    (-87300526805747190) 4230295814823 (-45535408669223)
    (full_gram_row19_query 40) (full_residual_row19_query 40)
    complete_dot_19_40 (by decide +kernel)

theorem complete_dot_19_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 41 k) = (-78723917787497) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 41
    fullFactorRow19 fullFactorRow41 full_factor_row19_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_19_41 :
    IntegerResidualGenerated.H0.EntryIdentity 19 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 41
    (-150929568841545780) 5064561255897 (-78723917787497)
    (full_gram_row19_query 41) (full_residual_row19_query 41)
    complete_dot_19_41 (by decide +kernel)

theorem complete_dot_19_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 19 k * IntegerResidualGenerated.H0.cnum 42 k) = (-78723917325341) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 19 42
    fullFactorRow19 fullFactorRow42 full_factor_row19_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_19_42 :
    IntegerResidualGenerated.H0.EntryIdentity 19 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 19 42
    (-150929568841545780) 4178515310541 (-78723917325341)
    (full_gram_row19_query 42) (full_residual_row19_query 42)
    complete_dot_19_42 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_19_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 19 k) = 159745023056319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 19
    fullFactorRow19 fullFactorRow19 full_factor_row19_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_19_19 :
    IntegerResidualGenerated.K0.EntryIdentity 19 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 19
    1160542665345899385 7219860999509989413 159745023056319
    (full_gram_row19_query 19) (full_residual_row19_query 19)
    complete_dot_19_19 (by decide +kernel)

theorem complete_dot_19_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 20 k) = 17551932755641 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 20
    fullFactorRow19 fullFactorRow20 full_factor_row19_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_19_20 :
    IntegerResidualGenerated.K0.EntryIdentity 19 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 20
    126720950987036340 (-19219956149493) 17551932755641
    (full_gram_row19_query 20) (full_residual_row19_query 20)
    complete_dot_19_20 (by decide +kernel)

theorem complete_dot_19_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 21 k) = 17551936926102 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 21
    fullFactorRow19 fullFactorRow21 full_factor_row19_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_19_21 :
    IntegerResidualGenerated.K0.EntryIdentity 19 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 21
    126720950987036340 (-49329737874846) 17551936926102
    (full_gram_row19_query 21) (full_residual_row19_query 21)
    complete_dot_19_21 (by decide +kernel)

theorem complete_dot_19_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 22 k) = 17551934426041 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 22
    fullFactorRow19 fullFactorRow22 full_factor_row19_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_19_22 :
    IntegerResidualGenerated.K0.EntryIdentity 19 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 22
    126720950987036340 (-31279864968693) 17551934426041
    (full_gram_row19_query 22) (full_residual_row19_query 22)
    complete_dot_19_22 (by decide +kernel)

theorem complete_dot_19_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 23 k) = (-65128779918332) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 23
    fullFactorRow19 fullFactorRow23 full_factor_row19_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_19_23 :
    IntegerResidualGenerated.K0.EntryIdentity 19 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 23
    (-470215009082123910) (-2304808331364) (-65128779918332)
    (full_gram_row19_query 23) (full_residual_row19_query 23)
    complete_dot_19_23 (by decide +kernel)

theorem complete_dot_19_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 24 k) = 30028046481453 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 24
    fullFactorRow19 fullFactorRow24 full_factor_row19_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_19_24 :
    IntegerResidualGenerated.K0.EntryIdentity 19 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 24
    216795638824744320 (-40404795050169) 30028046481453
    (full_gram_row19_query 24) (full_residual_row19_query 24)
    complete_dot_19_24 (by decide +kernel)

theorem complete_dot_19_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 25 k) = 30028041435846 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 25
    fullFactorRow19 fullFactorRow25 full_factor_row19_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_19_25 :
    IntegerResidualGenerated.K0.EntryIdentity 19 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 25
    216795638824744320 (-3976657862958) 30028041435846
    (full_gram_row19_query 25) (full_residual_row19_query 25)
    complete_dot_19_25 (by decide +kernel)

theorem complete_dot_19_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 26 k) = 90385130557165 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 26
    fullFactorRow19 fullFactorRow26 full_factor_row19_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_19_26 :
    IntegerResidualGenerated.K0.EntryIdentity 19 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 26
    652560175251144105 50053049281455 90385130557165
    (full_gram_row19_query 26) (full_residual_row19_query 26)
    complete_dot_19_26 (by decide +kernel)

theorem complete_dot_19_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 27 k) = 23843239491070 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 27
    fullFactorRow19 fullFactorRow27 full_factor_row19_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_19_27 :
    IntegerResidualGenerated.K0.EntryIdentity 19 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 27
    172142765725633560 (-10984527367110) 23843239491070
    (full_gram_row19_query 27) (full_residual_row19_query 27)
    complete_dot_19_27 (by decide +kernel)

theorem complete_dot_19_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 28 k) = 23843243661531 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 28
    fullFactorRow19 fullFactorRow28 full_factor_row19_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_19_28 :
    IntegerResidualGenerated.K0.EntryIdentity 19 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 28
    172142765725633560 (-41094309092463) 23843243661531
    (full_gram_row19_query 28) (full_residual_row19_query 28)
    complete_dot_19_28 (by decide +kernel)

theorem complete_dot_19_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 29 k) = 23843241161470 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 29
    fullFactorRow19 fullFactorRow29 full_factor_row19_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_19_29 :
    IntegerResidualGenerated.K0.EntryIdentity 19 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 29
    172142765725633560 (-23044436186310) 23843241161470
    (full_gram_row19_query 29) (full_residual_row19_query 29)
    complete_dot_19_29 (by decide +kernel)

theorem complete_dot_19_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128779918332) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 30
    fullFactorRow19 fullFactorRow30 full_factor_row19_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_19_30 :
    IntegerResidualGenerated.K0.EntryIdentity 19 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 30
    (-470215009082123910) (-2304808331364) (-65128779918332)
    (full_gram_row19_query 30) (full_residual_row19_query 30)
    complete_dot_19_30 (by decide +kernel)

theorem complete_dot_19_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 31 k) = 30028046481453 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 31
    fullFactorRow19 fullFactorRow31 full_factor_row19_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_19_31 :
    IntegerResidualGenerated.K0.EntryIdentity 19 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 31
    216795638824744320 (-40404795050169) 30028046481453
    (full_gram_row19_query 31) (full_residual_row19_query 31)
    complete_dot_19_31 (by decide +kernel)

theorem complete_dot_19_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 32 k) = 30028041435846 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 32
    fullFactorRow19 fullFactorRow32 full_factor_row19_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_19_32 :
    IntegerResidualGenerated.K0.EntryIdentity 19 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 32
    216795638824744320 (-3976657862958) 30028041435846
    (full_gram_row19_query 32) (full_residual_row19_query 32)
    complete_dot_19_32 (by decide +kernel)

theorem complete_dot_19_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 33 k) = 90385130557165 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 33
    fullFactorRow19 fullFactorRow33 full_factor_row19_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_19_33 :
    IntegerResidualGenerated.K0.EntryIdentity 19 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 33
    652560175251144105 50053049281455 90385130557165
    (full_gram_row19_query 33) (full_residual_row19_query 33)
    complete_dot_19_33 (by decide +kernel)

theorem complete_dot_19_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843239491070 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 34
    fullFactorRow19 fullFactorRow34 full_factor_row19_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_19_34 :
    IntegerResidualGenerated.K0.EntryIdentity 19 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 34
    172142765725633560 (-10984527367110) 23843239491070
    (full_gram_row19_query 34) (full_residual_row19_query 34)
    complete_dot_19_34 (by decide +kernel)

theorem complete_dot_19_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843243661531 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 35
    fullFactorRow19 fullFactorRow35 full_factor_row19_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_19_35 :
    IntegerResidualGenerated.K0.EntryIdentity 19 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 35
    172142765725633560 (-41094309092463) 23843243661531
    (full_gram_row19_query 35) (full_residual_row19_query 35)
    complete_dot_19_35 (by decide +kernel)

theorem complete_dot_19_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843241161470 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 36
    fullFactorRow19 fullFactorRow36 full_factor_row19_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_19_36 :
    IntegerResidualGenerated.K0.EntryIdentity 19 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 36
    172142765725633560 (-23044436186310) 23843241161470
    (full_gram_row19_query 36) (full_residual_row19_query 36)
    complete_dot_19_36 (by decide +kernel)

theorem complete_dot_19_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279383857115) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 37
    fullFactorRow19 fullFactorRow37 full_factor_row19_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_19_37 :
    IntegerResidualGenerated.K0.EntryIdentity 19 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 37
    (-637357154710120020) (-42681885285105) (-88279383857115)
    (full_gram_row19_query 37) (full_residual_row19_query 37)
    complete_dot_19_37 (by decide +kernel)

theorem complete_dot_19_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843241996208 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 38
    fullFactorRow19 fullFactorRow38 full_factor_row19_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_19_38 :
    IntegerResidualGenerated.K0.EntryIdentity 19 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 38
    172142765725633560 (-29071055060784) 23843241996208
    (full_gram_row19_query 38) (full_residual_row19_query 38)
    complete_dot_19_38 (by decide +kernel)

theorem complete_dot_19_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843243714019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 39
    fullFactorRow19 fullFactorRow39 full_factor_row19_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_19_39 :
    IntegerResidualGenerated.K0.EntryIdentity 19 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 39
    172142765725633560 (-41473260537687) 23843243714019
    (full_gram_row19_query 39) (full_residual_row19_query 39)
    complete_dot_19_39 (by decide +kernel)

theorem complete_dot_19_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 40 k) = 17551925162900 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 40
    fullFactorRow19 fullFactorRow40 full_factor_row19_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_19_40 :
    IntegerResidualGenerated.K0.EntryIdentity 19 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 40
    126720950987036340 35597910318300 17551925162900
    (full_gram_row19_query 40) (full_residual_row19_query 40)
    complete_dot_19_40 (by decide +kernel)

theorem complete_dot_19_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 41 k) = 57589065041781 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 41
    fullFactorRow19 fullFactorRow41 full_factor_row19_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_19_41 :
    IntegerResidualGenerated.K0.EntryIdentity 19 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 41
    415779953383582884 (-23500311451713) 57589065041781
    (full_gram_row19_query 41) (full_residual_row19_query 41)
    complete_dot_19_41 (by decide +kernel)

theorem complete_dot_19_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 19 k * IntegerResidualGenerated.K0.cnum 42 k) = 57589069212242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 19 42
    fullFactorRow19 fullFactorRow42 full_factor_row19_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_19_42 :
    IntegerResidualGenerated.K0.EntryIdentity 19 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 19 42
    415779953383582884 (-53610093177066) 57589069212242
    (full_gram_row19_query 42) (full_residual_row19_query 42)
    complete_dot_19_42 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
