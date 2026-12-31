/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row16Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row16Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_16_16
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_16_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 16 k) = 384830434709190 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 16
    fullFactorRow16 fullFactorRow16 full_factor_row16_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_16_16 :
    IntegerResidualGenerated.H0.EntryIdentity 16 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 16
    739714495112656635 1917200857762857810 384830434709190
    (full_gram_row16_query 16) (full_residual_row16_query 16)
    complete_dot_16_16 (by decide +kernel)

theorem complete_dot_16_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 17 k) = (-70623366965484) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 17
    fullFactorRow16 fullFactorRow17 full_factor_row16_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_16_17 :
    IntegerResidualGenerated.H0.EntryIdentity 16 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 17
    (-135399175439062260) 14330530630284 (-70623366965484)
    (full_gram_row16_query 17) (full_residual_row16_query 17)
    complete_dot_16_17 (by decide +kernel)

theorem complete_dot_16_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 18 k) = (-70623361243834) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 18
    fullFactorRow16 fullFactorRow18 full_factor_row16_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_16_18 :
    IntegerResidualGenerated.H0.EntryIdentity 16 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 18
    (-135399175439062260) 3360977528634 (-70623361243834)
    (full_gram_row16_query 18) (full_residual_row16_query 18)
    complete_dot_16_18 (by decide +kernel)

theorem complete_dot_16_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 19 k) = (-70623365156185) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 19
    fullFactorRow16 fullFactorRow19 full_factor_row16_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_16_19 :
    IntegerResidualGenerated.H0.EntryIdentity 16 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 19
    (-135399175439062260) 10861740778185 (-70623365156185)
    (full_gram_row16_query 19) (full_residual_row16_query 19)
    complete_dot_16_19 (by decide +kernel)

theorem complete_dot_16_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 20 k) = (-70623367758273) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 20
    fullFactorRow16 fullFactorRow20 full_factor_row16_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_16_20 :
    IntegerResidualGenerated.H0.EntryIdentity 16 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 20
    (-135399175439062260) 15850466493873 (-70623367758273)
    (full_gram_row16_query 20) (full_residual_row16_query 20)
    complete_dot_16_20 (by decide +kernel)

theorem complete_dot_16_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 21 k) = (-70623363094108) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 21
    fullFactorRow16 fullFactorRow21 full_factor_row16_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_16_21 :
    IntegerResidualGenerated.H0.EntryIdentity 16 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 21
    (-135399175439062260) 6908324691708 (-70623363094108)
    (full_gram_row16_query 21) (full_residual_row16_query 21)
    complete_dot_16_21 (by decide +kernel)

theorem complete_dot_16_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 22 k) = (-70623361984034) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 22
    fullFactorRow16 fullFactorRow22 full_factor_row16_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_16_22 :
    IntegerResidualGenerated.H0.EntryIdentity 16 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 22
    (-135399175439062260) 4780089708834 (-70623361984034)
    (full_gram_row16_query 22) (full_residual_row16_query 22)
    complete_dot_16_22 (by decide +kernel)

theorem complete_dot_16_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 23 k) = 108242457905694 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 23
    fullFactorRow16 fullFactorRow23 full_factor_row16_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_16_23 :
    IntegerResidualGenerated.H0.EntryIdentity 16 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 23
    207522555943481460 7404227017506 108242457905694
    (full_gram_row16_query 23) (full_residual_row16_query 23)
    complete_dot_16_23 (by decide +kernel)

theorem complete_dot_16_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 24 k) = 18031313595060 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 24
    fullFactorRow16 fullFactorRow24 full_factor_row16_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_16_24 :
    IntegerResidualGenerated.H0.EntryIdentity 16 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 24
    34569671460686817 19004924189940 18031313595060
    (full_gram_row16_query 24) (full_residual_row16_query 24)
    complete_dot_16_24 (by decide +kernel)

theorem complete_dot_16_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 25 k) = 18031319316710 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 25
    fullFactorRow16 fullFactorRow25 full_factor_row16_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_16_25 :
    IntegerResidualGenerated.H0.EntryIdentity 16 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 25
    34569671460686817 8035371088290 18031319316710
    (full_gram_row16_query 25) (full_residual_row16_query 25)
    complete_dot_16_25 (by decide +kernel)

theorem complete_dot_16_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 26 k) = 18031315404359 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 26
    fullFactorRow16 fullFactorRow26 full_factor_row16_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_16_26 :
    IntegerResidualGenerated.H0.EntryIdentity 16 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 26
    34569671460686817 15536134337841 18031315404359
    (full_gram_row16_query 26) (full_residual_row16_query 26)
    complete_dot_16_26 (by decide +kernel)

theorem complete_dot_16_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 27 k) = 18031312802271 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 27
    fullFactorRow16 fullFactorRow27 full_factor_row16_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_16_27 :
    IntegerResidualGenerated.H0.EntryIdentity 16 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 27
    34569671460686817 20524860053529 18031312802271
    (full_gram_row16_query 27) (full_residual_row16_query 27)
    complete_dot_16_27 (by decide +kernel)

theorem complete_dot_16_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 28 k) = 18031317466436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 28
    fullFactorRow16 fullFactorRow28 full_factor_row16_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_16_28 :
    IntegerResidualGenerated.H0.EntryIdentity 16 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 28
    34569671460686817 11582718251364 18031317466436
    (full_gram_row16_query 28) (full_residual_row16_query 28)
    complete_dot_16_28 (by decide +kernel)

theorem complete_dot_16_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 29 k) = 18031318576510 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 29
    fullFactorRow16 fullFactorRow29 full_factor_row16_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_16_29 :
    IntegerResidualGenerated.H0.EntryIdentity 16 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 29
    34569671460686817 9454483268490 18031318576510
    (full_gram_row16_query 29) (full_residual_row16_query 29)
    complete_dot_16_29 (by decide +kernel)

theorem complete_dot_16_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 30 k) = 108242457905694 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 30
    fullFactorRow16 fullFactorRow30 full_factor_row16_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_16_30 :
    IntegerResidualGenerated.H0.EntryIdentity 16 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 30
    207522555943481460 7404227017506 108242457905694
    (full_gram_row16_query 30) (full_residual_row16_query 30)
    complete_dot_16_30 (by decide +kernel)

theorem complete_dot_16_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 31 k) = 18031313595060 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 31
    fullFactorRow16 fullFactorRow31 full_factor_row16_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_16_31 :
    IntegerResidualGenerated.H0.EntryIdentity 16 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 31
    34569671460686817 19004924189940 18031313595060
    (full_gram_row16_query 31) (full_residual_row16_query 31)
    complete_dot_16_31 (by decide +kernel)

theorem complete_dot_16_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 32 k) = 18031319316710 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 32
    fullFactorRow16 fullFactorRow32 full_factor_row16_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_16_32 :
    IntegerResidualGenerated.H0.EntryIdentity 16 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 32
    34569671460686817 8035371088290 18031319316710
    (full_gram_row16_query 32) (full_residual_row16_query 32)
    complete_dot_16_32 (by decide +kernel)

theorem complete_dot_16_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 33 k) = 18031315404359 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 33
    fullFactorRow16 fullFactorRow33 full_factor_row16_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_16_33 :
    IntegerResidualGenerated.H0.EntryIdentity 16 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 33
    34569671460686817 15536134337841 18031315404359
    (full_gram_row16_query 33) (full_residual_row16_query 33)
    complete_dot_16_33 (by decide +kernel)

theorem complete_dot_16_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 34 k) = 18031312802271 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 34
    fullFactorRow16 fullFactorRow34 full_factor_row16_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_16_34 :
    IntegerResidualGenerated.H0.EntryIdentity 16 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 34
    34569671460686817 20524860053529 18031312802271
    (full_gram_row16_query 34) (full_residual_row16_query 34)
    complete_dot_16_34 (by decide +kernel)

theorem complete_dot_16_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 35 k) = 18031317466436 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 35
    fullFactorRow16 fullFactorRow35 full_factor_row16_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_16_35 :
    IntegerResidualGenerated.H0.EntryIdentity 16 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 35
    34569671460686817 11582718251364 18031317466436
    (full_gram_row16_query 35) (full_residual_row16_query 35)
    complete_dot_16_35 (by decide +kernel)

theorem complete_dot_16_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 36 k) = 18031318576510 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 36
    fullFactorRow16 fullFactorRow36 full_factor_row16_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_16_36 :
    IntegerResidualGenerated.H0.EntryIdentity 16 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 36
    34569671460686817 9454483268490 18031318576510
    (full_gram_row16_query 36) (full_residual_row16_query 36)
    complete_dot_16_36 (by decide +kernel)

theorem complete_dot_16_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481458941534 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 37
    fullFactorRow16 fullFactorRow37 full_factor_row16_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_16_37 :
    IntegerResidualGenerated.H0.EntryIdentity 16 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 37
    215649548603409804 (-16960758122334) 112481458941534
    (full_gram_row16_query 37) (full_residual_row16_query 37)
    complete_dot_16_37 (by decide +kernel)

theorem complete_dot_16_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 38 k) = (-94683518234580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 38
    fullFactorRow16 fullFactorRow38 full_factor_row16_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_16_38 :
    IntegerResidualGenerated.H0.EntryIdentity 16 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 38
    (-181527332438635040) 3404219970580 (-94683518234580)
    (full_gram_row16_query 38) (full_residual_row16_query 38)
    complete_dot_16_38 (by decide +kernel)

theorem complete_dot_16_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 39 k) = (-94683512512930) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 39
    fullFactorRow16 fullFactorRow39 full_factor_row16_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_16_39 :
    IntegerResidualGenerated.H0.EntryIdentity 16 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 39
    (-181527332438635040) (-7565333131070) (-94683512512930)
    (full_gram_row16_query 39) (full_residual_row16_query 39)
    complete_dot_16_39 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_16_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 16 k) = 313169550147800 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 16
    fullFactorRow16 fullFactorRow16 full_factor_row16_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_16_16 :
    IntegerResidualGenerated.K0.EntryIdentity 16 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 16
    2268232945443962145 7219882864729695600 313169550147800
    (full_gram_row16_query 16) (full_residual_row16_query 16)
    complete_dot_16_16 (by decide +kernel)

theorem complete_dot_16_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 17 k) = (-112905097920585) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 17
    fullFactorRow16 fullFactorRow17 full_factor_row16_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_16_17 :
    IntegerResidualGenerated.K0.EntryIdentity 16 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 17
    (-815149241816210840) (-64286815112795) (-112905097920585)
    (full_gram_row16_query 17) (full_residual_row16_query 17)
    complete_dot_16_17 (by decide +kernel)

theorem complete_dot_16_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 18 k) = (-112905101519105) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 18
    fullFactorRow16 fullFactorRow18 full_factor_row16_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_16_18 :
    IntegerResidualGenerated.K0.EntryIdentity 16 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 18
    (-815149241816210840) (-38306317576835) (-112905101519105)
    (full_gram_row16_query 18) (full_residual_row16_query 18)
    complete_dot_16_18 (by decide +kernel)

theorem complete_dot_16_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 19 k) = (-112905098417356) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 19
    fullFactorRow16 fullFactorRow19 full_factor_row16_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_16_19 :
    IntegerResidualGenerated.K0.EntryIdentity 16 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 19
    (-815149241816210840) (-60700241259812) (-112905098417356)
    (full_gram_row16_query 19) (full_residual_row16_query 19)
    complete_dot_16_19 (by decide +kernel)

theorem complete_dot_16_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 20 k) = (-112905097218002) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 20
    fullFactorRow16 fullFactorRow20 full_factor_row16_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_16_20 :
    IntegerResidualGenerated.K0.EntryIdentity 16 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 20
    (-815149241816210840) (-69359304886454) (-112905097218002)
    (full_gram_row16_query 20) (full_residual_row16_query 20)
    complete_dot_16_20 (by decide +kernel)

theorem complete_dot_16_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 21 k) = (-112905098803799) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 21
    fullFactorRow16 fullFactorRow21 full_factor_row16_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_16_21 :
    IntegerResidualGenerated.K0.EntryIdentity 16 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 21
    (-815149241816210840) (-57910210522373) (-112905098803799)
    (full_gram_row16_query 21) (full_residual_row16_query 21)
    complete_dot_16_21 (by decide +kernel)

theorem complete_dot_16_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 22 k) = (-112905099780371) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 22
    fullFactorRow16 fullFactorRow22 full_factor_row16_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_16_22 :
    IntegerResidualGenerated.K0.EntryIdentity 16 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 22
    (-815149241816210840) (-50859582364217) (-112905099780371)
    (full_gram_row16_query 22) (full_residual_row16_query 22)
    complete_dot_16_22 (by decide +kernel)

theorem complete_dot_16_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 23 k) = 160840451619294 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 23
    fullFactorRow16 fullFactorRow23 full_factor_row16_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_16_23 :
    IntegerResidualGenerated.K0.EntryIdentity 16 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 23
    1161231628368748860 78459963759738 160840451619294
    (full_gram_row16_query 23) (full_residual_row16_query 23)
    complete_dot_16_23 (by decide +kernel)

theorem complete_dot_16_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 24 k) = (-65128779614036) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 24
    fullFactorRow16 fullFactorRow24 full_factor_row16_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_16_24 :
    IntegerResidualGenerated.K0.EntryIdentity 16 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 24
    (-470215009082123910) (-4501756376172) (-65128779614036)
    (full_gram_row16_query 24) (full_residual_row16_query 24)
    complete_dot_16_24 (by decide +kernel)

theorem complete_dot_16_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 25 k) = (-65128783212556) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 25
    fullFactorRow16 fullFactorRow25 full_factor_row16_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_16_25 :
    IntegerResidualGenerated.K0.EntryIdentity 16 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 25
    (-470215009082123910) 21478741159788 (-65128783212556)
    (full_gram_row16_query 25) (full_residual_row16_query 25)
    complete_dot_16_25 (by decide +kernel)

theorem complete_dot_16_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 26 k) = (-65128780110807) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 26
    fullFactorRow16 fullFactorRow26 full_factor_row16_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_16_26 :
    IntegerResidualGenerated.K0.EntryIdentity 16 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 26
    (-470215009082123910) (-915182523189) (-65128780110807)
    (full_gram_row16_query 26) (full_residual_row16_query 26)
    complete_dot_16_26 (by decide +kernel)

theorem complete_dot_16_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 27 k) = (-65128778911453) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 27
    fullFactorRow16 fullFactorRow27 full_factor_row16_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_16_27 :
    IntegerResidualGenerated.K0.EntryIdentity 16 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 27
    (-470215009082123910) (-9574246149831) (-65128778911453)
    (full_gram_row16_query 27) (full_residual_row16_query 27)
    complete_dot_16_27 (by decide +kernel)

theorem complete_dot_16_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 28 k) = (-65128780497250) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 28
    fullFactorRow16 fullFactorRow28 full_factor_row16_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_16_28 :
    IntegerResidualGenerated.K0.EntryIdentity 16 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 28
    (-470215009082123910) 1874848214250 (-65128780497250)
    (full_gram_row16_query 28) (full_residual_row16_query 28)
    complete_dot_16_28 (by decide +kernel)

theorem complete_dot_16_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 29 k) = (-65128781473822) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 29
    fullFactorRow16 fullFactorRow29 full_factor_row16_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_16_29 :
    IntegerResidualGenerated.K0.EntryIdentity 16 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 29
    (-470215009082123910) 8925476372406 (-65128781473822)
    (full_gram_row16_query 29) (full_residual_row16_query 29)
    complete_dot_16_29 (by decide +kernel)

theorem complete_dot_16_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 30 k) = 160840451619294 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 30
    fullFactorRow16 fullFactorRow30 full_factor_row16_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_16_30 :
    IntegerResidualGenerated.K0.EntryIdentity 16 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 30
    1161231628368748860 78459963759738 160840451619294
    (full_gram_row16_query 30) (full_residual_row16_query 30)
    complete_dot_16_30 (by decide +kernel)

theorem complete_dot_16_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 31 k) = (-65128779614036) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 31
    fullFactorRow16 fullFactorRow31 full_factor_row16_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_16_31 :
    IntegerResidualGenerated.K0.EntryIdentity 16 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 31
    (-470215009082123910) (-4501756376172) (-65128779614036)
    (full_gram_row16_query 31) (full_residual_row16_query 31)
    complete_dot_16_31 (by decide +kernel)

theorem complete_dot_16_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 32 k) = (-65128783212556) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 32
    fullFactorRow16 fullFactorRow32 full_factor_row16_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_16_32 :
    IntegerResidualGenerated.K0.EntryIdentity 16 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 32
    (-470215009082123910) 21478741159788 (-65128783212556)
    (full_gram_row16_query 32) (full_residual_row16_query 32)
    complete_dot_16_32 (by decide +kernel)

theorem complete_dot_16_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 33 k) = (-65128780110807) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 33
    fullFactorRow16 fullFactorRow33 full_factor_row16_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_16_33 :
    IntegerResidualGenerated.K0.EntryIdentity 16 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 33
    (-470215009082123910) (-915182523189) (-65128780110807)
    (full_gram_row16_query 33) (full_residual_row16_query 33)
    complete_dot_16_33 (by decide +kernel)

theorem complete_dot_16_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 34 k) = (-65128778911453) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 34
    fullFactorRow16 fullFactorRow34 full_factor_row16_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_16_34 :
    IntegerResidualGenerated.K0.EntryIdentity 16 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 34
    (-470215009082123910) (-9574246149831) (-65128778911453)
    (full_gram_row16_query 34) (full_residual_row16_query 34)
    complete_dot_16_34 (by decide +kernel)

theorem complete_dot_16_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 35 k) = (-65128780497250) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 35
    fullFactorRow16 fullFactorRow35 full_factor_row16_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_16_35 :
    IntegerResidualGenerated.K0.EntryIdentity 16 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 35
    (-470215009082123910) 1874848214250 (-65128780497250)
    (full_gram_row16_query 35) (full_residual_row16_query 35)
    complete_dot_16_35 (by decide +kernel)

theorem complete_dot_16_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 36 k) = (-65128781473822) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 36
    fullFactorRow16 fullFactorRow36 full_factor_row16_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_16_36 :
    IntegerResidualGenerated.K0.EntryIdentity 16 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 36
    (-470215009082123910) 8925476372406 (-65128781473822)
    (full_gram_row16_query 36) (full_residual_row16_query 36)
    complete_dot_16_36 (by decide +kernel)

theorem complete_dot_16_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798651429296 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 37
    fullFactorRow16 fullFactorRow37 full_factor_row16_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_16_37 :
    IntegerResidualGenerated.K0.EntryIdentity 16 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 37
    1428061476628975320 113603332650192 197798651429296
    (full_gram_row16_query 37) (full_residual_row16_query 37)
    complete_dot_16_37 (by decide +kernel)

theorem complete_dot_16_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 38 k) = (-88279387616119) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 38
    fullFactorRow16 fullFactorRow38 full_factor_row16_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_16_38 :
    IntegerResidualGenerated.K0.EntryIdentity 16 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 38
    (-637357154710120020) (-15542729699013) (-88279387616119)
    (full_gram_row16_query 38) (full_residual_row16_query 38)
    complete_dot_16_38 (by decide +kernel)

theorem complete_dot_16_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 39 k) = (-88279391214639) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 39
    fullFactorRow16 fullFactorRow39 full_factor_row16_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_16_39 :
    IntegerResidualGenerated.K0.EntryIdentity 16 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 39
    (-637357154710120020) 10437767836947 (-88279391214639)
    (full_gram_row16_query 39) (full_residual_row16_query 39)
    complete_dot_16_39 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
