/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row23Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row23Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_23_23
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_23_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 23 k) = 384830449928746 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 23
    fullFactorRow23 fullFactorRow23 full_factor_row23_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_23_23 :
    IntegerResidualGenerated.H0.EntryIdentity 23 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 23
    739714495112656635 1917171678814875054 384830449928746
    (full_gram_row23_query 23) (full_residual_row23_query 23)
    complete_dot_23_23 (by decide +kernel)

theorem complete_dot_23_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 24 k) = (-70623369530458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 24
    fullFactorRow23 fullFactorRow24 full_factor_row23_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_23_24 :
    IntegerResidualGenerated.H0.EntryIdentity 23 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 24
    (-135399175439062260) 19248101348058 (-70623369530458)
    (full_gram_row23_query 24) (full_residual_row23_query 24)
    complete_dot_23_24 (by decide +kernel)

theorem complete_dot_23_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 25 k) = (-70623361380506) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 25
    fullFactorRow23 fullFactorRow25 full_factor_row23_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_23_25 :
    IntegerResidualGenerated.H0.EntryIdentity 23 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 25
    (-135399175439062260) 3623005223706 (-70623361380506)
    (full_gram_row23_query 25) (full_residual_row23_query 25)
    complete_dot_23_25 (by decide +kernel)

theorem complete_dot_23_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 26 k) = (-70623370553702) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 26
    fullFactorRow23 fullFactorRow26 full_factor_row23_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_23_26 :
    IntegerResidualGenerated.H0.EntryIdentity 23 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 26
    (-135399175439062260) 21209865768102 (-70623370553702)
    (full_gram_row23_query 26) (full_residual_row23_query 26)
    complete_dot_23_26 (by decide +kernel)

theorem complete_dot_23_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 27 k) = (-70623376042620) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 27
    fullFactorRow23 fullFactorRow27 full_factor_row23_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_23_27 :
    IntegerResidualGenerated.H0.EntryIdentity 23 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 27
    (-135399175439062260) 31733224846620 (-70623376042620)
    (full_gram_row23_query 27) (full_residual_row23_query 27)
    complete_dot_23_27 (by decide +kernel)

theorem complete_dot_23_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 28 k) = (-70623370895671) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 28
    fullFactorRow23 fullFactorRow28 full_factor_row23_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_23_28 :
    IntegerResidualGenerated.H0.EntryIdentity 23 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 28
    (-135399175439062260) 21865489076871 (-70623370895671)
    (full_gram_row23_query 28) (full_residual_row23_query 28)
    complete_dot_23_28 (by decide +kernel)

theorem complete_dot_23_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 29 k) = (-70623364318325) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 29
    fullFactorRow23 fullFactorRow29 full_factor_row23_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_23_29 :
    IntegerResidualGenerated.H0.EntryIdentity 23 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 29
    (-135399175439062260) 9255394748325 (-70623364318325)
    (full_gram_row23_query 29) (full_residual_row23_query 29)
    complete_dot_23_29 (by decide +kernel)

theorem complete_dot_23_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 30 k) = 108242462198314 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 30
    fullFactorRow23 fullFactorRow30 full_factor_row23_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_23_30 :
    IntegerResidualGenerated.H0.EntryIdentity 23 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 30
    207522555943481460 (-825588339114) 108242462198314
    (full_gram_row23_query 30) (full_residual_row23_query 30)
    complete_dot_23_30 (by decide +kernel)

theorem complete_dot_23_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 31 k) = 18031321292162 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 31
    fullFactorRow23 fullFactorRow31 full_factor_row23_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_23_31 :
    IntegerResidualGenerated.H0.EntryIdentity 23 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 31
    34569671460686817 4248032538438 18031321292162
    (full_gram_row23_query 31) (full_residual_row23_query 31)
    complete_dot_23_31 (by decide +kernel)

theorem complete_dot_23_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 32 k) = 18031329442114 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 32
    fullFactorRow23 fullFactorRow32 full_factor_row23_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_23_32 :
    IntegerResidualGenerated.H0.EntryIdentity 23 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 32
    34569671460686817 (-11377063585914) 18031329442114
    (full_gram_row23_query 32) (full_residual_row23_query 32)
    complete_dot_23_32 (by decide +kernel)

theorem complete_dot_23_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 33 k) = 18031320268918 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 33
    fullFactorRow23 fullFactorRow33 full_factor_row23_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_23_33 :
    IntegerResidualGenerated.H0.EntryIdentity 23 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 33
    34569671460686817 6209796958482 18031320268918
    (full_gram_row23_query 33) (full_residual_row23_query 33)
    complete_dot_23_33 (by decide +kernel)

theorem complete_dot_23_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 34 k) = 18031314780000 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 34
    fullFactorRow23 fullFactorRow34 full_factor_row23_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_23_34 :
    IntegerResidualGenerated.H0.EntryIdentity 23 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 34
    34569671460686817 16733156037000 18031314780000
    (full_gram_row23_query 34) (full_residual_row23_query 34)
    complete_dot_23_34 (by decide +kernel)

theorem complete_dot_23_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 35 k) = 18031319926949 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 35
    fullFactorRow23 fullFactorRow35 full_factor_row23_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_23_35 :
    IntegerResidualGenerated.H0.EntryIdentity 23 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 35
    34569671460686817 6865420267251 18031319926949
    (full_gram_row23_query 35) (full_residual_row23_query 35)
    complete_dot_23_35 (by decide +kernel)

theorem complete_dot_23_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 36 k) = 18031326504295 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 36
    fullFactorRow23 fullFactorRow36 full_factor_row23_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_23_36 :
    IntegerResidualGenerated.H0.EntryIdentity 23 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 36
    34569671460686817 (-5744674061295) 18031326504295
    (full_gram_row23_query 36) (full_residual_row23_query 36)
    complete_dot_23_36 (by decide +kernel)

theorem complete_dot_23_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481453162667 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 37
    fullFactorRow23 fullFactorRow37 full_factor_row23_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_23_37 :
    IntegerResidualGenerated.H0.EntryIdentity 23 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 37
    215649548603409804 (-5881508531067) 112481453162667
    (full_gram_row23_query 37) (full_residual_row23_query 37)
    complete_dot_23_37 (by decide +kernel)

theorem complete_dot_23_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 38 k) = (-94683523704290) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 38
    fullFactorRow23 fullFactorRow38 full_factor_row23_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_23_38 :
    IntegerResidualGenerated.H0.EntryIdentity 23 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 38
    (-181527332438635040) 13890753452290 (-94683523704290)
    (full_gram_row23_query 38) (full_residual_row23_query 38)
    complete_dot_23_38 (by decide +kernel)

theorem complete_dot_23_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 39 k) = (-94683519820393) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 39
    fullFactorRow23 fullFactorRow39 full_factor_row23_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_23_39 :
    IntegerResidualGenerated.H0.EntryIdentity 23 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 39
    (-181527332438635040) 6444542239993 (-94683519820393)
    (full_gram_row23_query 39) (full_residual_row23_query 39)
    complete_dot_23_39 (by decide +kernel)

theorem complete_dot_23_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 40 k) = (-94683518901587) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 40
    fullFactorRow23 fullFactorRow40 full_factor_row23_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_23_40 :
    IntegerResidualGenerated.H0.EntryIdentity 23 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 40
    (-181527332438635040) 4683006457987 (-94683518901587)
    (full_gram_row23_query 40) (full_residual_row23_query 40)
    complete_dot_23_40 (by decide +kernel)

theorem complete_dot_23_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 41 k) = (-94683523246867) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 41
    fullFactorRow23 fullFactorRow41 full_factor_row23_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_23_41 :
    IntegerResidualGenerated.H0.EntryIdentity 23 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 41
    (-181527332438635040) 13013781619267 (-94683523246867)
    (full_gram_row23_query 41) (full_residual_row23_query 41)
    complete_dot_23_41 (by decide +kernel)

theorem complete_dot_23_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 42 k) = (-94683518811798) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 42
    fullFactorRow23 fullFactorRow42 full_factor_row23_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_23_42 :
    IntegerResidualGenerated.H0.EntryIdentity 23 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 42
    (-181527332438635040) 4510862897398 (-94683518811798)
    (full_gram_row23_query 42) (full_residual_row23_query 42)
    complete_dot_23_42 (by decide +kernel)

theorem complete_dot_23_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 43 k) = (-94683522578720) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 43
    fullFactorRow23 fullFactorRow43 full_factor_row23_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_23_43 :
    IntegerResidualGenerated.H0.EntryIdentity 23 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 43
    (-181527332438635040) 11732809522720 (-94683522578720)
    (full_gram_row23_query 43) (full_residual_row23_query 43)
    complete_dot_23_43 (by decide +kernel)

theorem complete_dot_23_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 44 k) = 18031313259952 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 44
    fullFactorRow23 fullFactorRow44 full_factor_row23_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_23_44 :
    IntegerResidualGenerated.H0.EntryIdentity 23 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 44
    34569671460686817 19647393582648 18031313259952
    (full_gram_row23_query 44) (full_residual_row23_query 44)
    complete_dot_23_44 (by decide +kernel)

theorem complete_dot_23_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 45 k) = (-70623371485452) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 45
    fullFactorRow23 fullFactorRow45 full_factor_row23_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_23_45 :
    IntegerResidualGenerated.H0.EntryIdentity 23 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 45
    (-135399175439062260) 22996217799852 (-70623371485452)
    (full_gram_row23_query 45) (full_residual_row23_query 45)
    complete_dot_23_45 (by decide +kernel)

theorem complete_dot_23_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 23 k * IntegerResidualGenerated.H0.cnum 46 k) = 18031319337168 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 23 46
    fullFactorRow23 fullFactorRow46 full_factor_row23_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_23_46 :
    IntegerResidualGenerated.H0.EntryIdentity 23 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 23 46
    34569671460686817 7996148990232 18031319337168
    (full_gram_row23_query 46) (full_residual_row23_query 46)
    complete_dot_23_46 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_23_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 23 k) = 313169548905317 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 23
    fullFactorRow23 fullFactorRow23 full_factor_row23_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_23_23 :
    IntegerResidualGenerated.K0.EntryIdentity 23 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 23
    2268232945443962145 7219891835174911959 313169548905317
    (full_gram_row23_query 23) (full_residual_row23_query 23)
    complete_dot_23_23 (by decide +kernel)

theorem complete_dot_23_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 24 k) = (-112905099191834) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 24
    fullFactorRow23 fullFactorRow24 full_factor_row23_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_23_24 :
    IntegerResidualGenerated.K0.EntryIdentity 23 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 24
    (-815149241816210840) (-55108685906318) (-112905099191834)
    (full_gram_row23_query 24) (full_residual_row23_query 24)
    complete_dot_23_24 (by decide +kernel)

theorem complete_dot_23_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 25 k) = (-112905104748393) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 25
    fullFactorRow23 fullFactorRow25 full_factor_row23_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_23_25 :
    IntegerResidualGenerated.K0.EntryIdentity 23 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 25
    (-815149241816210840) (-14991591265211) (-112905104748393)
    (full_gram_row23_query 25) (full_residual_row23_query 25)
    complete_dot_23_25 (by decide +kernel)

theorem complete_dot_23_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 26 k) = (-112905102358109) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 26
    fullFactorRow23 fullFactorRow26 full_factor_row23_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_23_26 :
    IntegerResidualGenerated.K0.EntryIdentity 23 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 26
    (-815149241816210840) (-32248899150743) (-112905102358109)
    (full_gram_row23_query 26) (full_residual_row23_query 26)
    complete_dot_23_26 (by decide +kernel)

theorem complete_dot_23_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 27 k) = (-112905099987116) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 27
    fullFactorRow23 fullFactorRow27 full_factor_row23_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_23_27 :
    IntegerResidualGenerated.K0.EntryIdentity 23 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 27
    (-815149241816210840) (-49366930395332) (-112905099987116)
    (full_gram_row23_query 27) (full_residual_row23_query 27)
    complete_dot_23_27 (by decide +kernel)

theorem complete_dot_23_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 28 k) = (-112905099353406) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 28
    fullFactorRow23 fullFactorRow28 full_factor_row23_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_23_28 :
    IntegerResidualGenerated.K0.EntryIdentity 23 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 28
    (-815149241816210840) (-53942172743162) (-112905099353406)
    (full_gram_row23_query 28) (full_residual_row23_query 28)
    complete_dot_23_28 (by decide +kernel)

theorem complete_dot_23_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 29 k) = (-112905104071982) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 29
    fullFactorRow23 fullFactorRow29 full_factor_row23_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_23_29 :
    IntegerResidualGenerated.K0.EntryIdentity 23 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 29
    (-815149241816210840) (-19875125139914) (-112905104071982)
    (full_gram_row23_query 29) (full_residual_row23_query 29)
    complete_dot_23_29 (by decide +kernel)

theorem complete_dot_23_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 30 k) = 160840456434469 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 30
    fullFactorRow23 fullFactorRow30 full_factor_row23_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_23_30 :
    IntegerResidualGenerated.K0.EntryIdentity 23 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 30
    1161231628368748860 43695493304463 160840456434469
    (full_gram_row23_query 30) (full_residual_row23_query 30)
    complete_dot_23_30 (by decide +kernel)

theorem complete_dot_23_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 31 k) = (-65128772920758) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 31
    fullFactorRow23 fullFactorRow31 full_factor_row23_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_23_31 :
    IntegerResidualGenerated.K0.EntryIdentity 23 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 31
    (-470215009082123910) (-52825704162066) (-65128772920758)
    (full_gram_row23_query 31) (full_residual_row23_query 31)
    complete_dot_23_31 (by decide +kernel)

theorem complete_dot_23_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 32 k) = (-65128778477317) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 32
    fullFactorRow23 fullFactorRow32 full_factor_row23_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_23_32 :
    IntegerResidualGenerated.K0.EntryIdentity 23 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 32
    (-470215009082123910) (-12708609520959) (-65128778477317)
    (full_gram_row23_query 32) (full_residual_row23_query 32)
    complete_dot_23_32 (by decide +kernel)

theorem complete_dot_23_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 33 k) = (-65128776087033) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 33
    fullFactorRow23 fullFactorRow33 full_factor_row23_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_23_33 :
    IntegerResidualGenerated.K0.EntryIdentity 23 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 33
    (-470215009082123910) (-29965917406491) (-65128776087033)
    (full_gram_row23_query 33) (full_residual_row23_query 33)
    complete_dot_23_33 (by decide +kernel)

theorem complete_dot_23_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 34 k) = (-65128773716040) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 34
    fullFactorRow23 fullFactorRow34 full_factor_row23_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_23_34 :
    IntegerResidualGenerated.K0.EntryIdentity 23 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 34
    (-470215009082123910) (-47083948651080) (-65128773716040)
    (full_gram_row23_query 34) (full_residual_row23_query 34)
    complete_dot_23_34 (by decide +kernel)

theorem complete_dot_23_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 35 k) = (-65128773082330) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 35
    fullFactorRow23 fullFactorRow35 full_factor_row23_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_23_35 :
    IntegerResidualGenerated.K0.EntryIdentity 23 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 35
    (-470215009082123910) (-51659190998910) (-65128773082330)
    (full_gram_row23_query 35) (full_residual_row23_query 35)
    complete_dot_23_35 (by decide +kernel)

theorem complete_dot_23_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 36 k) = (-65128777800906) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 36
    fullFactorRow23 fullFactorRow36 full_factor_row23_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_23_36 :
    IntegerResidualGenerated.K0.EntryIdentity 23 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 36
    (-470215009082123910) (-17592143395662) (-65128777800906)
    (full_gram_row23_query 36) (full_residual_row23_query 36)
    complete_dot_23_36 (by decide +kernel)

theorem complete_dot_23_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798657592362 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 37
    fullFactorRow23 fullFactorRow37 full_factor_row23_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_23_37 :
    IntegerResidualGenerated.K0.EntryIdentity 23 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 37
    1428061476628975320 69107395146174 197798657592362
    (full_gram_row23_query 37) (full_residual_row23_query 37)
    complete_dot_23_37 (by decide +kernel)

theorem complete_dot_23_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 38 k) = (-88279389067395) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 38
    fullFactorRow23 fullFactorRow38 full_factor_row23_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_23_38 :
    IntegerResidualGenerated.K0.EntryIdentity 23 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 38
    (-637357154710120020) (-5064846418665) (-88279389067395)
    (full_gram_row23_query 38) (full_residual_row23_query 38)
    complete_dot_23_38 (by decide +kernel)

theorem complete_dot_23_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 39 k) = (-88279391141471) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 39
    fullFactorRow23 fullFactorRow39 full_factor_row23_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_23_39 :
    IntegerResidualGenerated.K0.EntryIdentity 23 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 39
    (-637357154710120020) 9909511486083 (-88279391141471)
    (full_gram_row23_query 39) (full_residual_row23_query 39)
    complete_dot_23_39 (by decide +kernel)

theorem complete_dot_23_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 40 k) = (-88279387623050) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 40
    fullFactorRow23 fullFactorRow40 full_factor_row23_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_23_40 :
    IntegerResidualGenerated.K0.EntryIdentity 23 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 40
    (-637357154710120020) (-15492689452350) (-88279387623050)
    (full_gram_row23_query 40) (full_residual_row23_query 40)
    complete_dot_23_40 (by decide +kernel)

theorem complete_dot_23_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 41 k) = (-88279388259666) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 41
    fullFactorRow23 fullFactorRow41 full_factor_row23_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_23_41 :
    IntegerResidualGenerated.K0.EntryIdentity 23 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 41
    (-637357154710120020) (-10896466444182) (-88279388259666)
    (full_gram_row23_query 41) (full_residual_row23_query 41)
    complete_dot_23_41 (by decide +kernel)

theorem complete_dot_23_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 42 k) = (-88279391223475) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 42
    fullFactorRow23 fullFactorRow42 full_factor_row23_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_23_42 :
    IntegerResidualGenerated.K0.EntryIdentity 23 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 42
    (-637357154710120020) 10501561751175 (-88279391223475)
    (full_gram_row23_query 42) (full_residual_row23_query 42)
    complete_dot_23_42 (by decide +kernel)

theorem complete_dot_23_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 43 k) = (-88279389379369) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 43
    fullFactorRow23 fullFactorRow43 full_factor_row23_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_23_43 :
    IntegerResidualGenerated.K0.EntryIdentity 23 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 43
    (-637357154710120020) (-2812464956763) (-88279389379369)
    (full_gram_row23_query 43) (full_residual_row23_query 43)
    complete_dot_23_43 (by decide +kernel)

theorem complete_dot_23_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 44 k) = (-65128779439309) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 44
    fullFactorRow23 fullFactorRow44 full_factor_row23_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_23_44 :
    IntegerResidualGenerated.K0.EntryIdentity 23 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 44
    (-470215009082123910) (-5763245653143) (-65128779439309)
    (full_gram_row23_query 44) (full_residual_row23_query 44)
    complete_dot_23_44 (by decide +kernel)

theorem complete_dot_23_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 45 k) = (-112905103443620) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 45
    fullFactorRow23 fullFactorRow45 full_factor_row23_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_23_45 :
    IntegerResidualGenerated.K0.EntryIdentity 23 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 45
    (-815149241816210840) (-24411756141740) (-112905103443620)
    (full_gram_row23_query 45) (full_residual_row23_query 45)
    complete_dot_23_45 (by decide +kernel)

theorem complete_dot_23_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 23 k * IntegerResidualGenerated.K0.cnum 46 k) = (-65128777172544) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 23 46
    fullFactorRow23 fullFactorRow46 full_factor_row23_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_23_46 :
    IntegerResidualGenerated.K0.EntryIdentity 23 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 23 46
    (-470215009082123910) (-22128774397488) (-65128777172544)
    (full_gram_row23_query 46) (full_residual_row23_query 46)
    complete_dot_23_46 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
