/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row30Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row30Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_30_30
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_30_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 30 k) = 384830447656351 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 30
    fullFactorRow30 fullFactorRow30 full_factor_row30_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_30_30 :
    IntegerResidualGenerated.H0.EntryIdentity 30 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 30
    739714495112656635 1917176035452841449 384830447656351
    (full_gram_row30_query 30) (full_residual_row30_query 30)
    complete_dot_30_30 (by decide +kernel)

theorem complete_dot_30_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 31 k) = (-70623369621063) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 31
    fullFactorRow30 fullFactorRow31 full_factor_row30_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_30_31 :
    IntegerResidualGenerated.H0.EntryIdentity 30 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 31
    (-135399175439062260) 19421809344663 (-70623369621063)
    (full_gram_row30_query 31) (full_residual_row30_query 31)
    complete_dot_30_31 (by decide +kernel)

theorem complete_dot_30_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 32 k) = (-70623359718020) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 32
    fullFactorRow30 fullFactorRow32 full_factor_row30_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_30_32 :
    IntegerResidualGenerated.H0.EntryIdentity 30 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 32
    (-135399175439062260) 435685402020 (-70623359718020)
    (full_gram_row30_query 32) (full_residual_row30_query 32)
    complete_dot_30_32 (by decide +kernel)

theorem complete_dot_30_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 33 k) = (-70623370926354) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 33
    fullFactorRow30 fullFactorRow33 full_factor_row30_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_30_33 :
    IntegerResidualGenerated.H0.EntryIdentity 30 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 33
    (-135399175439062260) 21924314555154 (-70623370926354)
    (full_gram_row30_query 33) (full_residual_row30_query 33)
    complete_dot_30_33 (by decide +kernel)

theorem complete_dot_30_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 34 k) = (-70623376201742) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 34
    fullFactorRow30 fullFactorRow34 full_factor_row30_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_30_34 :
    IntegerResidualGenerated.H0.EntryIdentity 30 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 34
    (-135399175439062260) 32038293704142 (-70623376201742)
    (full_gram_row30_query 34) (full_residual_row30_query 34)
    complete_dot_30_34 (by decide +kernel)

theorem complete_dot_30_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 35 k) = (-70623371050813) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 35
    fullFactorRow30 fullFactorRow35 full_factor_row30_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_30_35 :
    IntegerResidualGenerated.H0.EntryIdentity 30 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 35
    (-135399175439062260) 22162927474413 (-70623371050813)
    (full_gram_row30_query 35) (full_residual_row30_query 35)
    complete_dot_30_35 (by decide +kernel)

theorem complete_dot_30_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 36 k) = (-70623363281321) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 36
    fullFactorRow30 fullFactorRow36 full_factor_row30_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_30_36 :
    IntegerResidualGenerated.H0.EntryIdentity 30 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 36
    (-135399175439062260) 7267249642521 (-70623363281321)
    (full_gram_row30_query 36) (full_residual_row30_query 36)
    complete_dot_30_36 (by decide +kernel)

theorem complete_dot_30_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 37 k) = 112481444317840 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 37
    fullFactorRow30 fullFactorRow37 full_factor_row30_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_30_37 :
    IntegerResidualGenerated.H0.EntryIdentity 30 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 37
    215649548603409804 11075802638160 112481444317840
    (full_gram_row30_query 37) (full_residual_row30_query 37)
    complete_dot_30_37 (by decide +kernel)

theorem complete_dot_30_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 38 k) = (-94683518957826) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 38
    fullFactorRow30 fullFactorRow38 full_factor_row30_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_30_38 :
    IntegerResidualGenerated.H0.EntryIdentity 30 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 38
    (-181527332438635040) 4790827925026 (-94683518957826)
    (full_gram_row30_query 38) (full_residual_row30_query 38)
    complete_dot_30_38 (by decide +kernel)

theorem complete_dot_30_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 39 k) = (-94683516678440) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 39
    fullFactorRow30 fullFactorRow39 full_factor_row30_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_30_39 :
    IntegerResidualGenerated.H0.EntryIdentity 30 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 39
    (-181527332438635040) 420786806440 (-94683516678440)
    (full_gram_row30_query 39) (full_residual_row30_query 39)
    complete_dot_30_39 (by decide +kernel)

theorem complete_dot_30_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 40 k) = (-94683513811882) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 40
    fullFactorRow30 fullFactorRow40 full_factor_row30_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_30_40 :
    IntegerResidualGenerated.H0.EntryIdentity 30 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 40
    (-181527332438635040) (-5074981057718) (-94683513811882)
    (full_gram_row30_query 40) (full_residual_row30_query 40)
    complete_dot_30_40 (by decide +kernel)

theorem complete_dot_30_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 41 k) = (-94683518695984) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 41
    fullFactorRow30 fullFactorRow41 full_factor_row30_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_30_41 :
    IntegerResidualGenerated.H0.EntryIdentity 30 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 41
    (-181527332438635040) 4288824180784 (-94683518695984)
    (full_gram_row30_query 41) (full_residual_row30_query 41)
    complete_dot_30_41 (by decide +kernel)

theorem complete_dot_30_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 42 k) = (-94683513556654) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 42
    fullFactorRow30 fullFactorRow42 full_factor_row30_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_30_42 :
    IntegerResidualGenerated.H0.EntryIdentity 30 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 42
    (-181527332438635040) (-5564304434546) (-94683513556654)
    (full_gram_row30_query 42) (full_residual_row30_query 42)
    complete_dot_30_42 (by decide +kernel)

theorem complete_dot_30_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 43 k) = (-94683518241320) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 43
    fullFactorRow30 fullFactorRow43 full_factor_row30_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_30_43 :
    IntegerResidualGenerated.H0.EntryIdentity 30 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 43
    (-181527332438635040) 3417141905320 (-94683518241320)
    (full_gram_row30_query 43) (full_residual_row30_query 43)
    complete_dot_30_43 (by decide +kernel)

theorem complete_dot_30_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 44 k) = 18031323477468 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 44
    fullFactorRow30 fullFactorRow44 full_factor_row30_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_30_44 :
    IntegerResidualGenerated.H0.EntryIdentity 30 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 44
    34569671460686817 58361689932 18031323477468
    (full_gram_row30_query 44) (full_residual_row30_query 44)
    complete_dot_30_44 (by decide +kernel)

theorem complete_dot_30_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 45 k) = 18031334992699 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 45
    fullFactorRow30 fullFactorRow45 full_factor_row30_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_30_45 :
    IntegerResidualGenerated.H0.EntryIdentity 30 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 45
    34569671460686817 (-22018650698499) 18031334992699
    (full_gram_row30_query 45) (full_residual_row30_query 45)
    complete_dot_30_45 (by decide +kernel)

theorem complete_dot_30_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 46 k) = (-70623370062949) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 46
    fullFactorRow30 fullFactorRow46 full_factor_row30_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_30_46 :
    IntegerResidualGenerated.H0.EntryIdentity 30 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 46
    (-135399175439062260) 20268993625749 (-70623370062949)
    (full_gram_row30_query 46) (full_residual_row30_query 46)
    complete_dot_30_46 (by decide +kernel)

theorem complete_dot_30_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481444317840 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 47
    fullFactorRow30 fullFactorRow47 full_factor_row30_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_30_47 :
    IntegerResidualGenerated.H0.EntryIdentity 30 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 47
    215649548603409804 11075802638160 112481444317840
    (full_gram_row30_query 47) (full_residual_row30_query 47)
    complete_dot_30_47 (by decide +kernel)

theorem complete_dot_30_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 48 k) = (-94683518957826) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 48
    fullFactorRow30 fullFactorRow48 full_factor_row30_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_30_48 :
    IntegerResidualGenerated.H0.EntryIdentity 30 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 48
    (-181527332438635040) 4790827925026 (-94683518957826)
    (full_gram_row30_query 48) (full_residual_row30_query 48)
    complete_dot_30_48 (by decide +kernel)

theorem complete_dot_30_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 49 k) = (-94683516678440) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 49
    fullFactorRow30 fullFactorRow49 full_factor_row30_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_30_49 :
    IntegerResidualGenerated.H0.EntryIdentity 30 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 49
    (-181527332438635040) 420786806440 (-94683516678440)
    (full_gram_row30_query 49) (full_residual_row30_query 49)
    complete_dot_30_49 (by decide +kernel)

theorem complete_dot_30_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 50 k) = (-94683513811882) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 50
    fullFactorRow30 fullFactorRow50 full_factor_row30_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_30_50 :
    IntegerResidualGenerated.H0.EntryIdentity 30 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 50
    (-181527332438635040) (-5074981057718) (-94683513811882)
    (full_gram_row30_query 50) (full_residual_row30_query 50)
    complete_dot_30_50 (by decide +kernel)

theorem complete_dot_30_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 51 k) = (-94683518695984) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 51
    fullFactorRow30 fullFactorRow51 full_factor_row30_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_30_51 :
    IntegerResidualGenerated.H0.EntryIdentity 30 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 51
    (-181527332438635040) 4288824180784 (-94683518695984)
    (full_gram_row30_query 51) (full_residual_row30_query 51)
    complete_dot_30_51 (by decide +kernel)

theorem complete_dot_30_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 52 k) = (-94683513556654) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 52
    fullFactorRow30 fullFactorRow52 full_factor_row30_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_30_52 :
    IntegerResidualGenerated.H0.EntryIdentity 30 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 52
    (-181527332438635040) (-5564304434546) (-94683513556654)
    (full_gram_row30_query 52) (full_residual_row30_query 52)
    complete_dot_30_52 (by decide +kernel)

theorem complete_dot_30_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 30 k * IntegerResidualGenerated.H0.cnum 53 k) = (-94683518241320) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 30 53
    fullFactorRow30 fullFactorRow53 full_factor_row30_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_30_53 :
    IntegerResidualGenerated.H0.EntryIdentity 30 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 30 53
    (-181527332438635040) 3417141905320 (-94683518241320)
    (full_gram_row30_query 53) (full_residual_row30_query 53)
    complete_dot_30_53 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_30_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 30 k) = 313169560911325 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 30
    fullFactorRow30 fullFactorRow30 full_factor_row30_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_30_30 :
    IntegerResidualGenerated.K0.EntryIdentity 30 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 30
    2268232945443962145 7219805154522515775 313169560911325
    (full_gram_row30_query 30) (full_residual_row30_query 30)
    complete_dot_30_30 (by decide +kernel)

theorem complete_dot_30_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 31 k) = (-112905098754447) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 31
    fullFactorRow30 fullFactorRow31 full_factor_row30_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_30_31 :
    IntegerResidualGenerated.K0.EntryIdentity 30 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 31
    (-815149241816210840) (-58266520759469) (-112905098754447)
    (full_gram_row30_query 31) (full_residual_row30_query 31)
    complete_dot_30_31 (by decide +kernel)

theorem complete_dot_30_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 32 k) = (-112905104788953) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 32
    fullFactorRow30 fullFactorRow32 full_factor_row30_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_30_32 :
    IntegerResidualGenerated.K0.EntryIdentity 30 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 32
    (-815149241816210840) (-14698757272331) (-112905104788953)
    (full_gram_row30_query 32) (full_residual_row30_query 32)
    complete_dot_30_32 (by decide +kernel)

theorem complete_dot_30_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 33 k) = (-112905102788866) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 33
    fullFactorRow30 fullFactorRow33 full_factor_row30_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_30_33 :
    IntegerResidualGenerated.K0.EntryIdentity 30 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 33
    (-815149241816210840) (-29138931392582) (-112905102788866)
    (full_gram_row30_query 33) (full_residual_row30_query 33)
    complete_dot_30_33 (by decide +kernel)

theorem complete_dot_30_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 34 k) = (-112905098974119) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 34
    fullFactorRow30 fullFactorRow34 full_factor_row30_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_30_34 :
    IntegerResidualGenerated.K0.EntryIdentity 30 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 34
    (-815149241816210840) (-56680538785013) (-112905098974119)
    (full_gram_row30_query 34) (full_residual_row30_query 34)
    complete_dot_30_34 (by decide +kernel)

theorem complete_dot_30_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 35 k) = (-112905098968509) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 35
    fullFactorRow30 fullFactorRow35 full_factor_row30_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_30_35 :
    IntegerResidualGenerated.K0.EntryIdentity 30 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 35
    (-815149241816210840) (-56721041711543) (-112905098968509)
    (full_gram_row30_query 35) (full_residual_row30_query 35)
    complete_dot_30_35 (by decide +kernel)

theorem complete_dot_30_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 36 k) = (-112905104562091) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 36
    fullFactorRow30 fullFactorRow36 full_factor_row30_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_30_36 :
    IntegerResidualGenerated.K0.EntryIdentity 30 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 36
    (-815149241816210840) (-16336649414657) (-112905104562091)
    (full_gram_row30_query 36) (full_residual_row30_query 36)
    complete_dot_30_36 (by decide +kernel)

theorem complete_dot_30_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 37 k) = 197798657713730 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 37
    fullFactorRow30 fullFactorRow37 full_factor_row30_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_30_37 :
    IntegerResidualGenerated.K0.EntryIdentity 30 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 37
    1428061476628975320 68231145736710 197798657713730
    (full_gram_row30_query 37) (full_residual_row30_query 37)
    complete_dot_30_37 (by decide +kernel)

theorem complete_dot_30_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 38 k) = (-88279384650900) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 38
    fullFactorRow30 fullFactorRow38 full_factor_row30_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_30_38 :
    IntegerResidualGenerated.K0.EntryIdentity 30 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 38
    (-637357154710120020) (-36950937774300) (-88279384650900)
    (full_gram_row30_query 38) (full_residual_row30_query 38)
    complete_dot_30_38 (by decide +kernel)

theorem complete_dot_30_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 39 k) = (-88279385272084) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 39
    fullFactorRow30 fullFactorRow39 full_factor_row30_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_30_39 :
    IntegerResidualGenerated.K0.EntryIdentity 30 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 39
    (-637357154710120020) (-32466130303068) (-88279385272084)
    (full_gram_row30_query 39) (full_residual_row30_query 39)
    complete_dot_30_39 (by decide +kernel)

theorem complete_dot_30_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 40 k) = (-88279381703037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 40
    fullFactorRow30 fullFactorRow40 full_factor_row30_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_30_40 :
    IntegerResidualGenerated.K0.EntryIdentity 30 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 40
    (-637357154710120020) (-58233839469399) (-88279381703037)
    (full_gram_row30_query 40) (full_residual_row30_query 40)
    complete_dot_30_40 (by decide +kernel)

theorem complete_dot_30_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 41 k) = (-88279383498900) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 41
    fullFactorRow30 fullFactorRow41 full_factor_row30_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_30_41 :
    IntegerResidualGenerated.K0.EntryIdentity 30 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 41
    (-637357154710120020) (-45268116270300) (-88279383498900)
    (full_gram_row30_query 41) (full_residual_row30_query 41)
    complete_dot_30_41 (by decide +kernel)

theorem complete_dot_30_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 42 k) = (-88279386137092) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 42
    fullFactorRow30 fullFactorRow42 full_factor_row30_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_30_42 :
    IntegerResidualGenerated.K0.EntryIdentity 30 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 42
    (-637357154710120020) (-26220968899884) (-88279386137092)
    (full_gram_row30_query 42) (full_residual_row30_query 42)
    complete_dot_30_42 (by decide +kernel)

theorem complete_dot_30_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 43 k) = (-88279383812878) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 43
    fullFactorRow30 fullFactorRow43 full_factor_row30_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_30_43 :
    IntegerResidualGenerated.K0.EntryIdentity 30 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 43
    (-637357154710120020) (-43001266383306) (-88279383812878)
    (full_gram_row30_query 43) (full_residual_row30_query 43)
    complete_dot_30_43 (by decide +kernel)

theorem complete_dot_30_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 44 k) = (-65128776296338) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 44
    fullFactorRow30 fullFactorRow44 full_factor_row30_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_30_44 :
    IntegerResidualGenerated.K0.EntryIdentity 30 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 44
    (-470215009082123910) (-28454782818726) (-65128776296338)
    (full_gram_row30_query 44) (full_residual_row30_query 44)
    complete_dot_30_44 (by decide +kernel)

theorem complete_dot_30_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 45 k) = (-65128782270949) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 45
    fullFactorRow30 fullFactorRow45 full_factor_row30_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_30_45 :
    IntegerResidualGenerated.K0.EntryIdentity 30 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 45
    (-470215009082123910) 14680552364577 (-65128782270949)
    (full_gram_row30_query 45) (full_residual_row30_query 45)
    complete_dot_30_45 (by decide +kernel)

theorem complete_dot_30_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 46 k) = (-112905107643669) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 46
    fullFactorRow30 fullFactorRow46 full_factor_row30_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_30_46 :
    IntegerResidualGenerated.K0.EntryIdentity 30 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 46
    (-815149241816210840) 5911644227137 (-112905107643669)
    (full_gram_row30_query 46) (full_residual_row30_query 46)
    complete_dot_30_46 (by decide +kernel)

theorem complete_dot_30_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798657713730 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 47
    fullFactorRow30 fullFactorRow47 full_factor_row30_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_30_47 :
    IntegerResidualGenerated.K0.EntryIdentity 30 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 47
    1428061476628975320 68231145736710 197798657713730
    (full_gram_row30_query 47) (full_residual_row30_query 47)
    complete_dot_30_47 (by decide +kernel)

theorem complete_dot_30_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 48 k) = (-88279384650900) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 48
    fullFactorRow30 fullFactorRow48 full_factor_row30_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_30_48 :
    IntegerResidualGenerated.K0.EntryIdentity 30 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 48
    (-637357154710120020) (-36950937774300) (-88279384650900)
    (full_gram_row30_query 48) (full_residual_row30_query 48)
    complete_dot_30_48 (by decide +kernel)

theorem complete_dot_30_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 49 k) = (-88279385272084) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 49
    fullFactorRow30 fullFactorRow49 full_factor_row30_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_30_49 :
    IntegerResidualGenerated.K0.EntryIdentity 30 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 49
    (-637357154710120020) (-32466130303068) (-88279385272084)
    (full_gram_row30_query 49) (full_residual_row30_query 49)
    complete_dot_30_49 (by decide +kernel)

theorem complete_dot_30_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 50 k) = (-88279381703037) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 50
    fullFactorRow30 fullFactorRow50 full_factor_row30_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_30_50 :
    IntegerResidualGenerated.K0.EntryIdentity 30 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 50
    (-637357154710120020) (-58233839469399) (-88279381703037)
    (full_gram_row30_query 50) (full_residual_row30_query 50)
    complete_dot_30_50 (by decide +kernel)

theorem complete_dot_30_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 51 k) = (-88279383498900) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 51
    fullFactorRow30 fullFactorRow51 full_factor_row30_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_30_51 :
    IntegerResidualGenerated.K0.EntryIdentity 30 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 51
    (-637357154710120020) (-45268116270300) (-88279383498900)
    (full_gram_row30_query 51) (full_residual_row30_query 51)
    complete_dot_30_51 (by decide +kernel)

theorem complete_dot_30_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 52 k) = (-88279386137092) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 52
    fullFactorRow30 fullFactorRow52 full_factor_row30_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_30_52 :
    IntegerResidualGenerated.K0.EntryIdentity 30 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 52
    (-637357154710120020) (-26220968899884) (-88279386137092)
    (full_gram_row30_query 52) (full_residual_row30_query 52)
    complete_dot_30_52 (by decide +kernel)

theorem complete_dot_30_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 30 k * IntegerResidualGenerated.K0.cnum 53 k) = (-88279383812878) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 30 53
    fullFactorRow30 fullFactorRow53 full_factor_row30_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_30_53 :
    IntegerResidualGenerated.K0.EntryIdentity 30 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 30 53
    (-637357154710120020) (-43001266383306) (-88279383812878)
    (full_gram_row30_query 53) (full_residual_row30_query 53)
    complete_dot_30_53 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
