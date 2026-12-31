/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row06Part01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_entry_06_30 consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Upper/Rows00/Row06Part01.full_entry_06_30
   digest: Exact full_entry_06_30 prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row30
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row32
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row33
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row35
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row36
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row37
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row39
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row46
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.Row53
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.Row06

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_06_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 30 k) = (-88279389116240) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 30
    fullFactorRow06 fullFactorRow30 full_factor_row06_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_06_30 :
    IntegerResidualGenerated.K0.EntryIdentity 6 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 30
    (-637357154710120020) (-4712196606480) (-88279389116240)
    (full_gram_row06_query 30) (full_residual_row06_query 30)
    complete_dot_06_30 (by decide +kernel)

theorem complete_dot_06_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843240401068 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 31
    fullFactorRow06 fullFactorRow31 full_factor_row06_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_06_31 :
    IntegerResidualGenerated.K0.EntryIdentity 6 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 31
    172142765725633560 (-17554506357564) 23843240401068
    (full_gram_row06_query 31) (full_residual_row06_query 31)
    complete_dot_06_31 (by decide +kernel)

theorem complete_dot_06_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 32 k) = 17551919338752 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 32
    fullFactorRow06 fullFactorRow32 full_factor_row06_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_06_32 :
    IntegerResidualGenerated.K0.EntryIdentity 6 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 32
    126720950987036340 77646936796704 17551919338752
    (full_gram_row06_query 32) (full_residual_row06_query 32)
    complete_dot_06_32 (by decide +kernel)

theorem complete_dot_06_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843236684661 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 33
    fullFactorRow06 fullFactorRow33 full_factor_row06_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_06_33 :
    IntegerResidualGenerated.K0.EntryIdentity 6 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 33
    172142765725633560 9277108558047 23843236684661
    (full_gram_row06_query 33) (full_residual_row06_query 33)
    complete_dot_06_33 (by decide +kernel)

theorem complete_dot_06_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 34 k) = 17551932049319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 34
    fullFactorRow06 fullFactorRow34 full_factor_row06_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_06_34 :
    IntegerResidualGenerated.K0.EntryIdentity 6 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 34
    126720950987036340 (-14120471644587) 17551932049319
    (full_gram_row06_query 34) (full_residual_row06_query 34)
    complete_dot_06_34 (by decide +kernel)

theorem complete_dot_06_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 35 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 35
    fullFactorRow06 fullFactorRow35 full_factor_row06_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_06_35 :
    IntegerResidualGenerated.K0.EntryIdentity 6 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 35
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 35) (full_residual_row06_query 35)
    complete_dot_06_35 (by decide +kernel)

theorem complete_dot_06_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 36
    fullFactorRow06 fullFactorRow36 full_factor_row06_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_06_36 :
    IntegerResidualGenerated.K0.EntryIdentity 6 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 36
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 36) (full_residual_row06_query 36)
    complete_dot_06_36 (by decide +kernel)

theorem complete_dot_06_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279389116240) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 37
    fullFactorRow06 fullFactorRow37 full_factor_row06_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_06_37 :
    IntegerResidualGenerated.K0.EntryIdentity 6 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 37
    (-637357154710120020) (-4712196606480) (-88279389116240)
    (full_gram_row06_query 37) (full_residual_row06_query 37)
    complete_dot_06_37 (by decide +kernel)

theorem complete_dot_06_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 38 k) = 23843240401068 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 38
    fullFactorRow06 fullFactorRow38 full_factor_row06_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_06_38 :
    IntegerResidualGenerated.K0.EntryIdentity 6 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 38
    172142765725633560 (-17554506357564) 23843240401068
    (full_gram_row06_query 38) (full_residual_row06_query 38)
    complete_dot_06_38 (by decide +kernel)

theorem complete_dot_06_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 39 k) = 17551919338752 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 39
    fullFactorRow06 fullFactorRow39 full_factor_row06_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_06_39 :
    IntegerResidualGenerated.K0.EntryIdentity 6 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 39
    126720950987036340 77646936796704 17551919338752
    (full_gram_row06_query 39) (full_residual_row06_query 39)
    complete_dot_06_39 (by decide +kernel)

theorem complete_dot_06_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843236684661 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 40
    fullFactorRow06 fullFactorRow40 full_factor_row06_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_06_40 :
    IntegerResidualGenerated.K0.EntryIdentity 6 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 40
    172142765725633560 9277108558047 23843236684661
    (full_gram_row06_query 40) (full_residual_row06_query 40)
    complete_dot_06_40 (by decide +kernel)

theorem complete_dot_06_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 41 k) = 17551932049319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 41
    fullFactorRow06 fullFactorRow41 full_factor_row06_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_06_41 :
    IntegerResidualGenerated.K0.EntryIdentity 6 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 41
    126720950987036340 (-14120471644587) 17551932049319
    (full_gram_row06_query 41) (full_residual_row06_query 41)
    complete_dot_06_41 (by decide +kernel)

theorem complete_dot_06_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 42
    fullFactorRow06 fullFactorRow42 full_factor_row06_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_06_42 :
    IntegerResidualGenerated.K0.EntryIdentity 6 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 42
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 42) (full_residual_row06_query 42)
    complete_dot_06_42 (by decide +kernel)

theorem complete_dot_06_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 43
    fullFactorRow06 fullFactorRow43 full_factor_row06_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_06_43 :
    IntegerResidualGenerated.K0.EntryIdentity 6 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 43
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 43) (full_residual_row06_query 43)
    complete_dot_06_43 (by decide +kernel)

theorem complete_dot_06_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 44 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 44
    fullFactorRow06 fullFactorRow44 full_factor_row06_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_06_44 :
    IntegerResidualGenerated.K0.EntryIdentity 6 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 44
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 44) (full_residual_row06_query 44)
    complete_dot_06_44 (by decide +kernel)

theorem complete_dot_06_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 45 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 45
    fullFactorRow06 fullFactorRow45 full_factor_row06_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_06_45 :
    IntegerResidualGenerated.K0.EntryIdentity 6 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 45
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 45) (full_residual_row06_query 45)
    complete_dot_06_45 (by decide +kernel)

theorem complete_dot_06_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 46 k) = 57589064965974 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 46
    fullFactorRow06 fullFactorRow46 full_factor_row06_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_06_46 :
    IntegerResidualGenerated.K0.EntryIdentity 6 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 46
    415779953383582884 (-22953002119902) 57589064965974
    (full_gram_row06_query 46) (full_residual_row06_query 46)
    complete_dot_06_46 (by decide +kernel)

theorem complete_dot_06_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279389116240) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 47
    fullFactorRow06 fullFactorRow47 full_factor_row06_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_06_47 :
    IntegerResidualGenerated.K0.EntryIdentity 6 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 47
    (-637357154710120020) (-4712196606480) (-88279389116240)
    (full_gram_row06_query 47) (full_residual_row06_query 47)
    complete_dot_06_47 (by decide +kernel)

theorem complete_dot_06_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 48 k) = 23843240401068 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 48
    fullFactorRow06 fullFactorRow48 full_factor_row06_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_06_48 :
    IntegerResidualGenerated.K0.EntryIdentity 6 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 48
    172142765725633560 (-17554506357564) 23843240401068
    (full_gram_row06_query 48) (full_residual_row06_query 48)
    complete_dot_06_48 (by decide +kernel)

theorem complete_dot_06_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 49 k) = 17551919338752 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 49
    fullFactorRow06 fullFactorRow49 full_factor_row06_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_06_49 :
    IntegerResidualGenerated.K0.EntryIdentity 6 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 49
    126720950987036340 77646936796704 17551919338752
    (full_gram_row06_query 49) (full_residual_row06_query 49)
    complete_dot_06_49 (by decide +kernel)

theorem complete_dot_06_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843236684661 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 50
    fullFactorRow06 fullFactorRow50 full_factor_row06_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_06_50 :
    IntegerResidualGenerated.K0.EntryIdentity 6 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 50
    172142765725633560 9277108558047 23843236684661
    (full_gram_row06_query 50) (full_residual_row06_query 50)
    complete_dot_06_50 (by decide +kernel)

theorem complete_dot_06_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551932049319 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 51
    fullFactorRow06 fullFactorRow51 full_factor_row06_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_06_51 :
    IntegerResidualGenerated.K0.EntryIdentity 6 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 51
    126720950987036340 (-14120471644587) 17551932049319
    (full_gram_row06_query 51) (full_residual_row06_query 51)
    complete_dot_06_51 (by decide +kernel)

theorem complete_dot_06_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 52
    fullFactorRow06 fullFactorRow52 full_factor_row06_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_06_52 :
    IntegerResidualGenerated.K0.EntryIdentity 6 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 52
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 52) (full_residual_row06_query 52)
    complete_dot_06_52 (by decide +kernel)

theorem complete_dot_06_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 6 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843235820484 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 6 53
    fullFactorRow06 fullFactorRow53 full_factor_row06_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_06_53 :
    IntegerResidualGenerated.K0.EntryIdentity 6 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 6 53
    172142765725633560 15516270329868 23843235820484
    (full_gram_row06_query 53) (full_residual_row06_query 53)
    complete_dot_06_53 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
