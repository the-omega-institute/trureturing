/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row38Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row38Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_38_38
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row58
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row59
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row60
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row61
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row38
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_38_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 38 k) = 538254946070629 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 38
    fullFactorRow38 fullFactorRow38 full_factor_row38_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_38_38 :
    IntegerResidualGenerated.H0.EntryIdentity 38 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 38
    1033860157683250755 1917236821694765571 538254946070629
    (full_gram_row38_query 38) (full_residual_row38_query 38)
    complete_dot_38_38 (by decide +kernel)

theorem complete_dot_38_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 39 k) = 345935807634202 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 39
    fullFactorRow38 fullFactorRow39 full_factor_row38_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_38_39 :
    IntegerResidualGenerated.H0.EntryIdentity 38 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 39
    663228514322475860 37990376151398 345935807634202
    (full_gram_row38_query 39) (full_residual_row38_query 39)
    complete_dot_38_39 (by decide +kernel)

theorem complete_dot_38_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 40 k) = 345935819312303 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 40
    fullFactorRow38 fullFactorRow40 full_factor_row38_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_38_40 :
    IntegerResidualGenerated.H0.EntryIdentity 38 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 40
    663228514322475860 15601109236097 345935819312303
    (full_gram_row38_query 40) (full_residual_row38_query 40)
    complete_dot_38_40 (by decide +kernel)

theorem complete_dot_38_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535413785023) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 41
    fullFactorRow38 fullFactorRow41 full_factor_row38_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_38_41 :
    IntegerResidualGenerated.H0.EntryIdentity 38 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 41
    (-87300526805747190) 14038312690623 (-45535413785023)
    (full_gram_row38_query 41) (full_residual_row38_query 41)
    complete_dot_38_41 (by decide +kernel)

theorem complete_dot_38_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535405621470) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 42
    fullFactorRow38 fullFactorRow42 full_factor_row38_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_38_42 :
    IntegerResidualGenerated.H0.EntryIdentity 38 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 42
    (-87300526805747190) (-1612859284530) (-45535405621470)
    (full_gram_row38_query 42) (full_residual_row38_query 42)
    complete_dot_38_42 (by decide +kernel)

theorem complete_dot_38_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535408657257) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 43
    fullFactorRow38 fullFactorRow43 full_factor_row38_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_38_43 :
    IntegerResidualGenerated.H0.EntryIdentity 38 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 43
    (-87300526805747190) 4207354587657 (-45535408657257)
    (full_gram_row38_query 43) (full_residual_row38_query 43)
    complete_dot_38_43 (by decide +kernel)

theorem complete_dot_38_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535403898277) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 44
    fullFactorRow38 fullFactorRow44 full_factor_row38_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_38_44 :
    IntegerResidualGenerated.H0.EntryIdentity 38 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 44
    (-87300526805747190) (-4916566627323) (-45535403898277)
    (full_gram_row38_query 44) (full_residual_row38_query 44)
    complete_dot_38_44 (by decide +kernel)

theorem complete_dot_38_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535407201223) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 45
    fullFactorRow38 fullFactorRow45 full_factor_row38_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_38_45 :
    IntegerResidualGenerated.H0.EntryIdentity 38 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 45
    (-87300526805747190) 1415844746823 (-45535407201223)
    (full_gram_row38_query 45) (full_residual_row38_query 45)
    complete_dot_38_45 (by decide +kernel)

theorem complete_dot_38_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535408118300) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 46
    fullFactorRow38 fullFactorRow46 full_factor_row38_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_38_46 :
    IntegerResidualGenerated.H0.EntryIdentity 38 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 46
    (-87300526805747190) 3174065688300 (-45535408118300)
    (full_gram_row38_query 46) (full_residual_row38_query 46)
    complete_dot_38_46 (by decide +kernel)

theorem complete_dot_38_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 47 k) = 18031329434046 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 47
    fullFactorRow38 fullFactorRow47 full_factor_row38_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_38_47 :
    IntegerResidualGenerated.H0.EntryIdentity 38 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 47
    34569671460686817 (-11361595608246) 18031329434046
    (full_gram_row38_query 47) (full_residual_row38_query 47)
    complete_dot_38_47 (by decide +kernel)

theorem complete_dot_38_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 48 k) = 345935815550256 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 48
    fullFactorRow38 fullFactorRow48 full_factor_row38_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_38_48 :
    IntegerResidualGenerated.H0.EntryIdentity 38 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 48
    663228514322475860 22813709506544 345935815550256
    (full_gram_row38_query 48) (full_residual_row38_query 48)
    complete_dot_38_48 (by decide +kernel)

theorem complete_dot_38_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 49 k) = 164242023646227 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 49
    fullFactorRow38 fullFactorRow49 full_factor_row38_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_38_49 :
    IntegerResidualGenerated.H0.EntryIdentity 38 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 49
    314885014005015168 42028445117373 164242023646227
    (full_gram_row38_query 49) (full_residual_row38_query 49)
    complete_dot_38_49 (by decide +kernel)

theorem complete_dot_38_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 50 k) = 164242035324328 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 50
    fullFactorRow38 fullFactorRow50 full_factor_row38_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_38_50 :
    IntegerResidualGenerated.H0.EntryIdentity 38 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 50
    314885014005015168 19639178202072 164242035324328
    (full_gram_row38_query 50) (full_residual_row38_query 50)
    complete_dot_38_50 (by decide +kernel)

theorem complete_dot_38_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 51 k) = 984646767008 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 51
    fullFactorRow38 fullFactorRow51 full_factor_row38_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_38_51 :
    IntegerResidualGenerated.H0.EntryIdentity 38 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 51
    1887770547152490 4780797985392 984646767008
    (full_gram_row38_query 51) (full_residual_row38_query 51)
    complete_dot_38_51 (by decide +kernel)

theorem complete_dot_38_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 52 k) = 984654930561 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 52
    fullFactorRow38 fullFactorRow52 full_factor_row38_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_38_52 :
    IntegerResidualGenerated.H0.EntryIdentity 38 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 52
    1887770547152490 (-10870373989761) 984654930561
    (full_gram_row38_query 52) (full_residual_row38_query 52)
    complete_dot_38_52 (by decide +kernel)

theorem complete_dot_38_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 53 k) = 984651894774 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 53
    fullFactorRow38 fullFactorRow53 full_factor_row38_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_38_53 :
    IntegerResidualGenerated.H0.EntryIdentity 38 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 53
    1887770547152490 (-5050160117574) 984651894774
    (full_gram_row38_query 53) (full_residual_row38_query 53)
    complete_dot_38_53 (by decide +kernel)

theorem complete_dot_38_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 54 k) = 984656653754 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 54
    fullFactorRow38 fullFactorRow54 full_factor_row38_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_38_54 :
    IntegerResidualGenerated.H0.EntryIdentity 38 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 54
    1887770547152490 (-14174081332554) 984656653754
    (full_gram_row38_query 54) (full_residual_row38_query 54)
    complete_dot_38_54 (by decide +kernel)

theorem complete_dot_38_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 55 k) = 984653350808 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 55
    fullFactorRow38 fullFactorRow55 full_factor_row38_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_38_55 :
    IntegerResidualGenerated.H0.EntryIdentity 38 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 55
    1887770547152490 (-7841669958408) 984653350808
    (full_gram_row38_query 55) (full_residual_row38_query 55)
    complete_dot_38_55 (by decide +kernel)

theorem complete_dot_38_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 56 k) = 984652433731 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 56
    fullFactorRow38 fullFactorRow56 full_factor_row38_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_38_56 :
    IntegerResidualGenerated.H0.EntryIdentity 38 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 56
    1887770547152490 (-6083449016931) 984652433731
    (full_gram_row38_query 56) (full_residual_row38_query 56)
    complete_dot_38_56 (by decide +kernel)

theorem complete_dot_38_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 57 k) = 18031329434046 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 57
    fullFactorRow38 fullFactorRow57 full_factor_row38_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_38_57 :
    IntegerResidualGenerated.H0.EntryIdentity 38 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 57
    34569671460686817 (-11361595608246) 18031329434046
    (full_gram_row38_query 57) (full_residual_row38_query 57)
    complete_dot_38_57 (by decide +kernel)

theorem complete_dot_38_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 58 k) = 345935815550256 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 58
    fullFactorRow38 fullFactorRow58 full_factor_row38_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_38_58 :
    IntegerResidualGenerated.H0.EntryIdentity 38 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 58
    663228514322475860 22813709506544 345935815550256
    (full_gram_row38_query 58) (full_residual_row38_query 58)
    complete_dot_38_58 (by decide +kernel)

theorem complete_dot_38_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 59 k) = 164242023646227 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 59
    fullFactorRow38 fullFactorRow59 full_factor_row38_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_38_59 :
    IntegerResidualGenerated.H0.EntryIdentity 38 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 59
    314885014005015168 42028445117373 164242023646227
    (full_gram_row38_query 59) (full_residual_row38_query 59)
    complete_dot_38_59 (by decide +kernel)

theorem complete_dot_38_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 60 k) = 164242035324328 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 60
    fullFactorRow38 fullFactorRow60 full_factor_row38_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_38_60 :
    IntegerResidualGenerated.H0.EntryIdentity 38 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 60
    314885014005015168 19639178202072 164242035324328
    (full_gram_row38_query 60) (full_residual_row38_query 60)
    complete_dot_38_60 (by decide +kernel)

theorem complete_dot_38_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 38 k * IntegerResidualGenerated.H0.cnum 61 k) = 984646767008 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 38 61
    fullFactorRow38 fullFactorRow61 full_factor_row38_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_38_61 :
    IntegerResidualGenerated.H0.EntryIdentity 38 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 38 61
    1887770547152490 4780797985392 984646767008
    (full_gram_row38_query 61) (full_residual_row38_query 61)
    complete_dot_38_61 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_38_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 38 k) = 159745024164303 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 38
    fullFactorRow38 fullFactorRow38 full_factor_row38_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_38_38 :
    IntegerResidualGenerated.K0.EntryIdentity 38 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 38
    1160542665345899385 7219853000117021781 159745024164303
    (full_gram_row38_query 38) (full_residual_row38_query 38)
    complete_dot_38_38 (by decide +kernel)

theorem complete_dot_38_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 39 k) = 90385138730348 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 39
    fullFactorRow38 fullFactorRow39 full_factor_row38_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_38_39 :
    IntegerResidualGenerated.K0.EntryIdentity 38 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 39
    652560175251144105 (-8955476666004) 90385138730348
    (full_gram_row38_query 39) (full_residual_row38_query 39)
    complete_dot_38_39 (by decide +kernel)

theorem complete_dot_38_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 40 k) = 90385135182702 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 40
    fullFactorRow38 fullFactorRow40 full_factor_row38_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_38_40 :
    IntegerResidualGenerated.K0.EntryIdentity 38 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 40
    652560175251144105 16657722138354 90385135182702
    (full_gram_row38_query 40) (full_residual_row38_query 40)
    complete_dot_38_40 (by decide +kernel)

theorem complete_dot_38_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 41 k) = 17551928472558 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 41
    fullFactorRow38 fullFactorRow41 full_factor_row38_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_38_41 :
    IntegerResidualGenerated.K0.EntryIdentity 38 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 41
    126720950987036340 11702930850666 17551928472558
    (full_gram_row38_query 41) (full_residual_row38_query 41)
    complete_dot_38_41 (by decide +kernel)

theorem complete_dot_38_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 42 k) = 17551929668424 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 42
    fullFactorRow38 fullFactorRow42 full_factor_row38_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_38_42 :
    IntegerResidualGenerated.K0.EntryIdentity 38 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 42
    126720950987036340 3069049792248 17551929668424
    (full_gram_row38_query 42) (full_residual_row38_query 42)
    complete_dot_38_42 (by decide +kernel)

theorem complete_dot_38_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 43 k) = 17551929904761 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 43
    fullFactorRow38 fullFactorRow43 full_factor_row38_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_38_43 :
    IntegerResidualGenerated.K0.EntryIdentity 38 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 43
    126720950987036340 1362750300747 17551929904761
    (full_gram_row38_query 43) (full_residual_row38_query 43)
    complete_dot_38_43 (by decide +kernel)

theorem complete_dot_38_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551934069738 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 44
    fullFactorRow38 fullFactorRow44 full_factor_row38_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_38_44 :
    IntegerResidualGenerated.K0.EntryIdentity 38 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 44
    126720950987036340 (-28707438189474) 17551934069738
    (full_gram_row38_query 44) (full_residual_row38_query 44)
    complete_dot_38_44 (by decide +kernel)

theorem complete_dot_38_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551930995199 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 45
    fullFactorRow38 fullFactorRow45 full_factor_row38_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_38_45 :
    IntegerResidualGenerated.K0.EntryIdentity 38 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 45
    126720950987036340 (-6509964529827) 17551930995199
    (full_gram_row38_query 45) (full_residual_row38_query 45)
    complete_dot_38_45 (by decide +kernel)

theorem complete_dot_38_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551932087427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 46
    fullFactorRow38 fullFactorRow46 full_factor_row38_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_38_46 :
    IntegerResidualGenerated.K0.EntryIdentity 38 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 46
    126720950987036340 (-14395602754071) 17551932087427
    (full_gram_row38_query 46) (full_residual_row38_query 46)
    complete_dot_38_46 (by decide +kernel)

theorem complete_dot_38_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 47 k) = (-65128773755866) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 47
    fullFactorRow38 fullFactorRow47 full_factor_row38_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_38_47 :
    IntegerResidualGenerated.K0.EntryIdentity 38 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 47
    (-470215009082123910) (-46796413971582) (-65128773755866)
    (full_gram_row38_query 47) (full_residual_row38_query 47)
    complete_dot_38_47 (by decide +kernel)

theorem complete_dot_38_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 48 k) = 90385133664361 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 48
    fullFactorRow38 fullFactorRow48 full_factor_row38_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_38_48 :
    IntegerResidualGenerated.K0.EntryIdentity 38 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 48
    652560175251144105 27619799494947 90385133664361
    (full_gram_row38_query 48) (full_residual_row38_query 48)
    complete_dot_38_48 (by decide +kernel)

theorem complete_dot_38_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 49 k) = 30028043448606 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 49
    fullFactorRow38 fullFactorRow49 full_factor_row38_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_38_49 :
    IntegerResidualGenerated.K0.EntryIdentity 38 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 49
    216795638824744320 (-18508328166438) 30028043448606
    (full_gram_row38_query 49) (full_residual_row38_query 49)
    complete_dot_38_49 (by decide +kernel)

theorem complete_dot_38_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 50 k) = 30028039900960 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 50
    fullFactorRow38 fullFactorRow50 full_factor_row38_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_38_50 :
    IntegerResidualGenerated.K0.EntryIdentity 38 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 50
    216795638824744320 7104870637920 30028039900960
    (full_gram_row38_query 50) (full_residual_row38_query 50)
    complete_dot_38_50 (by decide +kernel)

theorem complete_dot_38_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843231311168 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 51
    fullFactorRow38 fullFactorRow51 full_factor_row38_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_38_51 :
    IntegerResidualGenerated.K0.EntryIdentity 38 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 51
    172142765725633560 48072508235136 23843231311168
    (full_gram_row38_query 51) (full_residual_row38_query 51)
    complete_dot_38_51 (by decide +kernel)

theorem complete_dot_38_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843232507034 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 52
    fullFactorRow38 fullFactorRow52 full_factor_row38_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_38_52 :
    IntegerResidualGenerated.K0.EntryIdentity 38 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 52
    172142765725633560 39438627176718 23843232507034
    (full_gram_row38_query 52) (full_residual_row38_query 52)
    complete_dot_38_52 (by decide +kernel)

theorem complete_dot_38_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843232743371 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 53
    fullFactorRow38 fullFactorRow53 full_factor_row38_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_38_53 :
    IntegerResidualGenerated.K0.EntryIdentity 38 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 53
    172142765725633560 37732327685217 23843232743371
    (full_gram_row38_query 53) (full_residual_row38_query 53)
    complete_dot_38_53 (by decide +kernel)

theorem complete_dot_38_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843236908348 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 54
    fullFactorRow38 fullFactorRow54 full_factor_row38_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_38_54 :
    IntegerResidualGenerated.K0.EntryIdentity 38 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 54
    172142765725633560 7662139194996 23843236908348
    (full_gram_row38_query 54) (full_residual_row38_query 54)
    complete_dot_38_54 (by decide +kernel)

theorem complete_dot_38_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843233833809 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 55
    fullFactorRow38 fullFactorRow55 full_factor_row38_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_38_55 :
    IntegerResidualGenerated.K0.EntryIdentity 38 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 55
    172142765725633560 29859612854643 23843233833809
    (full_gram_row38_query 55) (full_residual_row38_query 55)
    complete_dot_38_55 (by decide +kernel)

theorem complete_dot_38_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 56 k) = 23843234926037 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 56
    fullFactorRow38 fullFactorRow56 full_factor_row38_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_38_56 :
    IntegerResidualGenerated.K0.EntryIdentity 38 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 56
    172142765725633560 21973974630399 23843234926037
    (full_gram_row38_query 56) (full_residual_row38_query 56)
    complete_dot_38_56 (by decide +kernel)

theorem complete_dot_38_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 57 k) = (-65128773755866) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 57
    fullFactorRow38 fullFactorRow57 full_factor_row38_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_38_57 :
    IntegerResidualGenerated.K0.EntryIdentity 38 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 57
    (-470215009082123910) (-46796413971582) (-65128773755866)
    (full_gram_row38_query 57) (full_residual_row38_query 57)
    complete_dot_38_57 (by decide +kernel)

theorem complete_dot_38_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 58 k) = 90385133664361 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 58
    fullFactorRow38 fullFactorRow58 full_factor_row38_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_38_58 :
    IntegerResidualGenerated.K0.EntryIdentity 38 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 58
    652560175251144105 27619799494947 90385133664361
    (full_gram_row38_query 58) (full_residual_row38_query 58)
    complete_dot_38_58 (by decide +kernel)

theorem complete_dot_38_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 59 k) = 30028043448606 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 59
    fullFactorRow38 fullFactorRow59 full_factor_row38_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_38_59 :
    IntegerResidualGenerated.K0.EntryIdentity 38 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 59
    216795638824744320 (-18508328166438) 30028043448606
    (full_gram_row38_query 59) (full_residual_row38_query 59)
    complete_dot_38_59 (by decide +kernel)

theorem complete_dot_38_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 60 k) = 30028039900960 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 60
    fullFactorRow38 fullFactorRow60 full_factor_row38_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_38_60 :
    IntegerResidualGenerated.K0.EntryIdentity 38 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 60
    216795638824744320 7104870637920 30028039900960
    (full_gram_row38_query 60) (full_residual_row38_query 60)
    complete_dot_38_60 (by decide +kernel)

theorem complete_dot_38_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 38 k * IntegerResidualGenerated.K0.cnum 61 k) = 23843231311168 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 38 61
    fullFactorRow38 fullFactorRow61 full_factor_row38_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_38_61 :
    IntegerResidualGenerated.K0.EntryIdentity 38 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 38 61
    172142765725633560 48072508235136 23843231311168
    (full_gram_row38_query 61) (full_residual_row38_query 61)
    complete_dot_38_61 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
