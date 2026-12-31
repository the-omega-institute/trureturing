/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row31Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row31Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_31_31
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row54
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row31
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_31_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 31 k) = 538254975574756 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 31
    fullFactorRow31 fullFactorRow31 full_factor_row31_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_31_31 :
    IntegerResidualGenerated.H0.EntryIdentity 31 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 31
    1033860157683250755 1917180256352977044 538254975574756
    (full_gram_row31_query 31) (full_residual_row31_query 31)
    complete_dot_31_31 (by decide +kernel)

theorem complete_dot_31_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 32 k) = 345935826515873 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 32
    fullFactorRow31 fullFactorRow32 full_factor_row31_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_31_32 :
    IntegerResidualGenerated.H0.EntryIdentity 31 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 32
    663228514322475860 1790417628527 345935826515873
    (full_gram_row31_query 32) (full_residual_row31_query 32)
    complete_dot_31_32 (by decide +kernel)

theorem complete_dot_31_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 33 k) = 345935830893396 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 33
    fullFactorRow31 fullFactorRow33 full_factor_row31_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_31_33 :
    IntegerResidualGenerated.H0.EntryIdentity 31 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 33
    663228514322475860 (-6602173844596) 345935830893396
    (full_gram_row31_query 33) (full_residual_row31_query 33)
    complete_dot_31_33 (by decide +kernel)

theorem complete_dot_31_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 34 k) = (-45535415232258) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 34
    fullFactorRow31 fullFactorRow34 full_factor_row31_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_31_34 :
    IntegerResidualGenerated.H0.EntryIdentity 31 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 34
    (-87300526805747190) 16812953079858 (-45535415232258)
    (full_gram_row31_query 34) (full_residual_row31_query 34)
    complete_dot_31_34 (by decide +kernel)

theorem complete_dot_31_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 35 k) = (-45535411729285) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 35
    fullFactorRow31 fullFactorRow35 full_factor_row31_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_31_35 :
    IntegerResidualGenerated.H0.EntryIdentity 31 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 35
    (-87300526805747190) 10097049741285 (-45535411729285)
    (full_gram_row31_query 35) (full_residual_row31_query 35)
    complete_dot_31_35 (by decide +kernel)

theorem complete_dot_31_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 36 k) = (-45535410508360) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 36
    fullFactorRow31 fullFactorRow36 full_factor_row31_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_31_36 :
    IntegerResidualGenerated.H0.EntryIdentity 31 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 36
    (-87300526805747190) 7756291110360 (-45535410508360)
    (full_gram_row31_query 36) (full_residual_row31_query 36)
    complete_dot_31_36 (by decide +kernel)

theorem complete_dot_31_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683528122106) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 37
    fullFactorRow31 fullFactorRow37 full_factor_row31_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_31_37 :
    IntegerResidualGenerated.H0.EntryIdentity 31 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 37
    (-181527332438635040) 22360594705306 (-94683528122106)
    (full_gram_row31_query 37) (full_residual_row31_query 37)
    complete_dot_31_37 (by decide +kernel)

theorem complete_dot_31_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 38 k) = (-45535410726428) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 38
    fullFactorRow31 fullFactorRow38 full_factor_row31_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_31_38 :
    IntegerResidualGenerated.H0.EntryIdentity 31 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 38
    (-87300526805747190) 8174371298028 (-45535410726428)
    (full_gram_row31_query 38) (full_residual_row31_query 38)
    complete_dot_31_38 (by decide +kernel)

theorem complete_dot_31_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 39 k) = 984649261310 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 39
    fullFactorRow31 fullFactorRow39 full_factor_row31_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_31_39 :
    IntegerResidualGenerated.H0.EntryIdentity 31 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 39
    1887770547152490 (-1280303310) 984649261310
    (full_gram_row31_query 39) (full_residual_row31_query 39)
    complete_dot_31_39 (by decide +kernel)

theorem complete_dot_31_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 40 k) = 984654603816 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 40
    fullFactorRow31 fullFactorRow40 full_factor_row31_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_31_40 :
    IntegerResidualGenerated.H0.EntryIdentity 31 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 40
    1887770547152490 (-10243938149016) 984654603816
    (full_gram_row31_query 40) (full_residual_row31_query 40)
    complete_dot_31_40 (by decide +kernel)

theorem complete_dot_31_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 41 k) = (-78723918451718) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 41
    fullFactorRow31 fullFactorRow41 full_factor_row31_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_31_41 :
    IntegerResidualGenerated.H0.EntryIdentity 31 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 41
    (-150929568841545780) 6338006421318 (-78723918451718)
    (full_gram_row31_query 41) (full_residual_row31_query 41)
    complete_dot_31_41 (by decide +kernel)

theorem complete_dot_31_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 42 k) = (-78723916380486) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 42
    fullFactorRow31 fullFactorRow42 full_factor_row31_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_31_42 :
    IntegerResidualGenerated.H0.EntryIdentity 31 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 42
    (-150929568841545780) 2367038359686 (-78723916380486)
    (full_gram_row31_query 42) (full_residual_row31_query 42)
    complete_dot_31_42 (by decide +kernel)

theorem complete_dot_31_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 43 k) = (-78723917431683) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 43
    fullFactorRow31 fullFactorRow43 full_factor_row31_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_31_43 :
    IntegerResidualGenerated.H0.EntryIdentity 31 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 43
    (-150929568841545780) 4382394299283 (-78723917431683)
    (full_gram_row31_query 43) (full_residual_row31_query 43)
    complete_dot_31_43 (by decide +kernel)

theorem complete_dot_31_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 44 k) = 984646672148 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 44
    fullFactorRow31 fullFactorRow44 full_factor_row31_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_31_44 :
    IntegerResidualGenerated.H0.EntryIdentity 31 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 44
    1887770547152490 4962663672252 984646672148
    (full_gram_row31_query 44) (full_residual_row31_query 44)
    complete_dot_31_44 (by decide +kernel)

theorem complete_dot_31_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 45 k) = 984652720543 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 45
    fullFactorRow31 fullFactorRow45 full_factor_row31_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_31_45 :
    IntegerResidualGenerated.H0.EntryIdentity 31 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 45
    1887770547152490 (-6633325270143) 984652720543
    (full_gram_row31_query 45) (full_residual_row31_query 45)
    complete_dot_31_45 (by decide +kernel)

theorem complete_dot_31_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535402630367) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 46
    fullFactorRow31 fullFactorRow46 full_factor_row31_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_31_46 :
    IntegerResidualGenerated.H0.EntryIdentity 31 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 46
    (-87300526805747190) (-7347404947233) (-45535402630367)
    (full_gram_row31_query 46) (full_residual_row31_query 46)
    complete_dot_31_46 (by decide +kernel)

theorem complete_dot_31_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683528122106) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 47
    fullFactorRow31 fullFactorRow47 full_factor_row31_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_31_47 :
    IntegerResidualGenerated.H0.EntryIdentity 31 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 47
    (-181527332438635040) 22360594705306 (-94683528122106)
    (full_gram_row31_query 47) (full_residual_row31_query 47)
    complete_dot_31_47 (by decide +kernel)

theorem complete_dot_31_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 48 k) = (-45535410726428) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 48
    fullFactorRow31 fullFactorRow48 full_factor_row31_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_31_48 :
    IntegerResidualGenerated.H0.EntryIdentity 31 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 48
    (-87300526805747190) 8174371298028 (-45535410726428)
    (full_gram_row31_query 48) (full_residual_row31_query 48)
    complete_dot_31_48 (by decide +kernel)

theorem complete_dot_31_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 49 k) = 984649261310 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 49
    fullFactorRow31 fullFactorRow49 full_factor_row31_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_31_49 :
    IntegerResidualGenerated.H0.EntryIdentity 31 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 49
    1887770547152490 (-1280303310) 984649261310
    (full_gram_row31_query 49) (full_residual_row31_query 49)
    complete_dot_31_49 (by decide +kernel)

theorem complete_dot_31_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 50 k) = 984654603816 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 50
    fullFactorRow31 fullFactorRow50 full_factor_row31_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_31_50 :
    IntegerResidualGenerated.H0.EntryIdentity 31 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 50
    1887770547152490 (-10243938149016) 984654603816
    (full_gram_row31_query 50) (full_residual_row31_query 50)
    complete_dot_31_50 (by decide +kernel)

theorem complete_dot_31_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 51 k) = (-78723918451718) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 51
    fullFactorRow31 fullFactorRow51 full_factor_row31_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_31_51 :
    IntegerResidualGenerated.H0.EntryIdentity 31 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 51
    (-150929568841545780) 6338006421318 (-78723918451718)
    (full_gram_row31_query 51) (full_residual_row31_query 51)
    complete_dot_31_51 (by decide +kernel)

theorem complete_dot_31_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 52 k) = (-78723916380486) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 52
    fullFactorRow31 fullFactorRow52 full_factor_row31_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_31_52 :
    IntegerResidualGenerated.H0.EntryIdentity 31 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 52
    (-150929568841545780) 2367038359686 (-78723916380486)
    (full_gram_row31_query 52) (full_residual_row31_query 52)
    complete_dot_31_52 (by decide +kernel)

theorem complete_dot_31_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 53 k) = (-78723917431683) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 53
    fullFactorRow31 fullFactorRow53 full_factor_row31_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_31_53 :
    IntegerResidualGenerated.H0.EntryIdentity 31 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 53
    (-150929568841545780) 4382394299283 (-78723917431683)
    (full_gram_row31_query 53) (full_residual_row31_query 53)
    complete_dot_31_53 (by decide +kernel)

theorem complete_dot_31_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 31 k * IntegerResidualGenerated.H0.cnum 54 k) = 984646672148 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 31 54
    fullFactorRow31 fullFactorRow54 full_factor_row31_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_31_54 :
    IntegerResidualGenerated.H0.EntryIdentity 31 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 31 54
    1887770547152490 4962663672252 984646672148
    (full_gram_row31_query 54) (full_residual_row31_query 54)
    complete_dot_31_54 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_31_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 32 k) = 90385134604260 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 32
    fullFactorRow31 fullFactorRow32 full_factor_row31_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_31_32 :
    IntegerResidualGenerated.K0.EntryIdentity 31 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 32
    652560175251144105 20833942072020 90385134604260
    (full_gram_row31_query 32) (full_residual_row31_query 32)
    complete_dot_31_32 (by decide +kernel)

theorem complete_dot_31_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 33 k) = 90385134128283 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 33
    fullFactorRow31 fullFactorRow33 full_factor_row31_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_31_33 :
    IntegerResidualGenerated.K0.EntryIdentity 31 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 33
    652560175251144105 24270387965241 90385134128283
    (full_gram_row31_query 33) (full_residual_row31_query 33)
    complete_dot_31_33 (by decide +kernel)

theorem complete_dot_31_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 34 k) = 17551922569825 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 34
    fullFactorRow31 fullFactorRow34 full_factor_row31_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_31_34 :
    IntegerResidualGenerated.K0.EntryIdentity 31 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 34
    126720950987036340 54319323190275 17551922569825
    (full_gram_row31_query 34) (full_residual_row31_query 34)
    complete_dot_31_34 (by decide +kernel)

theorem complete_dot_31_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 35 k) = 17551923658561 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 35
    fullFactorRow31 fullFactorRow35 full_factor_row31_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_31_35 :
    IntegerResidualGenerated.K0.EntryIdentity 31 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 35
    126720950987036340 46458896413347 17551923658561
    (full_gram_row31_query 35) (full_residual_row31_query 35)
    complete_dot_31_35 (by decide +kernel)

theorem complete_dot_31_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 36 k) = 17551920145999 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 36
    fullFactorRow31 fullFactorRow36 full_factor_row31_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_31_36 :
    IntegerResidualGenerated.K0.EntryIdentity 31 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 36
    126720950987036340 71818796701773 17551920145999
    (full_gram_row31_query 36) (full_residual_row31_query 36)
    complete_dot_31_36 (by decide +kernel)

theorem complete_dot_31_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279391863316) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 37
    fullFactorRow31 fullFactorRow37 full_factor_row31_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_31_37 :
    IntegerResidualGenerated.K0.EntryIdentity 31 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 37
    (-637357154710120020) 15121068527268 (-88279391863316)
    (full_gram_row31_query 37) (full_residual_row31_query 37)
    complete_dot_31_37 (by decide +kernel)

theorem complete_dot_31_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 38 k) = 17551927792598 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 38
    fullFactorRow31 fullFactorRow38 full_factor_row31_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_31_38 :
    IntegerResidualGenerated.K0.EntryIdentity 31 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 38
    126720950987036340 16612087699746 17551927792598
    (full_gram_row31_query 38) (full_residual_row31_query 38)
    complete_dot_31_38 (by decide +kernel)

theorem complete_dot_31_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843243772299 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 39
    fullFactorRow31 fullFactorRow39 full_factor_row31_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_31_39 :
    IntegerResidualGenerated.K0.EntryIdentity 31 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 39
    172142765725633560 (-41894028908127) 23843243772299
    (full_gram_row31_query 39) (full_residual_row31_query 39)
    complete_dot_31_39 (by decide +kernel)

theorem complete_dot_31_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843244933062 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 40
    fullFactorRow31 fullFactorRow40 full_factor_row31_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_31_40 :
    IntegerResidualGenerated.K0.EntryIdentity 31 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 40
    172142765725633560 (-50274474274926) 23843244933062
    (full_gram_row31_query 40) (full_residual_row31_query 40)
    complete_dot_31_40 (by decide +kernel)

theorem complete_dot_31_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 41 k) = 57589059973270 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 41
    fullFactorRow31 fullFactorRow41 full_factor_row31_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_31_41 :
    IntegerResidualGenerated.K0.EntryIdentity 31 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 41
    415779953383582884 13093187416290 57589059973270
    (full_gram_row31_query 41) (full_residual_row31_query 41)
    complete_dot_31_41 (by decide +kernel)

theorem complete_dot_31_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 42 k) = 57589062853171 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 42
    fullFactorRow31 fullFactorRow42 full_factor_row31_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_31_42 :
    IntegerResidualGenerated.K0.EntryIdentity 31 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 42
    415779953383582884 (-7699044066183) 57589062853171
    (full_gram_row31_query 42) (full_residual_row31_query 42)
    complete_dot_31_42 (by decide +kernel)

theorem complete_dot_31_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 43 k) = 57589064458439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 43
    fullFactorRow31 fullFactorRow43 full_factor_row31_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_31_43 :
    IntegerResidualGenerated.K0.EntryIdentity 31 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 43
    415779953383582884 (-19288714630347) 57589064458439
    (full_gram_row31_query 43) (full_residual_row31_query 43)
    complete_dot_31_43 (by decide +kernel)

theorem complete_dot_31_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843233910979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 44
    fullFactorRow31 fullFactorRow44 full_factor_row31_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_31_44 :
    IntegerResidualGenerated.K0.EntryIdentity 31 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 44
    172142765725633560 29302462972233 23843233910979
    (full_gram_row31_query 44) (full_residual_row31_query 44)
    complete_dot_31_44 (by decide +kernel)

theorem complete_dot_31_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843238902260 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 45
    fullFactorRow31 fullFactorRow45 full_factor_row31_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_31_45 :
    IntegerResidualGenerated.K0.EntryIdentity 31 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 45
    172142765725633560 (-6733452826980) 23843238902260
    (full_gram_row31_query 45) (full_residual_row31_query 45)
    complete_dot_31_45 (by decide +kernel)

theorem complete_dot_31_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551927227445 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 46
    fullFactorRow31 fullFactorRow46 full_factor_row31_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_31_46 :
    IntegerResidualGenerated.K0.EntryIdentity 31 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 46
    126720950987036340 20692364070015 17551927227445
    (full_gram_row31_query 46) (full_residual_row31_query 46)
    complete_dot_31_46 (by decide +kernel)

theorem complete_dot_31_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279391863316) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 47
    fullFactorRow31 fullFactorRow47 full_factor_row31_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_31_47 :
    IntegerResidualGenerated.K0.EntryIdentity 31 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 47
    (-637357154710120020) 15121068527268 (-88279391863316)
    (full_gram_row31_query 47) (full_residual_row31_query 47)
    complete_dot_31_47 (by decide +kernel)

theorem complete_dot_31_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 48 k) = 17551927792598 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 48
    fullFactorRow31 fullFactorRow48 full_factor_row31_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_31_48 :
    IntegerResidualGenerated.K0.EntryIdentity 31 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 48
    126720950987036340 16612087699746 17551927792598
    (full_gram_row31_query 48) (full_residual_row31_query 48)
    complete_dot_31_48 (by decide +kernel)

theorem complete_dot_31_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843243772299 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 49
    fullFactorRow31 fullFactorRow49 full_factor_row31_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_31_49 :
    IntegerResidualGenerated.K0.EntryIdentity 31 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 49
    172142765725633560 (-41894028908127) 23843243772299
    (full_gram_row31_query 49) (full_residual_row31_query 49)
    complete_dot_31_49 (by decide +kernel)

theorem complete_dot_31_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843244933062 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 50
    fullFactorRow31 fullFactorRow50 full_factor_row31_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_31_50 :
    IntegerResidualGenerated.K0.EntryIdentity 31 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 50
    172142765725633560 (-50274474274926) 23843244933062
    (full_gram_row31_query 50) (full_residual_row31_query 50)
    complete_dot_31_50 (by decide +kernel)

theorem complete_dot_31_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 51 k) = 57589059973270 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 51
    fullFactorRow31 fullFactorRow51 full_factor_row31_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_31_51 :
    IntegerResidualGenerated.K0.EntryIdentity 31 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 51
    415779953383582884 13093187416290 57589059973270
    (full_gram_row31_query 51) (full_residual_row31_query 51)
    complete_dot_31_51 (by decide +kernel)

theorem complete_dot_31_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 52 k) = 57589062853171 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 52
    fullFactorRow31 fullFactorRow52 full_factor_row31_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_31_52 :
    IntegerResidualGenerated.K0.EntryIdentity 31 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 52
    415779953383582884 (-7699044066183) 57589062853171
    (full_gram_row31_query 52) (full_residual_row31_query 52)
    complete_dot_31_52 (by decide +kernel)

theorem complete_dot_31_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 53 k) = 57589064458439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 53
    fullFactorRow31 fullFactorRow53 full_factor_row31_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_31_53 :
    IntegerResidualGenerated.K0.EntryIdentity 31 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 53
    415779953383582884 (-19288714630347) 57589064458439
    (full_gram_row31_query 53) (full_residual_row31_query 53)
    complete_dot_31_53 (by decide +kernel)

theorem complete_dot_31_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 31 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843233910979 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 31 54
    fullFactorRow31 fullFactorRow54 full_factor_row31_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_31_54 :
    IntegerResidualGenerated.K0.EntryIdentity 31 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 31 54
    172142765725633560 29302462972233 23843233910979
    (full_gram_row31_query 54) (full_residual_row31_query 54)
    complete_dot_31_54 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
