/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row34Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row34Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_34_34
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row57
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row34
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_34_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 34 k) = 538254953104781 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 34
    fullFactorRow34 fullFactorRow34 full_factor_row34_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_34_34 :
    IntegerResidualGenerated.H0.EntryIdentity 34 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 34
    1033860157683250755 1917223335811517019 538254953104781
    (full_gram_row34_query 34) (full_residual_row34_query 34)
    complete_dot_34_34 (by decide +kernel)

theorem complete_dot_34_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 35 k) = 345935833942867 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 35
    fullFactorRow34 fullFactorRow35 full_factor_row34_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_34_35 :
    IntegerResidualGenerated.H0.EntryIdentity 34 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 35
    663228514322475860 (-12448622695267) 345935833942867
    (full_gram_row34_query 35) (full_residual_row34_query 35)
    complete_dot_34_35 (by decide +kernel)

theorem complete_dot_34_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 36 k) = 345935828816398 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 36
    fullFactorRow34 fullFactorRow36 full_factor_row34_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_34_36 :
    IntegerResidualGenerated.H0.EntryIdentity 34 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 36
    663228514322475860 (-2620151201998) 345935828816398
    (full_gram_row34_query 36) (full_residual_row34_query 36)
    complete_dot_34_36 (by decide +kernel)

theorem complete_dot_34_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683523005708) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 37
    fullFactorRow34 fullFactorRow37 full_factor_row34_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_34_37 :
    IntegerResidualGenerated.H0.EntryIdentity 34 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 37
    (-181527332438635040) 12551431343308 (-94683523005708)
    (full_gram_row34_query 37) (full_residual_row34_query 37)
    complete_dot_34_37 (by decide +kernel)

theorem complete_dot_34_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723902666022) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 38
    fullFactorRow34 fullFactorRow38 full_factor_row34_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_34_38 :
    IntegerResidualGenerated.H0.EntryIdentity 34 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 38
    (-150929568841545780) (-23926345735578) (-78723902666022)
    (full_gram_row34_query 38) (full_residual_row34_query 38)
    complete_dot_34_38 (by decide +kernel)

theorem complete_dot_34_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723900963899) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 39
    fullFactorRow34 fullFactorRow39 full_factor_row34_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_34_39 :
    IntegerResidualGenerated.H0.EntryIdentity 34 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 39
    (-150929568841545780) (-27189657653301) (-78723900963899)
    (full_gram_row34_query 39) (full_residual_row34_query 39)
    complete_dot_34_39 (by decide +kernel)

theorem complete_dot_34_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723901584109) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 40
    fullFactorRow34 fullFactorRow40 full_factor_row34_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_34_40 :
    IntegerResidualGenerated.H0.EntryIdentity 34 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 40
    (-150929568841545780) (-26000590421091) (-78723901584109)
    (full_gram_row34_query 40) (full_residual_row34_query 40)
    complete_dot_34_40 (by decide +kernel)

theorem complete_dot_34_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 41 k) = (-45535386682484) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 41
    fullFactorRow34 fullFactorRow41 full_factor_row34_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_34_41 :
    IntegerResidualGenerated.H0.EntryIdentity 34 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 41
    (-87300526805747190) (-37922702182716) (-45535386682484)
    (full_gram_row34_query 41) (full_residual_row34_query 41)
    complete_dot_34_41 (by decide +kernel)

theorem complete_dot_34_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 42 k) = 984659085257 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 42
    fullFactorRow34 fullFactorRow42 full_factor_row34_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_34_42 :
    IntegerResidualGenerated.H0.EntryIdentity 34 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 42
    1887770547152490 (-18835761315657) 984659085257
    (full_gram_row34_query 42) (full_residual_row34_query 42)
    complete_dot_34_42 (by decide +kernel)

theorem complete_dot_34_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 43 k) = 984658689032 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 43
    fullFactorRow34 fullFactorRow43 full_factor_row34_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_34_43 :
    IntegerResidualGenerated.H0.EntryIdentity 34 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 43
    1887770547152490 (-18076118349432) 984658689032
    (full_gram_row34_query 43) (full_residual_row34_query 43)
    complete_dot_34_43 (by decide +kernel)

theorem complete_dot_34_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 44 k) = 984634824962 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 44
    fullFactorRow34 fullFactorRow44 full_factor_row34_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_34_44 :
    IntegerResidualGenerated.H0.EntryIdentity 34 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 44
    1887770547152490 27676100518638 984634824962
    (full_gram_row34_query 44) (full_residual_row34_query 44)
    complete_dot_34_44 (by decide +kernel)

theorem complete_dot_34_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 45 k) = 984651273305 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 45
    fullFactorRow34 fullFactorRow45 full_factor_row34_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_34_45 :
    IntegerResidualGenerated.H0.EntryIdentity 34 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 45
    1887770547152490 (-3858679129305) 984651273305
    (full_gram_row34_query 45) (full_residual_row34_query 45)
    complete_dot_34_45 (by decide +kernel)

theorem complete_dot_34_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 46 k) = (-45535398471845) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 46
    fullFactorRow34 fullFactorRow46 full_factor_row34_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_34_46 :
    IntegerResidualGenerated.H0.EntryIdentity 34 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 46
    (-87300526805747190) (-15320127484155) (-45535398471845)
    (full_gram_row34_query 46) (full_residual_row34_query 46)
    complete_dot_34_46 (by decide +kernel)

theorem complete_dot_34_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683523005708) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 47
    fullFactorRow34 fullFactorRow47 full_factor_row34_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_34_47 :
    IntegerResidualGenerated.H0.EntryIdentity 34 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 47
    (-181527332438635040) 12551431343308 (-94683523005708)
    (full_gram_row34_query 47) (full_residual_row34_query 47)
    complete_dot_34_47 (by decide +kernel)

theorem complete_dot_34_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723902666022) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 48
    fullFactorRow34 fullFactorRow48 full_factor_row34_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_34_48 :
    IntegerResidualGenerated.H0.EntryIdentity 34 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 48
    (-150929568841545780) (-23926345735578) (-78723902666022)
    (full_gram_row34_query 48) (full_residual_row34_query 48)
    complete_dot_34_48 (by decide +kernel)

theorem complete_dot_34_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723900963899) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 49
    fullFactorRow34 fullFactorRow49 full_factor_row34_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_34_49 :
    IntegerResidualGenerated.H0.EntryIdentity 34 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 49
    (-150929568841545780) (-27189657653301) (-78723900963899)
    (full_gram_row34_query 49) (full_residual_row34_query 49)
    complete_dot_34_49 (by decide +kernel)

theorem complete_dot_34_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723901584109) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 50
    fullFactorRow34 fullFactorRow50 full_factor_row34_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_34_50 :
    IntegerResidualGenerated.H0.EntryIdentity 34 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 50
    (-150929568841545780) (-26000590421091) (-78723901584109)
    (full_gram_row34_query 50) (full_residual_row34_query 50)
    complete_dot_34_50 (by decide +kernel)

theorem complete_dot_34_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 51 k) = (-45535386682484) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 51
    fullFactorRow34 fullFactorRow51 full_factor_row34_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_34_51 :
    IntegerResidualGenerated.H0.EntryIdentity 34 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 51
    (-87300526805747190) (-37922702182716) (-45535386682484)
    (full_gram_row34_query 51) (full_residual_row34_query 51)
    complete_dot_34_51 (by decide +kernel)

theorem complete_dot_34_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 52 k) = 984659085257 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 52
    fullFactorRow34 fullFactorRow52 full_factor_row34_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_34_52 :
    IntegerResidualGenerated.H0.EntryIdentity 34 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 52
    1887770547152490 (-18835761315657) 984659085257
    (full_gram_row34_query 52) (full_residual_row34_query 52)
    complete_dot_34_52 (by decide +kernel)

theorem complete_dot_34_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 53 k) = 984658689032 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 53
    fullFactorRow34 fullFactorRow53 full_factor_row34_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_34_53 :
    IntegerResidualGenerated.H0.EntryIdentity 34 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 53
    1887770547152490 (-18076118349432) 984658689032
    (full_gram_row34_query 53) (full_residual_row34_query 53)
    complete_dot_34_53 (by decide +kernel)

theorem complete_dot_34_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 54 k) = 984634824962 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 54
    fullFactorRow34 fullFactorRow54 full_factor_row34_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_34_54 :
    IntegerResidualGenerated.H0.EntryIdentity 34 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 54
    1887770547152490 27676100518638 984634824962
    (full_gram_row34_query 54) (full_residual_row34_query 54)
    complete_dot_34_54 (by decide +kernel)

theorem complete_dot_34_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 55 k) = 984651273305 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 55
    fullFactorRow34 fullFactorRow55 full_factor_row34_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_34_55 :
    IntegerResidualGenerated.H0.EntryIdentity 34 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 55
    1887770547152490 (-3858679129305) 984651273305
    (full_gram_row34_query 55) (full_residual_row34_query 55)
    complete_dot_34_55 (by decide +kernel)

theorem complete_dot_34_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 56 k) = (-45535398471845) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 56
    fullFactorRow34 fullFactorRow56 full_factor_row34_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_34_56 :
    IntegerResidualGenerated.H0.EntryIdentity 34 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 56
    (-87300526805747190) (-15320127484155) (-45535398471845)
    (full_gram_row34_query 56) (full_residual_row34_query 56)
    complete_dot_34_56 (by decide +kernel)

theorem complete_dot_34_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 34 k * IntegerResidualGenerated.H0.cnum 57 k) = (-94683523005708) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 34 57
    fullFactorRow34 fullFactorRow57 full_factor_row34_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_34_57 :
    IntegerResidualGenerated.H0.EntryIdentity 34 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 34 57
    (-181527332438635040) 12551431343308 (-94683523005708)
    (full_gram_row34_query 57) (full_residual_row34_query 57)
    complete_dot_34_57 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_34_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 34 k) = 159745043508043 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 34
    fullFactorRow34 fullFactorRow34 full_factor_row34_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_34_34 :
    IntegerResidualGenerated.K0.EntryIdentity 34 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 34
    1160542665345899385 7219713342705250761 159745043508043
    (full_gram_row34_query 34) (full_residual_row34_query 34)
    complete_dot_34_34 (by decide +kernel)

theorem complete_dot_34_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 35 k) = 90385138234277 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 35
    fullFactorRow34 fullFactorRow35 full_factor_row34_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_34_35 :
    IntegerResidualGenerated.K0.EntryIdentity 34 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 35
    652560175251144105 (-5373956654121) 90385138234277
    (full_gram_row34_query 35) (full_residual_row34_query 35)
    complete_dot_34_35 (by decide +kernel)

theorem complete_dot_34_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 36 k) = 90385140234978 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 36
    fullFactorRow34 fullFactorRow36 full_factor_row34_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_34_36 :
    IntegerResidualGenerated.K0.EntryIdentity 34 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 36
    652560175251144105 (-19818563714994) 90385140234978
    (full_gram_row34_query 36) (full_residual_row34_query 36)
    complete_dot_34_36 (by decide +kernel)

theorem complete_dot_34_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279378373753) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 37
    fullFactorRow34 fullFactorRow37 full_factor_row34_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_34_37 :
    IntegerResidualGenerated.K0.EntryIdentity 34 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 37
    (-637357154710120020) (-82270514201931) (-88279378373753)
    (full_gram_row34_query 37) (full_residual_row34_query 37)
    complete_dot_34_37 (by decide +kernel)

theorem complete_dot_34_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589059083563 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 38
    fullFactorRow34 fullFactorRow38 full_factor_row34_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_34_38 :
    IntegerResidualGenerated.K0.EntryIdentity 34 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 38
    415779953383582884 19516669992801 57589059083563
    (full_gram_row34_query 38) (full_residual_row34_query 38)
    complete_dot_34_38 (by decide +kernel)

theorem complete_dot_34_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589053741158 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 39
    fullFactorRow34 fullFactorRow39 full_factor_row34_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_34_39 :
    IntegerResidualGenerated.K0.EntryIdentity 34 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 39
    415779953383582884 58087621366866 57589053741158
    (full_gram_row34_query 39) (full_residual_row34_query 39)
    complete_dot_34_39 (by decide +kernel)

theorem complete_dot_34_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589055702847 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 40
    fullFactorRow34 fullFactorRow40 full_factor_row34_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_34_40 :
    IntegerResidualGenerated.K0.EntryIdentity 34 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 40
    415779953383582884 43924672090269 57589055702847
    (full_gram_row34_query 40) (full_residual_row34_query 40)
    complete_dot_34_40 (by decide +kernel)

theorem complete_dot_34_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 41 k) = 17551929420267 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 41
    fullFactorRow34 fullFactorRow41 full_factor_row34_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_34_41 :
    IntegerResidualGenerated.K0.EntryIdentity 34 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 41
    126720950987036340 4860687000609 17551929420267
    (full_gram_row34_query 41) (full_residual_row34_query 41)
    complete_dot_34_41 (by decide +kernel)

theorem complete_dot_34_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843233819203 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 42
    fullFactorRow34 fullFactorRow42 full_factor_row34_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_34_42 :
    IntegerResidualGenerated.K0.EntryIdentity 34 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 42
    172142765725633560 29965064859081 23843233819203
    (full_gram_row34_query 42) (full_residual_row34_query 42)
    complete_dot_34_42 (by decide +kernel)

theorem complete_dot_34_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843239376990 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 43
    fullFactorRow34 fullFactorRow43 full_factor_row34_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_34_43 :
    IntegerResidualGenerated.K0.EntryIdentity 34 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 43
    172142765725633560 (-10160895663270) 23843239376990
    (full_gram_row34_query 43) (full_residual_row34_query 43)
    complete_dot_34_43 (by decide +kernel)

theorem complete_dot_34_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843242453948 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 44
    fullFactorRow34 fullFactorRow44 full_factor_row34_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_34_44 :
    IntegerResidualGenerated.K0.EntryIdentity 34 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 44
    172142765725633560 (-32375833953804) 23843242453948
    (full_gram_row34_query 44) (full_residual_row34_query 44)
    complete_dot_34_44 (by decide +kernel)

theorem complete_dot_34_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843238889430 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 45
    fullFactorRow34 fullFactorRow45 full_factor_row34_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_34_45 :
    IntegerResidualGenerated.K0.EntryIdentity 34 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 45
    172142765725633560 (-6640823139390) 23843238889430
    (full_gram_row34_query 45) (full_residual_row34_query 45)
    complete_dot_34_45 (by decide +kernel)

theorem complete_dot_34_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 46 k) = 17551926770906 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 46
    fullFactorRow34 fullFactorRow46 full_factor_row34_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_34_46 :
    IntegerResidualGenerated.K0.EntryIdentity 34 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 46
    126720950987036340 23988472015662 17551926770906
    (full_gram_row34_query 46) (full_residual_row34_query 46)
    complete_dot_34_46 (by decide +kernel)

theorem complete_dot_34_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279378373753) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 47
    fullFactorRow34 fullFactorRow47 full_factor_row34_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_34_47 :
    IntegerResidualGenerated.K0.EntryIdentity 34 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 47
    (-637357154710120020) (-82270514201931) (-88279378373753)
    (full_gram_row34_query 47) (full_residual_row34_query 47)
    complete_dot_34_47 (by decide +kernel)

theorem complete_dot_34_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589059083563 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 48
    fullFactorRow34 fullFactorRow48 full_factor_row34_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_34_48 :
    IntegerResidualGenerated.K0.EntryIdentity 34 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 48
    415779953383582884 19516669992801 57589059083563
    (full_gram_row34_query 48) (full_residual_row34_query 48)
    complete_dot_34_48 (by decide +kernel)

theorem complete_dot_34_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589053741158 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 49
    fullFactorRow34 fullFactorRow49 full_factor_row34_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_34_49 :
    IntegerResidualGenerated.K0.EntryIdentity 34 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 49
    415779953383582884 58087621366866 57589053741158
    (full_gram_row34_query 49) (full_residual_row34_query 49)
    complete_dot_34_49 (by decide +kernel)

theorem complete_dot_34_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589055702847 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 50
    fullFactorRow34 fullFactorRow50 full_factor_row34_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_34_50 :
    IntegerResidualGenerated.K0.EntryIdentity 34 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 50
    415779953383582884 43924672090269 57589055702847
    (full_gram_row34_query 50) (full_residual_row34_query 50)
    complete_dot_34_50 (by decide +kernel)

theorem complete_dot_34_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 51 k) = 17551929420267 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 51
    fullFactorRow34 fullFactorRow51 full_factor_row34_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_34_51 :
    IntegerResidualGenerated.K0.EntryIdentity 34 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 51
    126720950987036340 4860687000609 17551929420267
    (full_gram_row34_query 51) (full_residual_row34_query 51)
    complete_dot_34_51 (by decide +kernel)

theorem complete_dot_34_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843233819203 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 52
    fullFactorRow34 fullFactorRow52 full_factor_row34_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_34_52 :
    IntegerResidualGenerated.K0.EntryIdentity 34 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 52
    172142765725633560 29965064859081 23843233819203
    (full_gram_row34_query 52) (full_residual_row34_query 52)
    complete_dot_34_52 (by decide +kernel)

theorem complete_dot_34_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843239376990 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 53
    fullFactorRow34 fullFactorRow53 full_factor_row34_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_34_53 :
    IntegerResidualGenerated.K0.EntryIdentity 34 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 53
    172142765725633560 (-10160895663270) 23843239376990
    (full_gram_row34_query 53) (full_residual_row34_query 53)
    complete_dot_34_53 (by decide +kernel)

theorem complete_dot_34_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 54 k) = 23843242453948 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 54
    fullFactorRow34 fullFactorRow54 full_factor_row34_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_34_54 :
    IntegerResidualGenerated.K0.EntryIdentity 34 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 54
    172142765725633560 (-32375833953804) 23843242453948
    (full_gram_row34_query 54) (full_residual_row34_query 54)
    complete_dot_34_54 (by decide +kernel)

theorem complete_dot_34_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 55 k) = 23843238889430 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 55
    fullFactorRow34 fullFactorRow55 full_factor_row34_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_34_55 :
    IntegerResidualGenerated.K0.EntryIdentity 34 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 55
    172142765725633560 (-6640823139390) 23843238889430
    (full_gram_row34_query 55) (full_residual_row34_query 55)
    complete_dot_34_55 (by decide +kernel)

theorem complete_dot_34_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 56 k) = 17551926770906 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 56
    fullFactorRow34 fullFactorRow56 full_factor_row34_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_34_56 :
    IntegerResidualGenerated.K0.EntryIdentity 34 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 56
    126720950987036340 23988472015662 17551926770906
    (full_gram_row34_query 56) (full_residual_row34_query 56)
    complete_dot_34_56 (by decide +kernel)

theorem complete_dot_34_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 34 k * IntegerResidualGenerated.K0.cnum 57 k) = (-88279378373753) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 34 57
    fullFactorRow34 fullFactorRow57 full_factor_row34_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_34_57 :
    IntegerResidualGenerated.K0.EntryIdentity 34 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 34 57
    (-637357154710120020) (-82270514201931) (-88279378373753)
    (full_gram_row34_query 57) (full_residual_row34_query 57)
    complete_dot_34_57 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
