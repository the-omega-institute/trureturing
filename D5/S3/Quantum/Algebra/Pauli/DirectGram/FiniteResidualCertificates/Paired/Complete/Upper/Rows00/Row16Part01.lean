/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row16Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row16Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_16_40
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row16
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row62
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row63
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_16_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 40 k) = (-94683516425281) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 40
    fullFactorRow16 fullFactorRow40 full_factor_row16_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_16_40 :
    IntegerResidualGenerated.H0.EntryIdentity 16 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 40
    (-181527332438635040) (-64569881519) (-94683516425281)
    (full_gram_row16_query 40) (full_residual_row16_query 40)
    complete_dot_16_40 (by decide +kernel)

theorem complete_dot_16_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 41 k) = (-94683519027369) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 41
    fullFactorRow16 fullFactorRow41 full_factor_row16_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_16_41 :
    IntegerResidualGenerated.H0.EntryIdentity 16 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 41
    (-181527332438635040) 4924155834169 (-94683519027369)
    (full_gram_row16_query 41) (full_residual_row16_query 41)
    complete_dot_16_41 (by decide +kernel)

theorem complete_dot_16_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 42 k) = (-94683514363204) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 42
    fullFactorRow16 fullFactorRow42 full_factor_row16_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_16_42 :
    IntegerResidualGenerated.H0.EntryIdentity 16 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 42
    (-181527332438635040) (-4017985967996) (-94683514363204)
    (full_gram_row16_query 42) (full_residual_row16_query 42)
    complete_dot_16_42 (by decide +kernel)

theorem complete_dot_16_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 43 k) = (-94683513253130) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 43
    fullFactorRow16 fullFactorRow43 full_factor_row16_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_16_43 :
    IntegerResidualGenerated.H0.EntryIdentity 16 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 43
    (-181527332438635040) (-6146220950870) (-94683513253130)
    (full_gram_row16_query 43) (full_residual_row16_query 43)
    complete_dot_16_43 (by decide +kernel)

theorem complete_dot_16_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 44 k) = (-70623367090529) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 44
    fullFactorRow16 fullFactorRow44 full_factor_row16_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_16_44 :
    IntegerResidualGenerated.H0.EntryIdentity 16 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 44
    (-135399175439062260) 14570267029329 (-70623367090529)
    (full_gram_row16_query 44) (full_residual_row16_query 44)
    complete_dot_16_44 (by decide +kernel)

theorem complete_dot_16_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 45 k) = 18031313470015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 45
    fullFactorRow16 fullFactorRow45 full_factor_row16_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_16_45 :
    IntegerResidualGenerated.H0.EntryIdentity 16 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 45
    34569671460686817 19244660588985 18031313470015
    (full_gram_row16_query 45) (full_residual_row16_query 45)
    complete_dot_16_45 (by decide +kernel)

theorem complete_dot_16_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 46 k) = 18031313470015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 46
    fullFactorRow16 fullFactorRow46 full_factor_row16_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_16_46 :
    IntegerResidualGenerated.H0.EntryIdentity 16 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 46
    34569671460686817 19244660588985 18031313470015
    (full_gram_row16_query 46) (full_residual_row16_query 46)
    complete_dot_16_46 (by decide +kernel)

theorem complete_dot_16_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 47 k) = 112481458941534 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 47
    fullFactorRow16 fullFactorRow47 full_factor_row16_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_16_47 :
    IntegerResidualGenerated.H0.EntryIdentity 16 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 47
    215649548603409804 (-16960758122334) 112481458941534
    (full_gram_row16_query 47) (full_residual_row16_query 47)
    complete_dot_16_47 (by decide +kernel)

theorem complete_dot_16_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 48 k) = (-94683518234580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 48
    fullFactorRow16 fullFactorRow48 full_factor_row16_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_16_48 :
    IntegerResidualGenerated.H0.EntryIdentity 16 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 48
    (-181527332438635040) 3404219970580 (-94683518234580)
    (full_gram_row16_query 48) (full_residual_row16_query 48)
    complete_dot_16_48 (by decide +kernel)

theorem complete_dot_16_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 49 k) = (-94683512512930) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 49
    fullFactorRow16 fullFactorRow49 full_factor_row16_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_16_49 :
    IntegerResidualGenerated.H0.EntryIdentity 16 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 49
    (-181527332438635040) (-7565333131070) (-94683512512930)
    (full_gram_row16_query 49) (full_residual_row16_query 49)
    complete_dot_16_49 (by decide +kernel)

theorem complete_dot_16_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 50 k) = (-94683516425281) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 50
    fullFactorRow16 fullFactorRow50 full_factor_row16_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_16_50 :
    IntegerResidualGenerated.H0.EntryIdentity 16 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 50
    (-181527332438635040) (-64569881519) (-94683516425281)
    (full_gram_row16_query 50) (full_residual_row16_query 50)
    complete_dot_16_50 (by decide +kernel)

theorem complete_dot_16_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 51 k) = (-94683519027369) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 51
    fullFactorRow16 fullFactorRow51 full_factor_row16_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_16_51 :
    IntegerResidualGenerated.H0.EntryIdentity 16 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 51
    (-181527332438635040) 4924155834169 (-94683519027369)
    (full_gram_row16_query 51) (full_residual_row16_query 51)
    complete_dot_16_51 (by decide +kernel)

theorem complete_dot_16_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 52 k) = (-94683514363204) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 52
    fullFactorRow16 fullFactorRow52 full_factor_row16_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_16_52 :
    IntegerResidualGenerated.H0.EntryIdentity 16 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 52
    (-181527332438635040) (-4017985967996) (-94683514363204)
    (full_gram_row16_query 52) (full_residual_row16_query 52)
    complete_dot_16_52 (by decide +kernel)

theorem complete_dot_16_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 53 k) = (-94683513253130) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 53
    fullFactorRow16 fullFactorRow53 full_factor_row16_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_16_53 :
    IntegerResidualGenerated.H0.EntryIdentity 16 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 53
    (-181527332438635040) (-6146220950870) (-94683513253130)
    (full_gram_row16_query 53) (full_residual_row16_query 53)
    complete_dot_16_53 (by decide +kernel)

theorem complete_dot_16_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 54 k) = (-70623367090529) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 54
    fullFactorRow16 fullFactorRow54 full_factor_row16_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_16_54 :
    IntegerResidualGenerated.H0.EntryIdentity 16 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 54
    (-135399175439062260) 14570267029329 (-70623367090529)
    (full_gram_row16_query 54) (full_residual_row16_query 54)
    complete_dot_16_54 (by decide +kernel)

theorem complete_dot_16_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 55 k) = 18031313470015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 55
    fullFactorRow16 fullFactorRow55 full_factor_row16_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_16_55 :
    IntegerResidualGenerated.H0.EntryIdentity 16 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 55
    34569671460686817 19244660588985 18031313470015
    (full_gram_row16_query 55) (full_residual_row16_query 55)
    complete_dot_16_55 (by decide +kernel)

theorem complete_dot_16_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 56 k) = 18031313470015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 56
    fullFactorRow16 fullFactorRow56 full_factor_row16_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_16_56 :
    IntegerResidualGenerated.H0.EntryIdentity 16 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 56
    34569671460686817 19244660588985 18031313470015
    (full_gram_row16_query 56) (full_residual_row16_query 56)
    complete_dot_16_56 (by decide +kernel)

theorem complete_dot_16_57 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 57 k) = 112481458941534 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 57
    fullFactorRow16 fullFactorRow57 full_factor_row16_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_16_57 :
    IntegerResidualGenerated.H0.EntryIdentity 16 57 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 57
    215649548603409804 (-16960758122334) 112481458941534
    (full_gram_row16_query 57) (full_residual_row16_query 57)
    complete_dot_16_57 (by decide +kernel)

theorem complete_dot_16_58 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 58 k) = (-94683518234580) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 58
    fullFactorRow16 fullFactorRow58 full_factor_row16_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_16_58 :
    IntegerResidualGenerated.H0.EntryIdentity 16 58 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 58
    (-181527332438635040) 3404219970580 (-94683518234580)
    (full_gram_row16_query 58) (full_residual_row16_query 58)
    complete_dot_16_58 (by decide +kernel)

theorem complete_dot_16_59 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 59 k) = (-94683512512930) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 59
    fullFactorRow16 fullFactorRow59 full_factor_row16_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_16_59 :
    IntegerResidualGenerated.H0.EntryIdentity 16 59 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 59
    (-181527332438635040) (-7565333131070) (-94683512512930)
    (full_gram_row16_query 59) (full_residual_row16_query 59)
    complete_dot_16_59 (by decide +kernel)

theorem complete_dot_16_60 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 60 k) = (-94683516425281) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 60
    fullFactorRow16 fullFactorRow60 full_factor_row16_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_16_60 :
    IntegerResidualGenerated.H0.EntryIdentity 16 60 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 60
    (-181527332438635040) (-64569881519) (-94683516425281)
    (full_gram_row16_query 60) (full_residual_row16_query 60)
    complete_dot_16_60 (by decide +kernel)

theorem complete_dot_16_61 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 61 k) = (-94683519027369) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 61
    fullFactorRow16 fullFactorRow61 full_factor_row16_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_16_61 :
    IntegerResidualGenerated.H0.EntryIdentity 16 61 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 61
    (-181527332438635040) 4924155834169 (-94683519027369)
    (full_gram_row16_query 61) (full_residual_row16_query 61)
    complete_dot_16_61 (by decide +kernel)

theorem complete_dot_16_62 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 62 k) = (-94683514363204) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 62
    fullFactorRow16 fullFactorRow62 full_factor_row16_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_16_62 :
    IntegerResidualGenerated.H0.EntryIdentity 16 62 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 62
    (-181527332438635040) (-4017985967996) (-94683514363204)
    (full_gram_row16_query 62) (full_residual_row16_query 62)
    complete_dot_16_62 (by decide +kernel)

theorem complete_dot_16_63 :
    (∑ k, IntegerResidualGenerated.H0.cnum 16 k * IntegerResidualGenerated.H0.cnum 63 k) = (-94683513253130) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 16 63
    fullFactorRow16 fullFactorRow63 full_factor_row16_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_16_63 :
    IntegerResidualGenerated.H0.EntryIdentity 16 63 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 16 63
    (-181527332438635040) (-6146220950870) (-94683513253130)
    (full_gram_row16_query 63) (full_residual_row16_query 63)
    complete_dot_16_63 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_16_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 40 k) = (-88279388112890) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 40
    fullFactorRow16 fullFactorRow40 full_factor_row16_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_16_40 :
    IntegerResidualGenerated.K0.EntryIdentity 16 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 40
    (-637357154710120020) (-11956155846030) (-88279388112890)
    (full_gram_row16_query 40) (full_residual_row16_query 40)
    complete_dot_16_40 (by decide +kernel)

theorem complete_dot_16_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 41 k) = (-88279386913536) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 41
    fullFactorRow16 fullFactorRow41 full_factor_row16_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_16_41 :
    IntegerResidualGenerated.K0.EntryIdentity 16 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 41
    (-637357154710120020) (-20615219472672) (-88279386913536)
    (full_gram_row16_query 41) (full_residual_row16_query 41)
    complete_dot_16_41 (by decide +kernel)

theorem complete_dot_16_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 42 k) = (-88279388499333) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 42
    fullFactorRow16 fullFactorRow42 full_factor_row16_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_16_42 :
    IntegerResidualGenerated.K0.EntryIdentity 16 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 42
    (-637357154710120020) (-9166125108591) (-88279388499333)
    (full_gram_row16_query 42) (full_residual_row16_query 42)
    complete_dot_16_42 (by decide +kernel)

theorem complete_dot_16_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 43 k) = (-88279389475905) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 43
    fullFactorRow16 fullFactorRow43 full_factor_row16_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_16_43 :
    IntegerResidualGenerated.K0.EntryIdentity 16 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 43
    (-637357154710120020) (-2115496950435) (-88279389475905)
    (full_gram_row16_query 43) (full_residual_row16_query 43)
    complete_dot_16_43 (by decide +kernel)

theorem complete_dot_16_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 44 k) = (-112905103384755) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 44
    fullFactorRow16 fullFactorRow44 full_factor_row16_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_16_44 :
    IntegerResidualGenerated.K0.EntryIdentity 16 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 44
    (-815149241816210840) (-24836748079385) (-112905103384755)
    (full_gram_row16_query 44) (full_residual_row16_query 44)
    complete_dot_16_44 (by decide +kernel)

theorem complete_dot_16_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 45 k) = (-65128774284169) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 45
    fullFactorRow16 fullFactorRow45 full_factor_row16_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_16_45 :
    IntegerResidualGenerated.K0.EntryIdentity 16 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 45
    (-470215009082123910) (-42982186236363) (-65128774284169)
    (full_gram_row16_query 45) (full_residual_row16_query 45)
    complete_dot_16_45 (by decide +kernel)

theorem complete_dot_16_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 46 k) = (-65128774284169) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 46
    fullFactorRow16 fullFactorRow46 full_factor_row16_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_16_46 :
    IntegerResidualGenerated.K0.EntryIdentity 16 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 46
    (-470215009082123910) (-42982186236363) (-65128774284169)
    (full_gram_row16_query 46) (full_residual_row16_query 46)
    complete_dot_16_46 (by decide +kernel)

theorem complete_dot_16_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 47 k) = 197798651429296 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 47
    fullFactorRow16 fullFactorRow47 full_factor_row16_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_16_47 :
    IntegerResidualGenerated.K0.EntryIdentity 16 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 47
    1428061476628975320 113603332650192 197798651429296
    (full_gram_row16_query 47) (full_residual_row16_query 47)
    complete_dot_16_47 (by decide +kernel)

theorem complete_dot_16_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 48 k) = (-88279387616119) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 48
    fullFactorRow16 fullFactorRow48 full_factor_row16_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_16_48 :
    IntegerResidualGenerated.K0.EntryIdentity 16 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 48
    (-637357154710120020) (-15542729699013) (-88279387616119)
    (full_gram_row16_query 48) (full_residual_row16_query 48)
    complete_dot_16_48 (by decide +kernel)

theorem complete_dot_16_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 49 k) = (-88279391214639) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 49
    fullFactorRow16 fullFactorRow49 full_factor_row16_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_16_49 :
    IntegerResidualGenerated.K0.EntryIdentity 16 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 49
    (-637357154710120020) 10437767836947 (-88279391214639)
    (full_gram_row16_query 49) (full_residual_row16_query 49)
    complete_dot_16_49 (by decide +kernel)

theorem complete_dot_16_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 50 k) = (-88279388112890) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 50
    fullFactorRow16 fullFactorRow50 full_factor_row16_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_16_50 :
    IntegerResidualGenerated.K0.EntryIdentity 16 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 50
    (-637357154710120020) (-11956155846030) (-88279388112890)
    (full_gram_row16_query 50) (full_residual_row16_query 50)
    complete_dot_16_50 (by decide +kernel)

theorem complete_dot_16_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 51 k) = (-88279386913536) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 51
    fullFactorRow16 fullFactorRow51 full_factor_row16_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_16_51 :
    IntegerResidualGenerated.K0.EntryIdentity 16 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 51
    (-637357154710120020) (-20615219472672) (-88279386913536)
    (full_gram_row16_query 51) (full_residual_row16_query 51)
    complete_dot_16_51 (by decide +kernel)

theorem complete_dot_16_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 52 k) = (-88279388499333) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 52
    fullFactorRow16 fullFactorRow52 full_factor_row16_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_16_52 :
    IntegerResidualGenerated.K0.EntryIdentity 16 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 52
    (-637357154710120020) (-9166125108591) (-88279388499333)
    (full_gram_row16_query 52) (full_residual_row16_query 52)
    complete_dot_16_52 (by decide +kernel)

theorem complete_dot_16_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 53 k) = (-88279389475905) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 53
    fullFactorRow16 fullFactorRow53 full_factor_row16_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_16_53 :
    IntegerResidualGenerated.K0.EntryIdentity 16 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 53
    (-637357154710120020) (-2115496950435) (-88279389475905)
    (full_gram_row16_query 53) (full_residual_row16_query 53)
    complete_dot_16_53 (by decide +kernel)

theorem complete_dot_16_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 54 k) = (-112905103384755) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 54
    fullFactorRow16 fullFactorRow54 full_factor_row16_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_16_54 :
    IntegerResidualGenerated.K0.EntryIdentity 16 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 54
    (-815149241816210840) (-24836748079385) (-112905103384755)
    (full_gram_row16_query 54) (full_residual_row16_query 54)
    complete_dot_16_54 (by decide +kernel)

theorem complete_dot_16_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 55 k) = (-65128774284169) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 55
    fullFactorRow16 fullFactorRow55 full_factor_row16_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_16_55 :
    IntegerResidualGenerated.K0.EntryIdentity 16 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 55
    (-470215009082123910) (-42982186236363) (-65128774284169)
    (full_gram_row16_query 55) (full_residual_row16_query 55)
    complete_dot_16_55 (by decide +kernel)

theorem complete_dot_16_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 56 k) = (-65128774284169) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 56
    fullFactorRow16 fullFactorRow56 full_factor_row16_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_16_56 :
    IntegerResidualGenerated.K0.EntryIdentity 16 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 56
    (-470215009082123910) (-42982186236363) (-65128774284169)
    (full_gram_row16_query 56) (full_residual_row16_query 56)
    complete_dot_16_56 (by decide +kernel)

theorem complete_dot_16_57 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 57 k) = 197798651429296 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 57
    fullFactorRow16 fullFactorRow57 full_factor_row16_query full_factor_row57_query).trans
    (by decide +kernel)

theorem full_entry_16_57 :
    IntegerResidualGenerated.K0.EntryIdentity 16 57 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 57
    1428061476628975320 113603332650192 197798651429296
    (full_gram_row16_query 57) (full_residual_row16_query 57)
    complete_dot_16_57 (by decide +kernel)

theorem complete_dot_16_58 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 58 k) = (-88279387616119) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 58
    fullFactorRow16 fullFactorRow58 full_factor_row16_query full_factor_row58_query).trans
    (by decide +kernel)

theorem full_entry_16_58 :
    IntegerResidualGenerated.K0.EntryIdentity 16 58 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 58
    (-637357154710120020) (-15542729699013) (-88279387616119)
    (full_gram_row16_query 58) (full_residual_row16_query 58)
    complete_dot_16_58 (by decide +kernel)

theorem complete_dot_16_59 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 59 k) = (-88279391214639) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 59
    fullFactorRow16 fullFactorRow59 full_factor_row16_query full_factor_row59_query).trans
    (by decide +kernel)

theorem full_entry_16_59 :
    IntegerResidualGenerated.K0.EntryIdentity 16 59 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 59
    (-637357154710120020) 10437767836947 (-88279391214639)
    (full_gram_row16_query 59) (full_residual_row16_query 59)
    complete_dot_16_59 (by decide +kernel)

theorem complete_dot_16_60 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 60 k) = (-88279388112890) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 60
    fullFactorRow16 fullFactorRow60 full_factor_row16_query full_factor_row60_query).trans
    (by decide +kernel)

theorem full_entry_16_60 :
    IntegerResidualGenerated.K0.EntryIdentity 16 60 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 60
    (-637357154710120020) (-11956155846030) (-88279388112890)
    (full_gram_row16_query 60) (full_residual_row16_query 60)
    complete_dot_16_60 (by decide +kernel)

theorem complete_dot_16_61 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 61 k) = (-88279386913536) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 61
    fullFactorRow16 fullFactorRow61 full_factor_row16_query full_factor_row61_query).trans
    (by decide +kernel)

theorem full_entry_16_61 :
    IntegerResidualGenerated.K0.EntryIdentity 16 61 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 61
    (-637357154710120020) (-20615219472672) (-88279386913536)
    (full_gram_row16_query 61) (full_residual_row16_query 61)
    complete_dot_16_61 (by decide +kernel)

theorem complete_dot_16_62 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 62 k) = (-88279388499333) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 62
    fullFactorRow16 fullFactorRow62 full_factor_row16_query full_factor_row62_query).trans
    (by decide +kernel)

theorem full_entry_16_62 :
    IntegerResidualGenerated.K0.EntryIdentity 16 62 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 62
    (-637357154710120020) (-9166125108591) (-88279388499333)
    (full_gram_row16_query 62) (full_residual_row16_query 62)
    complete_dot_16_62 (by decide +kernel)

theorem complete_dot_16_63 :
    (∑ k, IntegerResidualGenerated.K0.cnum 16 k * IntegerResidualGenerated.K0.cnum 63 k) = (-88279389475905) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 16 63
    fullFactorRow16 fullFactorRow63 full_factor_row16_query full_factor_row63_query).trans
    (by decide +kernel)

theorem full_entry_16_63 :
    IntegerResidualGenerated.K0.EntryIdentity 16 63 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 16 63
    (-637357154710120020) (-2115496950435) (-88279389475905)
    (full_gram_row16_query 63) (full_residual_row16_query 63)
    complete_dot_16_63 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
