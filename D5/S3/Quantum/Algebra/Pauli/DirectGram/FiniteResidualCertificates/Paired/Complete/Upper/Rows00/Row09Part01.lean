/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row09Part01
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row09Part01.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_09_33
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row09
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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row55
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row56
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_09_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 33 k) = 984651402316 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 33
    fullFactorRow09 fullFactorRow33 full_factor_row09_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_09_33 :
    IntegerResidualGenerated.H0.EntryIdentity 9 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 33
    1887770547152490 (-4106019147516) 984651402316
    (full_gram_row09_query 33) (full_residual_row09_query 33)
    complete_dot_09_33 (by decide +kernel)

theorem complete_dot_09_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 34 k) = 984666795035 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 34
    fullFactorRow09 fullFactorRow34 full_factor_row09_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_09_34 :
    IntegerResidualGenerated.H0.EntryIdentity 9 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 34
    1887770547152490 (-33616955407035) 984666795035
    (full_gram_row09_query 34) (full_residual_row09_query 34)
    complete_dot_09_34 (by decide +kernel)

theorem complete_dot_09_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 35 k) = (-45535404577556) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 35
    fullFactorRow09 fullFactorRow35 full_factor_row09_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_09_35 :
    IntegerResidualGenerated.H0.EntryIdentity 9 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 35
    (-87300526805747190) (-3614252249244) (-45535404577556)
    (full_gram_row09_query 35) (full_residual_row09_query 35)
    complete_dot_09_35 (by decide +kernel)

theorem complete_dot_09_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 36 k) = 984638978980 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 36
    fullFactorRow09 fullFactorRow36 full_factor_row09_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_09_36 :
    IntegerResidualGenerated.H0.EntryIdentity 9 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 36
    1887770547152490 19712013055020 984638978980
    (full_gram_row09_query 36) (full_residual_row09_query 36)
    complete_dot_09_36 (by decide +kernel)

theorem complete_dot_09_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683516320589) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 37
    fullFactorRow09 fullFactorRow37 full_factor_row09_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_09_37 :
    IntegerResidualGenerated.H0.EntryIdentity 9 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 37
    (-181527332438635040) (-265285488611) (-94683516320589)
    (full_gram_row09_query 37) (full_residual_row09_query 37)
    complete_dot_09_37 (by decide +kernel)

theorem complete_dot_09_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 38 k) = (-45535405602166) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 38
    fullFactorRow09 fullFactorRow38 full_factor_row09_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_09_38 :
    IntegerResidualGenerated.H0.EntryIdentity 9 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 38
    (-87300526805747190) (-1649868932634) (-45535405602166)
    (full_gram_row09_query 38) (full_residual_row09_query 38)
    complete_dot_09_38 (by decide +kernel)

theorem complete_dot_09_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 39 k) = 984646507980 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 39
    fullFactorRow09 fullFactorRow39 full_factor_row09_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_09_39 :
    IntegerResidualGenerated.H0.EntryIdentity 9 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 39
    1887770547152490 5277406726020 984646507980
    (full_gram_row09_query 39) (full_residual_row09_query 39)
    complete_dot_09_39 (by decide +kernel)

theorem complete_dot_09_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 40 k) = 984651402316 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 40
    fullFactorRow09 fullFactorRow40 full_factor_row09_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_09_40 :
    IntegerResidualGenerated.H0.EntryIdentity 9 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 40
    1887770547152490 (-4106019147516) 984651402316
    (full_gram_row09_query 40) (full_residual_row09_query 40)
    complete_dot_09_40 (by decide +kernel)

theorem complete_dot_09_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 41 k) = 984666795035 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 41
    fullFactorRow09 fullFactorRow41 full_factor_row09_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_09_41 :
    IntegerResidualGenerated.H0.EntryIdentity 9 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 41
    1887770547152490 (-33616955407035) 984666795035
    (full_gram_row09_query 41) (full_residual_row09_query 41)
    complete_dot_09_41 (by decide +kernel)

theorem complete_dot_09_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 42 k) = (-45535404577556) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 42
    fullFactorRow09 fullFactorRow42 full_factor_row09_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_09_42 :
    IntegerResidualGenerated.H0.EntryIdentity 9 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 42
    (-87300526805747190) (-3614252249244) (-45535404577556)
    (full_gram_row09_query 42) (full_residual_row09_query 42)
    complete_dot_09_42 (by decide +kernel)

theorem complete_dot_09_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 43 k) = 984638978980 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 43
    fullFactorRow09 fullFactorRow43 full_factor_row09_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_09_43 :
    IntegerResidualGenerated.H0.EntryIdentity 9 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 43
    1887770547152490 19712013055020 984638978980
    (full_gram_row09_query 43) (full_residual_row09_query 43)
    complete_dot_09_43 (by decide +kernel)

theorem complete_dot_09_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 44 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 44
    fullFactorRow09 fullFactorRow44 full_factor_row09_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_09_44 :
    IntegerResidualGenerated.H0.EntryIdentity 9 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 44
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 44) (full_residual_row09_query 44)
    complete_dot_09_44 (by decide +kernel)

theorem complete_dot_09_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 45 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 45
    fullFactorRow09 fullFactorRow45 full_factor_row09_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_09_45 :
    IntegerResidualGenerated.H0.EntryIdentity 9 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 45
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 45) (full_residual_row09_query 45)
    complete_dot_09_45 (by decide +kernel)

theorem complete_dot_09_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 46 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 46
    fullFactorRow09 fullFactorRow46 full_factor_row09_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_09_46 :
    IntegerResidualGenerated.H0.EntryIdentity 9 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 46
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 46) (full_residual_row09_query 46)
    complete_dot_09_46 (by decide +kernel)

theorem complete_dot_09_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683516320589) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 47
    fullFactorRow09 fullFactorRow47 full_factor_row09_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_09_47 :
    IntegerResidualGenerated.H0.EntryIdentity 9 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 47
    (-181527332438635040) (-265285488611) (-94683516320589)
    (full_gram_row09_query 47) (full_residual_row09_query 47)
    complete_dot_09_47 (by decide +kernel)

theorem complete_dot_09_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 48 k) = (-45535405602166) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 48
    fullFactorRow09 fullFactorRow48 full_factor_row09_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_09_48 :
    IntegerResidualGenerated.H0.EntryIdentity 9 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 48
    (-87300526805747190) (-1649868932634) (-45535405602166)
    (full_gram_row09_query 48) (full_residual_row09_query 48)
    complete_dot_09_48 (by decide +kernel)

theorem complete_dot_09_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 49 k) = 984646507980 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 49
    fullFactorRow09 fullFactorRow49 full_factor_row09_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_09_49 :
    IntegerResidualGenerated.H0.EntryIdentity 9 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 49
    1887770547152490 5277406726020 984646507980
    (full_gram_row09_query 49) (full_residual_row09_query 49)
    complete_dot_09_49 (by decide +kernel)

theorem complete_dot_09_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 50 k) = 984651402316 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 50
    fullFactorRow09 fullFactorRow50 full_factor_row09_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_09_50 :
    IntegerResidualGenerated.H0.EntryIdentity 9 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 50
    1887770547152490 (-4106019147516) 984651402316
    (full_gram_row09_query 50) (full_residual_row09_query 50)
    complete_dot_09_50 (by decide +kernel)

theorem complete_dot_09_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 51 k) = 984666795035 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 51
    fullFactorRow09 fullFactorRow51 full_factor_row09_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_09_51 :
    IntegerResidualGenerated.H0.EntryIdentity 9 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 51
    1887770547152490 (-33616955407035) 984666795035
    (full_gram_row09_query 51) (full_residual_row09_query 51)
    complete_dot_09_51 (by decide +kernel)

theorem complete_dot_09_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 52 k) = (-45535404577556) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 52
    fullFactorRow09 fullFactorRow52 full_factor_row09_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_09_52 :
    IntegerResidualGenerated.H0.EntryIdentity 9 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 52
    (-87300526805747190) (-3614252249244) (-45535404577556)
    (full_gram_row09_query 52) (full_residual_row09_query 52)
    complete_dot_09_52 (by decide +kernel)

theorem complete_dot_09_53 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 53 k) = 984638978980 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 53
    fullFactorRow09 fullFactorRow53 full_factor_row09_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_09_53 :
    IntegerResidualGenerated.H0.EntryIdentity 9 53 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 53
    1887770547152490 19712013055020 984638978980
    (full_gram_row09_query 53) (full_residual_row09_query 53)
    complete_dot_09_53 (by decide +kernel)

theorem complete_dot_09_54 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 54 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 54
    fullFactorRow09 fullFactorRow54 full_factor_row09_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_09_54 :
    IntegerResidualGenerated.H0.EntryIdentity 9 54 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 54
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 54) (full_residual_row09_query 54)
    complete_dot_09_54 (by decide +kernel)

theorem complete_dot_09_55 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 55 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 55
    fullFactorRow09 fullFactorRow55 full_factor_row09_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_09_55 :
    IntegerResidualGenerated.H0.EntryIdentity 9 55 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 55
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 55) (full_residual_row09_query 55)
    complete_dot_09_55 (by decide +kernel)

theorem complete_dot_09_56 :
    (∑ k, IntegerResidualGenerated.H0.cnum 9 k * IntegerResidualGenerated.H0.cnum 56 k) = (-78723916374458) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 9 56
    fullFactorRow09 fullFactorRow56 full_factor_row09_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_09_56 :
    IntegerResidualGenerated.H0.EntryIdentity 9 56 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 9 56
    (-150929568841545780) 2355481472058 (-78723916374458)
    (full_gram_row09_query 56) (full_residual_row09_query 56)
    complete_dot_09_56 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_09_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843235300020 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 33
    fullFactorRow09 fullFactorRow33 full_factor_row09_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_09_33 :
    IntegerResidualGenerated.K0.EntryIdentity 9 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 33
    172142765725633560 19273902264540 23843235300020
    (full_gram_row09_query 33) (full_residual_row09_query 33)
    complete_dot_09_33 (by decide +kernel)

theorem complete_dot_09_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 34 k) = 23843234896892 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 34
    fullFactorRow09 fullFactorRow34 full_factor_row09_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_09_34 :
    IntegerResidualGenerated.K0.EntryIdentity 9 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 34
    172142765725633560 22184394914484 23843234896892
    (full_gram_row09_query 34) (full_residual_row09_query 34)
    complete_dot_09_34 (by decide +kernel)

theorem complete_dot_09_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 35 k) = 17551929250799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 35
    fullFactorRow09 fullFactorRow35 full_factor_row09_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_09_35 :
    IntegerResidualGenerated.K0.EntryIdentity 9 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 35
    126720950987036340 6084207491373 17551929250799
    (full_gram_row09_query 35) (full_residual_row09_query 35)
    complete_dot_09_35 (by decide +kernel)

theorem complete_dot_09_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 36 k) = 23843240495011 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 36
    fullFactorRow09 fullFactorRow36 full_factor_row09_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_09_36 :
    IntegerResidualGenerated.K0.EntryIdentity 9 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 36
    172142765725633560 (-18232753492503) 23843240495011
    (full_gram_row09_query 36) (full_residual_row09_query 36)
    complete_dot_09_36 (by decide +kernel)

theorem complete_dot_09_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279391730583) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 37
    fullFactorRow09 fullFactorRow37 full_factor_row09_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_09_37 :
    IntegerResidualGenerated.K0.EntryIdentity 9 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 37
    (-637357154710120020) 14162766397659 (-88279391730583)
    (full_gram_row09_query 37) (full_residual_row09_query 37)
    complete_dot_09_37 (by decide +kernel)

theorem complete_dot_09_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 38 k) = 17551925123439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 38
    fullFactorRow09 fullFactorRow38 full_factor_row09_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_09_38 :
    IntegerResidualGenerated.K0.EntryIdentity 9 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 38
    126720950987036340 35882809780653 17551925123439
    (full_gram_row09_query 38) (full_residual_row09_query 38)
    complete_dot_09_38 (by decide +kernel)

theorem complete_dot_09_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 39 k) = 23843239586302 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 39
    fullFactorRow09 fullFactorRow39 full_factor_row09_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_09_39 :
    IntegerResidualGenerated.K0.EntryIdentity 9 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 39
    172142765725633560 (-11672080789446) 23843239586302
    (full_gram_row09_query 39) (full_residual_row09_query 39)
    complete_dot_09_39 (by decide +kernel)

theorem complete_dot_09_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 40 k) = 23843235300020 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 40
    fullFactorRow09 fullFactorRow40 full_factor_row09_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_09_40 :
    IntegerResidualGenerated.K0.EntryIdentity 9 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 40
    172142765725633560 19273902264540 23843235300020
    (full_gram_row09_query 40) (full_residual_row09_query 40)
    complete_dot_09_40 (by decide +kernel)

theorem complete_dot_09_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843234896892 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 41
    fullFactorRow09 fullFactorRow41 full_factor_row09_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_09_41 :
    IntegerResidualGenerated.K0.EntryIdentity 9 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 41
    172142765725633560 22184394914484 23843234896892
    (full_gram_row09_query 41) (full_residual_row09_query 41)
    complete_dot_09_41 (by decide +kernel)

theorem complete_dot_09_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 42 k) = 17551929250799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 42
    fullFactorRow09 fullFactorRow42 full_factor_row09_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_09_42 :
    IntegerResidualGenerated.K0.EntryIdentity 9 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 42
    126720950987036340 6084207491373 17551929250799
    (full_gram_row09_query 42) (full_residual_row09_query 42)
    complete_dot_09_42 (by decide +kernel)

theorem complete_dot_09_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 43 k) = 23843240495011 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 43
    fullFactorRow09 fullFactorRow43 full_factor_row09_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_09_43 :
    IntegerResidualGenerated.K0.EntryIdentity 9 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 43
    172142765725633560 (-18232753492503) 23843240495011
    (full_gram_row09_query 43) (full_residual_row09_query 43)
    complete_dot_09_43 (by decide +kernel)

theorem complete_dot_09_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 44 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 44
    fullFactorRow09 fullFactorRow44 full_factor_row09_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_09_44 :
    IntegerResidualGenerated.K0.EntryIdentity 9 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 44
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 44) (full_residual_row09_query 44)
    complete_dot_09_44 (by decide +kernel)

theorem complete_dot_09_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 45 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 45
    fullFactorRow09 fullFactorRow45 full_factor_row09_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_09_45 :
    IntegerResidualGenerated.K0.EntryIdentity 9 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 45
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 45) (full_residual_row09_query 45)
    complete_dot_09_45 (by decide +kernel)

theorem complete_dot_09_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 46 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 46
    fullFactorRow09 fullFactorRow46 full_factor_row09_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_09_46 :
    IntegerResidualGenerated.K0.EntryIdentity 9 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 46
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 46) (full_residual_row09_query 46)
    complete_dot_09_46 (by decide +kernel)

theorem complete_dot_09_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279391730583) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 47
    fullFactorRow09 fullFactorRow47 full_factor_row09_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_09_47 :
    IntegerResidualGenerated.K0.EntryIdentity 9 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 47
    (-637357154710120020) 14162766397659 (-88279391730583)
    (full_gram_row09_query 47) (full_residual_row09_query 47)
    complete_dot_09_47 (by decide +kernel)

theorem complete_dot_09_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 48 k) = 17551925123439 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 48
    fullFactorRow09 fullFactorRow48 full_factor_row09_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_09_48 :
    IntegerResidualGenerated.K0.EntryIdentity 9 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 48
    126720950987036340 35882809780653 17551925123439
    (full_gram_row09_query 48) (full_residual_row09_query 48)
    complete_dot_09_48 (by decide +kernel)

theorem complete_dot_09_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 49 k) = 23843239586302 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 49
    fullFactorRow09 fullFactorRow49 full_factor_row09_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_09_49 :
    IntegerResidualGenerated.K0.EntryIdentity 9 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 49
    172142765725633560 (-11672080789446) 23843239586302
    (full_gram_row09_query 49) (full_residual_row09_query 49)
    complete_dot_09_49 (by decide +kernel)

theorem complete_dot_09_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 50 k) = 23843235300020 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 50
    fullFactorRow09 fullFactorRow50 full_factor_row09_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_09_50 :
    IntegerResidualGenerated.K0.EntryIdentity 9 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 50
    172142765725633560 19273902264540 23843235300020
    (full_gram_row09_query 50) (full_residual_row09_query 50)
    complete_dot_09_50 (by decide +kernel)

theorem complete_dot_09_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843234896892 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 51
    fullFactorRow09 fullFactorRow51 full_factor_row09_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_09_51 :
    IntegerResidualGenerated.K0.EntryIdentity 9 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 51
    172142765725633560 22184394914484 23843234896892
    (full_gram_row09_query 51) (full_residual_row09_query 51)
    complete_dot_09_51 (by decide +kernel)

theorem complete_dot_09_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 52 k) = 17551929250799 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 52
    fullFactorRow09 fullFactorRow52 full_factor_row09_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_09_52 :
    IntegerResidualGenerated.K0.EntryIdentity 9 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 52
    126720950987036340 6084207491373 17551929250799
    (full_gram_row09_query 52) (full_residual_row09_query 52)
    complete_dot_09_52 (by decide +kernel)

theorem complete_dot_09_53 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 53 k) = 23843240495011 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 53
    fullFactorRow09 fullFactorRow53 full_factor_row09_query full_factor_row53_query).trans
    (by decide +kernel)

theorem full_entry_09_53 :
    IntegerResidualGenerated.K0.EntryIdentity 9 53 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 53
    172142765725633560 (-18232753492503) 23843240495011
    (full_gram_row09_query 53) (full_residual_row09_query 53)
    complete_dot_09_53 (by decide +kernel)

theorem complete_dot_09_54 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 54 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 54
    fullFactorRow09 fullFactorRow54 full_factor_row09_query full_factor_row54_query).trans
    (by decide +kernel)

theorem full_entry_09_54 :
    IntegerResidualGenerated.K0.EntryIdentity 9 54 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 54
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 54) (full_residual_row09_query 54)
    complete_dot_09_54 (by decide +kernel)

theorem complete_dot_09_55 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 55 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 55
    fullFactorRow09 fullFactorRow55 full_factor_row09_query full_factor_row55_query).trans
    (by decide +kernel)

theorem full_entry_09_55 :
    IntegerResidualGenerated.K0.EntryIdentity 9 55 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 55
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 55) (full_residual_row09_query 55)
    complete_dot_09_55 (by decide +kernel)

theorem complete_dot_09_56 :
    (∑ k, IntegerResidualGenerated.K0.cnum 9 k * IntegerResidualGenerated.K0.cnum 56 k) = 57589058449532 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 9 56
    fullFactorRow09 fullFactorRow56 full_factor_row09_query full_factor_row56_query).trans
    (by decide +kernel)

theorem full_entry_09_56 :
    IntegerResidualGenerated.K0.EntryIdentity 9 56 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 9 56
    415779953383582884 24094229887764 57589058449532
    (full_gram_row09_query 56) (full_residual_row09_query 56)
    complete_dot_09_56 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
