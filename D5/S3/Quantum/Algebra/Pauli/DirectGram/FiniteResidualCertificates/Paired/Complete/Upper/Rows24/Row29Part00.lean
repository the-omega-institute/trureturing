/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row29Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows24/Row29Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_29_29
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row47
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row48
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row49
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row50
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row51
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row52
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row29
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_29_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 29 k) = 538254966814962 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 29
    fullFactorRow29 fullFactorRow29 full_factor_row29_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_29_29 :
    IntegerResidualGenerated.H0.EntryIdentity 29 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 29
    1033860157683250755 1917197050638793638 538254966814962
    (full_gram_row29_query 29) (full_residual_row29_query 29)
    complete_dot_29_29 (by decide +kernel)

theorem complete_dot_29_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031325451660 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 30
    fullFactorRow29 fullFactorRow30 full_factor_row29_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_29_30 :
    IntegerResidualGenerated.H0.EntryIdentity 29 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 30
    34569671460686817 (-3726561186660) 18031325451660
    (full_gram_row29_query 30) (full_residual_row29_query 30)
    complete_dot_29_30 (by decide +kernel)

theorem complete_dot_29_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 31 k) = 984655513865 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 31
    fullFactorRow29 fullFactorRow31 full_factor_row29_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_29_31 :
    IntegerResidualGenerated.H0.EntryIdentity 29 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 31
    1887770547152490 (-11988685001865) 984655513865
    (full_gram_row29_query 31) (full_residual_row29_query 31)
    complete_dot_29_31 (by decide +kernel)

theorem complete_dot_29_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 32 k) = 984658385015 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 32
    fullFactorRow29 fullFactorRow32 full_factor_row29_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_29_32 :
    IntegerResidualGenerated.H0.EntryIdentity 29 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 32
    1887770547152490 (-17493256653015) 984658385015
    (full_gram_row29_query 32) (full_residual_row29_query 32)
    complete_dot_29_32 (by decide +kernel)

theorem complete_dot_29_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 33 k) = 984653147735 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 33
    fullFactorRow29 fullFactorRow33 full_factor_row29_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_29_33 :
    IntegerResidualGenerated.H0.EntryIdentity 29 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 33
    1887770547152490 (-7452338199735) 984653147735
    (full_gram_row29_query 33) (full_residual_row29_query 33)
    complete_dot_29_33 (by decide +kernel)

theorem complete_dot_29_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 34 k) = 164242035240188 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 34
    fullFactorRow29 fullFactorRow34 full_factor_row29_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_29_34 :
    IntegerResidualGenerated.H0.EntryIdentity 29 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 34
    314885014005015168 19800491494212 164242035240188
    (full_gram_row29_query 34) (full_residual_row29_query 34)
    complete_dot_29_34 (by decide +kernel)

theorem complete_dot_29_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 35 k) = 164242037997196 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 35
    fullFactorRow29 fullFactorRow35 full_factor_row29_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_29_35 :
    IntegerResidualGenerated.H0.EntryIdentity 29 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 35
    314885014005015168 14514752999604 164242037997196
    (full_gram_row29_query 35) (full_residual_row29_query 35)
    complete_dot_29_35 (by decide +kernel)

theorem complete_dot_29_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 36 k) = 345935826081765 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 36
    fullFactorRow29 fullFactorRow36 full_factor_row29_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_29_36 :
    IntegerResidualGenerated.H0.EntryIdentity 29 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 36
    663228514322475860 2622689920235 345935826081765
    (full_gram_row29_query 36) (full_residual_row29_query 36)
    complete_dot_29_36 (by decide +kernel)

theorem complete_dot_29_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683526289285) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 37
    fullFactorRow29 fullFactorRow37 full_factor_row29_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_29_37 :
    IntegerResidualGenerated.H0.EntryIdentity 29 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 37
    (-181527332438635040) 18846708451285 (-94683526289285)
    (full_gram_row29_query 37) (full_residual_row29_query 37)
    complete_dot_29_37 (by decide +kernel)

theorem complete_dot_29_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723914100069) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 38
    fullFactorRow29 fullFactorRow38 full_factor_row29_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_29_38 :
    IntegerResidualGenerated.H0.EntryIdentity 29 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 38
    (-150929568841545780) (-2004979393131) (-78723914100069)
    (full_gram_row29_query 38) (full_residual_row29_query 38)
    complete_dot_29_38 (by decide +kernel)

theorem complete_dot_29_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723916364877) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 39
    fullFactorRow29 fullFactorRow39 full_factor_row29_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_29_39 :
    IntegerResidualGenerated.H0.EntryIdentity 29 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 39
    (-150929568841545780) 2337112769277 (-78723916364877)
    (full_gram_row29_query 39) (full_residual_row29_query 39)
    complete_dot_29_39 (by decide +kernel)

theorem complete_dot_29_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723913194915) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 40
    fullFactorRow29 fullFactorRow40 full_factor_row29_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_29_40 :
    IntegerResidualGenerated.H0.EntryIdentity 29 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 40
    (-150929568841545780) (-3740341547085) (-78723913194915)
    (full_gram_row29_query 40) (full_residual_row29_query 40)
    complete_dot_29_40 (by decide +kernel)

theorem complete_dot_29_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 41 k) = 984656652840 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 41
    fullFactorRow29 fullFactorRow41 full_factor_row29_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_29_41 :
    IntegerResidualGenerated.H0.EntryIdentity 29 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 41
    1887770547152490 (-14172329010840) 984656652840
    (full_gram_row29_query 41) (full_residual_row29_query 41)
    complete_dot_29_41 (by decide +kernel)

theorem complete_dot_29_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 42 k) = 984655033084 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 42
    fullFactorRow29 fullFactorRow42 full_factor_row29_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_29_42 :
    IntegerResidualGenerated.H0.EntryIdentity 29 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 42
    1887770547152490 (-11066931187884) 984655033084
    (full_gram_row29_query 42) (full_residual_row29_query 42)
    complete_dot_29_42 (by decide +kernel)

theorem complete_dot_29_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535406122238) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 43
    fullFactorRow29 fullFactorRow43 full_factor_row29_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_29_43 :
    IntegerResidualGenerated.H0.EntryIdentity 29 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 43
    (-87300526805747190) (-652786374162) (-45535406122238)
    (full_gram_row29_query 43) (full_residual_row29_query 43)
    complete_dot_29_43 (by decide +kernel)

theorem complete_dot_29_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 44 k) = 984645218253 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 44
    fullFactorRow29 fullFactorRow44 full_factor_row29_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_29_44 :
    IntegerResidualGenerated.H0.EntryIdentity 29 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 44
    1887770547152490 7750072620147 984645218253
    (full_gram_row29_query 44) (full_residual_row29_query 44)
    complete_dot_29_44 (by decide +kernel)

theorem complete_dot_29_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 45 k) = (-45535414099968) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 45
    fullFactorRow29 fullFactorRow45 full_factor_row29_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_29_45 :
    IntegerResidualGenerated.H0.EntryIdentity 29 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 45
    (-87300526805747190) 14642125559568 (-45535414099968)
    (full_gram_row29_query 45) (full_residual_row29_query 45)
    complete_dot_29_45 (by decide +kernel)

theorem complete_dot_29_46 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 46 k) = 984645563557 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 46
    fullFactorRow29 fullFactorRow46 full_factor_row29_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_29_46 :
    IntegerResidualGenerated.H0.EntryIdentity 29 46 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 46
    1887770547152490 7088055446043 984645563557
    (full_gram_row29_query 46) (full_residual_row29_query 46)
    complete_dot_29_46 (by decide +kernel)

theorem complete_dot_29_47 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 47 k) = (-94683526289285) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 47
    fullFactorRow29 fullFactorRow47 full_factor_row29_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_29_47 :
    IntegerResidualGenerated.H0.EntryIdentity 29 47 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 47
    (-181527332438635040) 18846708451285 (-94683526289285)
    (full_gram_row29_query 47) (full_residual_row29_query 47)
    complete_dot_29_47 (by decide +kernel)

theorem complete_dot_29_48 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 48 k) = (-78723914100069) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 48
    fullFactorRow29 fullFactorRow48 full_factor_row29_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_29_48 :
    IntegerResidualGenerated.H0.EntryIdentity 29 48 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 48
    (-150929568841545780) (-2004979393131) (-78723914100069)
    (full_gram_row29_query 48) (full_residual_row29_query 48)
    complete_dot_29_48 (by decide +kernel)

theorem complete_dot_29_49 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 49 k) = (-78723916364877) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 49
    fullFactorRow29 fullFactorRow49 full_factor_row29_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_29_49 :
    IntegerResidualGenerated.H0.EntryIdentity 29 49 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 49
    (-150929568841545780) 2337112769277 (-78723916364877)
    (full_gram_row29_query 49) (full_residual_row29_query 49)
    complete_dot_29_49 (by decide +kernel)

theorem complete_dot_29_50 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 50 k) = (-78723913194915) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 50
    fullFactorRow29 fullFactorRow50 full_factor_row29_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_29_50 :
    IntegerResidualGenerated.H0.EntryIdentity 29 50 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 50
    (-150929568841545780) (-3740341547085) (-78723913194915)
    (full_gram_row29_query 50) (full_residual_row29_query 50)
    complete_dot_29_50 (by decide +kernel)

theorem complete_dot_29_51 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 51 k) = 984656652840 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 51
    fullFactorRow29 fullFactorRow51 full_factor_row29_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_29_51 :
    IntegerResidualGenerated.H0.EntryIdentity 29 51 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 51
    1887770547152490 (-14172329010840) 984656652840
    (full_gram_row29_query 51) (full_residual_row29_query 51)
    complete_dot_29_51 (by decide +kernel)

theorem complete_dot_29_52 :
    (∑ k, IntegerResidualGenerated.H0.cnum 29 k * IntegerResidualGenerated.H0.cnum 52 k) = 984655033084 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 29 52
    fullFactorRow29 fullFactorRow52 full_factor_row29_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_29_52 :
    IntegerResidualGenerated.H0.EntryIdentity 29 52 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 29 52
    1887770547152490 (-11066931187884) 984655033084
    (full_gram_row29_query 52) (full_residual_row29_query 52)
    complete_dot_29_52 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_29_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 29 k) = 159745031210346 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 29
    fullFactorRow29 fullFactorRow29 full_factor_row29_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_29_29 :
    IntegerResidualGenerated.K0.EntryIdentity 29 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 29
    1160542665345899385 7219802129286013542 159745031210346
    (full_gram_row29_query 29) (full_residual_row29_query 29)
    complete_dot_29_29 (by decide +kernel)

theorem complete_dot_29_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128777631578) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 30
    fullFactorRow29 fullFactorRow30 full_factor_row29_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_29_30 :
    IntegerResidualGenerated.K0.EntryIdentity 29 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 30
    (-470215009082123910) (-18814653118206) (-65128777631578)
    (full_gram_row29_query 30) (full_residual_row29_query 30)
    complete_dot_29_30 (by decide +kernel)

theorem complete_dot_29_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843230003914 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 31
    fullFactorRow29 fullFactorRow31 full_factor_row29_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_29_31 :
    IntegerResidualGenerated.K0.EntryIdentity 29 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 31
    172142765725633560 57510585368478 23843230003914
    (full_gram_row29_query 31) (full_residual_row29_query 31)
    complete_dot_29_31 (by decide +kernel)

theorem complete_dot_29_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843229715124 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 32
    fullFactorRow29 fullFactorRow32 full_factor_row29_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_29_32 :
    IntegerResidualGenerated.K0.EntryIdentity 29 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 32
    172142765725633560 59595583613148 23843229715124
    (full_gram_row29_query 32) (full_residual_row29_query 32)
    complete_dot_29_32 (by decide +kernel)

theorem complete_dot_29_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843232903829 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 33
    fullFactorRow29 fullFactorRow33 full_factor_row29_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_29_33 :
    IntegerResidualGenerated.K0.EntryIdentity 29 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 33
    172142765725633560 36573857349183 23843232903829
    (full_gram_row29_query 33) (full_residual_row29_query 33)
    complete_dot_29_33 (by decide +kernel)

theorem complete_dot_29_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 34 k) = 30028042458733 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 34
    fullFactorRow29 fullFactorRow34 full_factor_row29_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_29_34 :
    IntegerResidualGenerated.K0.EntryIdentity 29 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 34
    216795638824744320 (-11361669807609) 30028042458733
    (full_gram_row29_query 34) (full_residual_row29_query 34)
    complete_dot_29_34 (by decide +kernel)

theorem complete_dot_29_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 35 k) = 30028035350274 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 35
    fullFactorRow29 fullFactorRow35 full_factor_row29_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_29_35 :
    IntegerResidualGenerated.K0.EntryIdentity 29 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 35
    216795638824744320 39959790552198 30028035350274
    (full_gram_row29_query 35) (full_residual_row29_query 35)
    complete_dot_29_35 (by decide +kernel)

theorem complete_dot_29_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 36 k) = 90385134681747 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 36
    fullFactorRow29 fullFactorRow36 full_factor_row29_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_29_36 :
    IntegerResidualGenerated.K0.EntryIdentity 29 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 36
    652560175251144105 20274503521569 90385134681747
    (full_gram_row29_query 36) (full_residual_row29_query 36)
    complete_dot_29_36 (by decide +kernel)

theorem complete_dot_29_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279389051313) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 37
    fullFactorRow29 fullFactorRow37 full_factor_row29_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_29_37 :
    IntegerResidualGenerated.K0.EntryIdentity 29 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 37
    (-637357154710120020) (-5180954808051) (-88279389051313)
    (full_gram_row29_query 37) (full_residual_row29_query 37)
    complete_dot_29_37 (by decide +kernel)

theorem complete_dot_29_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589063509127 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 38
    fullFactorRow29 fullFactorRow38 full_factor_row29_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_29_38 :
    IntegerResidualGenerated.K0.EntryIdentity 29 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 38
    415779953383582884 (-12434897484171) 57589063509127
    (full_gram_row29_query 38) (full_residual_row29_query 38)
    complete_dot_29_38 (by decide +kernel)

theorem complete_dot_29_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589059620959 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 39
    fullFactorRow29 fullFactorRow39 full_factor_row29_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_29_39 :
    IntegerResidualGenerated.K0.EntryIdentity 29 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 39
    415779953383582884 15636792861693 57589059620959
    (full_gram_row29_query 39) (full_residual_row29_query 39)
    complete_dot_29_39 (by decide +kernel)

theorem complete_dot_29_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589061827107 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 40
    fullFactorRow29 fullFactorRow40 full_factor_row29_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_29_40 :
    IntegerResidualGenerated.K0.EntryIdentity 29 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 40
    415779953383582884 (-291094902711) 57589061827107
    (full_gram_row29_query 40) (full_residual_row29_query 40)
    complete_dot_29_40 (by decide +kernel)

theorem complete_dot_29_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843237828634 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 41
    fullFactorRow29 fullFactorRow41 full_factor_row29_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_29_41 :
    IntegerResidualGenerated.K0.EntryIdentity 29 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 41
    172142765725633560 1017883179918 23843237828634
    (full_gram_row29_query 41) (full_residual_row29_query 41)
    complete_dot_29_41 (by decide +kernel)

theorem complete_dot_29_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843232640621 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 42
    fullFactorRow29 fullFactorRow42 full_factor_row29_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_29_42 :
    IntegerResidualGenerated.K0.EntryIdentity 29 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 42
    172142765725633560 38474159360967 23843232640621
    (full_gram_row29_query 42) (full_residual_row29_query 42)
    complete_dot_29_42 (by decide +kernel)

theorem complete_dot_29_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 43 k) = 17551930461836 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 43
    fullFactorRow29 fullFactorRow43 full_factor_row29_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_29_43 :
    IntegerResidualGenerated.K0.EntryIdentity 29 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 43
    126720950987036340 (-2659204743228) 17551930461836
    (full_gram_row29_query 43) (full_residual_row29_query 43)
    complete_dot_29_43 (by decide +kernel)

theorem complete_dot_29_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 44 k) = 23843239961354 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 44
    fullFactorRow29 fullFactorRow44 full_factor_row29_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_29_44 :
    IntegerResidualGenerated.K0.EntryIdentity 29 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 44
    172142765725633560 (-14379871092642) 23843239961354
    (full_gram_row29_query 44) (full_residual_row29_query 44)
    complete_dot_29_44 (by decide +kernel)

theorem complete_dot_29_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 45 k) = 17551923182753 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 45
    fullFactorRow29 fullFactorRow45 full_factor_row29_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_29_45 :
    IntegerResidualGenerated.K0.EntryIdentity 29 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 45
    126720950987036340 49894122164931 17551923182753
    (full_gram_row29_query 45) (full_residual_row29_query 45)
    complete_dot_29_45 (by decide +kernel)

theorem complete_dot_29_46 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 46 k) = 23843239241933 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 46
    fullFactorRow29 fullFactorRow46 full_factor_row29_query full_factor_row46_query).trans
    (by decide +kernel)

theorem full_entry_29_46 :
    IntegerResidualGenerated.K0.EntryIdentity 29 46 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 46
    172142765725633560 (-9185814781209) 23843239241933
    (full_gram_row29_query 46) (full_residual_row29_query 46)
    complete_dot_29_46 (by decide +kernel)

theorem complete_dot_29_47 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 47 k) = (-88279389051313) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 47
    fullFactorRow29 fullFactorRow47 full_factor_row29_query full_factor_row47_query).trans
    (by decide +kernel)

theorem full_entry_29_47 :
    IntegerResidualGenerated.K0.EntryIdentity 29 47 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 47
    (-637357154710120020) (-5180954808051) (-88279389051313)
    (full_gram_row29_query 47) (full_residual_row29_query 47)
    complete_dot_29_47 (by decide +kernel)

theorem complete_dot_29_48 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 48 k) = 57589063509127 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 48
    fullFactorRow29 fullFactorRow48 full_factor_row29_query full_factor_row48_query).trans
    (by decide +kernel)

theorem full_entry_29_48 :
    IntegerResidualGenerated.K0.EntryIdentity 29 48 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 48
    415779953383582884 (-12434897484171) 57589063509127
    (full_gram_row29_query 48) (full_residual_row29_query 48)
    complete_dot_29_48 (by decide +kernel)

theorem complete_dot_29_49 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 49 k) = 57589059620959 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 49
    fullFactorRow29 fullFactorRow49 full_factor_row29_query full_factor_row49_query).trans
    (by decide +kernel)

theorem full_entry_29_49 :
    IntegerResidualGenerated.K0.EntryIdentity 29 49 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 49
    415779953383582884 15636792861693 57589059620959
    (full_gram_row29_query 49) (full_residual_row29_query 49)
    complete_dot_29_49 (by decide +kernel)

theorem complete_dot_29_50 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 50 k) = 57589061827107 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 50
    fullFactorRow29 fullFactorRow50 full_factor_row29_query full_factor_row50_query).trans
    (by decide +kernel)

theorem full_entry_29_50 :
    IntegerResidualGenerated.K0.EntryIdentity 29 50 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 50
    415779953383582884 (-291094902711) 57589061827107
    (full_gram_row29_query 50) (full_residual_row29_query 50)
    complete_dot_29_50 (by decide +kernel)

theorem complete_dot_29_51 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 51 k) = 23843237828634 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 51
    fullFactorRow29 fullFactorRow51 full_factor_row29_query full_factor_row51_query).trans
    (by decide +kernel)

theorem full_entry_29_51 :
    IntegerResidualGenerated.K0.EntryIdentity 29 51 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 51
    172142765725633560 1017883179918 23843237828634
    (full_gram_row29_query 51) (full_residual_row29_query 51)
    complete_dot_29_51 (by decide +kernel)

theorem complete_dot_29_52 :
    (∑ k, IntegerResidualGenerated.K0.cnum 29 k * IntegerResidualGenerated.K0.cnum 52 k) = 23843232640621 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 29 52
    fullFactorRow29 fullFactorRow52 full_factor_row29_query full_factor_row52_query).trans
    (by decide +kernel)

theorem full_entry_29_52 :
    IntegerResidualGenerated.K0.EntryIdentity 29 52 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 29 52
    172142765725633560 38474159360967 23843232640621
    (full_gram_row29_query 52) (full_residual_row29_query 52)
    complete_dot_29_52 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
