/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row22Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row22Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_22_22
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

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
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row40
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row41
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row42
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row43
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row44
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row45
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_22_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 22 k) = 538254963230214 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 22
    fullFactorRow22 fullFactorRow22 full_factor_row22_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_22_22 :
    IntegerResidualGenerated.H0.EntryIdentity 22 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 22
    1033860157683250755 1917203923321243986 538254963230214
    (full_gram_row22_query 22) (full_residual_row22_query 22)
    complete_dot_22_22 (by decide +kernel)

theorem complete_dot_22_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 23 k) = 18031327334656 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 23
    fullFactorRow22 fullFactorRow23 full_factor_row22_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_22_23 :
    IntegerResidualGenerated.H0.EntryIdentity 22 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 23
    34569671460686817 (-7336643000856) 18031327334656
    (full_gram_row22_query 23) (full_residual_row22_query 23)
    complete_dot_22_23 (by decide +kernel)

theorem complete_dot_22_24 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 24 k) = 984649100222 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 24
    fullFactorRow22 fullFactorRow24 full_factor_row22_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_22_24 :
    IntegerResidualGenerated.H0.EntryIdentity 22 24 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 24
    1887770547152490 307557771378 984649100222
    (full_gram_row22_query 24) (full_residual_row22_query 24)
    complete_dot_22_24 (by decide +kernel)

theorem complete_dot_22_25 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 25 k) = 984649930678 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 25
    fullFactorRow22 fullFactorRow25 full_factor_row22_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_22_25 :
    IntegerResidualGenerated.H0.EntryIdentity 22 25 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 25
    1887770547152490 (-1284593302278) 984649930678
    (full_gram_row22_query 25) (full_residual_row22_query 25)
    complete_dot_22_25 (by decide +kernel)

theorem complete_dot_22_26 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 26 k) = 984649951401 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 26
    fullFactorRow22 fullFactorRow26 full_factor_row22_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_22_26 :
    IntegerResidualGenerated.H0.EntryIdentity 22 26 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 26
    1887770547152490 (-1324323458601) 984649951401
    (full_gram_row22_query 26) (full_residual_row22_query 26)
    complete_dot_22_26 (by decide +kernel)

theorem complete_dot_22_27 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 27 k) = 164242052971002 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 27
    fullFactorRow22 fullFactorRow27 full_factor_row22_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_22_27 :
    IntegerResidualGenerated.H0.EntryIdentity 22 27 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 27
    314885014005015168 (-14193042837402) 164242052971002
    (full_gram_row22_query 27) (full_residual_row22_query 27)
    complete_dot_22_27 (by decide +kernel)

theorem complete_dot_22_28 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 28 k) = 164242047431306 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 28
    fullFactorRow22 fullFactorRow28 full_factor_row22_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_22_28 :
    IntegerResidualGenerated.H0.EntryIdentity 22 28 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 28
    314885014005015168 (-3572332126506) 164242047431306
    (full_gram_row22_query 28) (full_residual_row22_query 28)
    complete_dot_22_28 (by decide +kernel)

theorem complete_dot_22_29 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 29 k) = 345935822631074 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 29
    fullFactorRow22 fullFactorRow29 full_factor_row22_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_22_29 :
    IntegerResidualGenerated.H0.EntryIdentity 22 29 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 29
    663228514322475860 9238358156126 345935822631074
    (full_gram_row22_query 29) (full_residual_row22_query 29)
    complete_dot_22_29 (by decide +kernel)

theorem complete_dot_22_30 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 30 k) = 18031327334656 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 30
    fullFactorRow22 fullFactorRow30 full_factor_row22_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_22_30 :
    IntegerResidualGenerated.H0.EntryIdentity 22 30 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 30
    34569671460686817 (-7336643000856) 18031327334656
    (full_gram_row22_query 30) (full_residual_row22_query 30)
    complete_dot_22_30 (by decide +kernel)

theorem complete_dot_22_31 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 31 k) = 984649100222 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 31
    fullFactorRow22 fullFactorRow31 full_factor_row22_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_22_31 :
    IntegerResidualGenerated.H0.EntryIdentity 22 31 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 31
    1887770547152490 307557771378 984649100222
    (full_gram_row22_query 31) (full_residual_row22_query 31)
    complete_dot_22_31 (by decide +kernel)

theorem complete_dot_22_32 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 32 k) = 984649930678 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 32
    fullFactorRow22 fullFactorRow32 full_factor_row22_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_22_32 :
    IntegerResidualGenerated.H0.EntryIdentity 22 32 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 32
    1887770547152490 (-1284593302278) 984649930678
    (full_gram_row22_query 32) (full_residual_row22_query 32)
    complete_dot_22_32 (by decide +kernel)

theorem complete_dot_22_33 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 33 k) = 984649951401 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 33
    fullFactorRow22 fullFactorRow33 full_factor_row22_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_22_33 :
    IntegerResidualGenerated.H0.EntryIdentity 22 33 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 33
    1887770547152490 (-1324323458601) 984649951401
    (full_gram_row22_query 33) (full_residual_row22_query 33)
    complete_dot_22_33 (by decide +kernel)

theorem complete_dot_22_34 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 34 k) = 164242052971002 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 34
    fullFactorRow22 fullFactorRow34 full_factor_row22_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_22_34 :
    IntegerResidualGenerated.H0.EntryIdentity 22 34 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 34
    314885014005015168 (-14193042837402) 164242052971002
    (full_gram_row22_query 34) (full_residual_row22_query 34)
    complete_dot_22_34 (by decide +kernel)

theorem complete_dot_22_35 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 35 k) = 164242047431306 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 35
    fullFactorRow22 fullFactorRow35 full_factor_row22_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_22_35 :
    IntegerResidualGenerated.H0.EntryIdentity 22 35 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 35
    314885014005015168 (-3572332126506) 164242047431306
    (full_gram_row22_query 35) (full_residual_row22_query 35)
    complete_dot_22_35 (by decide +kernel)

theorem complete_dot_22_36 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 36 k) = 345935822631074 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 36
    fullFactorRow22 fullFactorRow36 full_factor_row22_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_22_36 :
    IntegerResidualGenerated.H0.EntryIdentity 22 36 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 36
    663228514322475860 9238358156126 345935822631074
    (full_gram_row22_query 36) (full_residual_row22_query 36)
    complete_dot_22_36 (by decide +kernel)

theorem complete_dot_22_37 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 37 k) = (-94683526341172) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 37
    fullFactorRow22 fullFactorRow37 full_factor_row22_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_22_37 :
    IntegerResidualGenerated.H0.EntryIdentity 22 37 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 37
    (-181527332438635040) 18946186259572 (-94683526341172)
    (full_gram_row22_query 37) (full_residual_row22_query 37)
    complete_dot_22_37 (by decide +kernel)

theorem complete_dot_22_38 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 38 k) = (-78723911048998) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 38
    fullFactorRow22 fullFactorRow38 full_factor_row22_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_22_38 :
    IntegerResidualGenerated.H0.EntryIdentity 22 38 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 38
    (-150929568841545780) (-7854495765402) (-78723911048998)
    (full_gram_row22_query 38) (full_residual_row22_query 38)
    complete_dot_22_38 (by decide +kernel)

theorem complete_dot_22_39 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 39 k) = (-78723911638016) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 39
    fullFactorRow22 fullFactorRow39 full_factor_row22_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_22_39 :
    IntegerResidualGenerated.H0.EntryIdentity 22 39 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 39
    (-150929568841545780) (-6725229866784) (-78723911638016)
    (full_gram_row22_query 39) (full_residual_row22_query 39)
    complete_dot_22_39 (by decide +kernel)

theorem complete_dot_22_40 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 40 k) = (-78723913072173) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 40
    fullFactorRow22 fullFactorRow40 full_factor_row22_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_22_40 :
    IntegerResidualGenerated.H0.EntryIdentity 22 40 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 40
    (-150929568841545780) (-3975662632227) (-78723913072173)
    (full_gram_row22_query 40) (full_residual_row22_query 40)
    complete_dot_22_40 (by decide +kernel)

theorem complete_dot_22_41 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 41 k) = 984646188548 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 41
    fullFactorRow22 fullFactorRow41 full_factor_row22_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_22_41 :
    IntegerResidualGenerated.H0.EntryIdentity 22 41 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 41
    1887770547152490 5889822075852 984646188548
    (full_gram_row22_query 41) (full_residual_row22_query 41)
    complete_dot_22_41 (by decide +kernel)

theorem complete_dot_22_42 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 42 k) = 984646027744 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 42
    fullFactorRow22 fullFactorRow42 full_factor_row22_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_22_42 :
    IntegerResidualGenerated.H0.EntryIdentity 22 42 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 42
    1887770547152490 6198115665456 984646027744
    (full_gram_row22_query 42) (full_residual_row22_query 42)
    complete_dot_22_42 (by decide +kernel)

theorem complete_dot_22_43 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 43 k) = (-45535408066402) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 43
    fullFactorRow22 fullFactorRow43 full_factor_row22_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_22_43 :
    IntegerResidualGenerated.H0.EntryIdentity 22 43 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 43
    (-87300526805747190) 3074566790802 (-45535408066402)
    (full_gram_row22_query 43) (full_residual_row22_query 43)
    complete_dot_22_43 (by decide +kernel)

theorem complete_dot_22_44 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 44 k) = (-45535415074575) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 44
    fullFactorRow22 fullFactorRow44 full_factor_row22_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_22_44 :
    IntegerResidualGenerated.H0.EntryIdentity 22 44 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 44
    (-87300526805747190) 16510643074575 (-45535415074575)
    (full_gram_row22_query 44) (full_residual_row22_query 44)
    complete_dot_22_44 (by decide +kernel)

theorem complete_dot_22_45 :
    (∑ k, IntegerResidualGenerated.H0.cnum 22 k * IntegerResidualGenerated.H0.cnum 45 k) = 984645068151 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 22 45
    fullFactorRow22 fullFactorRow45 full_factor_row22_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_22_45 :
    IntegerResidualGenerated.H0.EntryIdentity 22 45 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 22 45
    1887770547152490 8037848324649 984645068151
    (full_gram_row22_query 45) (full_residual_row22_query 45)
    complete_dot_22_45 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_22_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 22 k) = 159745036456270 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 22
    fullFactorRow22 fullFactorRow22 full_factor_row22_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_22_22 :
    IntegerResidualGenerated.K0.EntryIdentity 22 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 22
    1160542665345899385 7219764254905558290 159745036456270
    (full_gram_row22_query 22) (full_residual_row22_query 22)
    complete_dot_22_22 (by decide +kernel)

theorem complete_dot_22_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 23 k) = (-65128777266433) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 23
    fullFactorRow22 fullFactorRow23 full_factor_row22_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_22_23 :
    IntegerResidualGenerated.K0.EntryIdentity 22 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 23
    (-470215009082123910) (-21450917130291) (-65128777266433)
    (full_gram_row22_query 23) (full_residual_row22_query 23)
    complete_dot_22_23 (by decide +kernel)

theorem complete_dot_22_24 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 24 k) = 23843236103569 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 24
    fullFactorRow22 fullFactorRow24 full_factor_row22_query full_factor_row24_query).trans
    (by decide +kernel)

theorem full_entry_22_24 :
    IntegerResidualGenerated.K0.EntryIdentity 22 24 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 24
    172142765725633560 13472460890163 23843236103569
    (full_gram_row22_query 24) (full_residual_row22_query 24)
    complete_dot_22_24 (by decide +kernel)

theorem complete_dot_22_25 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 25 k) = 23843239326182 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 25
    fullFactorRow22 fullFactorRow25 full_factor_row22_query full_factor_row25_query).trans
    (by decide +kernel)

theorem full_entry_22_25 :
    IntegerResidualGenerated.K0.EntryIdentity 22 25 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 25
    172142765725633560 (-9794073436686) 23843239326182
    (full_gram_row22_query 25) (full_residual_row22_query 25)
    complete_dot_22_25 (by decide +kernel)

theorem complete_dot_22_26 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 26 k) = 23843242898019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 26
    fullFactorRow22 fullFactorRow26 full_factor_row22_query full_factor_row26_query).trans
    (by decide +kernel)

theorem full_entry_22_26 :
    IntegerResidualGenerated.K0.EntryIdentity 22 26 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 26
    172142765725633560 (-35581925769687) 23843242898019
    (full_gram_row22_query 26) (full_residual_row22_query 26)
    complete_dot_22_26 (by decide +kernel)

theorem complete_dot_22_27 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 27 k) = 30028039728617 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 27
    fullFactorRow22 fullFactorRow27 full_factor_row22_query full_factor_row27_query).trans
    (by decide +kernel)

theorem full_entry_22_27 :
    IntegerResidualGenerated.K0.EntryIdentity 22 27 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 27
    216795638824744320 8349147976059 30028039728617
    (full_gram_row22_query 27) (full_residual_row22_query 27)
    complete_dot_22_27 (by decide +kernel)

theorem complete_dot_22_28 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 28 k) = 30028032744550 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 28
    fullFactorRow22 fullFactorRow28 full_factor_row22_query full_factor_row28_query).trans
    (by decide +kernel)

theorem full_entry_22_28 :
    IntegerResidualGenerated.K0.EntryIdentity 22 28 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 28
    216795638824744320 58772526332850 30028032744550
    (full_gram_row22_query 28) (full_residual_row22_query 28)
    complete_dot_22_28 (by decide +kernel)

theorem complete_dot_22_29 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 29 k) = 90385138137427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 29
    fullFactorRow22 fullFactorRow29 full_factor_row22_query full_factor_row29_query).trans
    (by decide +kernel)

theorem full_entry_22_29 :
    IntegerResidualGenerated.K0.EntryIdentity 22 29 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 29
    652560175251144105 (-4674721639071) 90385138137427
    (full_gram_row22_query 29) (full_residual_row22_query 29)
    complete_dot_22_29 (by decide +kernel)

theorem complete_dot_22_30 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 30 k) = (-65128777266433) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 30
    fullFactorRow22 fullFactorRow30 full_factor_row22_query full_factor_row30_query).trans
    (by decide +kernel)

theorem full_entry_22_30 :
    IntegerResidualGenerated.K0.EntryIdentity 22 30 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 30
    (-470215009082123910) (-21450917130291) (-65128777266433)
    (full_gram_row22_query 30) (full_residual_row22_query 30)
    complete_dot_22_30 (by decide +kernel)

theorem complete_dot_22_31 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 31 k) = 23843236103569 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 31
    fullFactorRow22 fullFactorRow31 full_factor_row22_query full_factor_row31_query).trans
    (by decide +kernel)

theorem full_entry_22_31 :
    IntegerResidualGenerated.K0.EntryIdentity 22 31 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 31
    172142765725633560 13472460890163 23843236103569
    (full_gram_row22_query 31) (full_residual_row22_query 31)
    complete_dot_22_31 (by decide +kernel)

theorem complete_dot_22_32 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 32 k) = 23843239326182 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 32
    fullFactorRow22 fullFactorRow32 full_factor_row22_query full_factor_row32_query).trans
    (by decide +kernel)

theorem full_entry_22_32 :
    IntegerResidualGenerated.K0.EntryIdentity 22 32 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 32
    172142765725633560 (-9794073436686) 23843239326182
    (full_gram_row22_query 32) (full_residual_row22_query 32)
    complete_dot_22_32 (by decide +kernel)

theorem complete_dot_22_33 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 33 k) = 23843242898019 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 33
    fullFactorRow22 fullFactorRow33 full_factor_row22_query full_factor_row33_query).trans
    (by decide +kernel)

theorem full_entry_22_33 :
    IntegerResidualGenerated.K0.EntryIdentity 22 33 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 33
    172142765725633560 (-35581925769687) 23843242898019
    (full_gram_row22_query 33) (full_residual_row22_query 33)
    complete_dot_22_33 (by decide +kernel)

theorem complete_dot_22_34 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 34 k) = 30028039728617 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 34
    fullFactorRow22 fullFactorRow34 full_factor_row22_query full_factor_row34_query).trans
    (by decide +kernel)

theorem full_entry_22_34 :
    IntegerResidualGenerated.K0.EntryIdentity 22 34 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 34
    216795638824744320 8349147976059 30028039728617
    (full_gram_row22_query 34) (full_residual_row22_query 34)
    complete_dot_22_34 (by decide +kernel)

theorem complete_dot_22_35 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 35 k) = 30028032744550 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 35
    fullFactorRow22 fullFactorRow35 full_factor_row22_query full_factor_row35_query).trans
    (by decide +kernel)

theorem full_entry_22_35 :
    IntegerResidualGenerated.K0.EntryIdentity 22 35 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 35
    216795638824744320 58772526332850 30028032744550
    (full_gram_row22_query 35) (full_residual_row22_query 35)
    complete_dot_22_35 (by decide +kernel)

theorem complete_dot_22_36 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 36 k) = 90385138137427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 36
    fullFactorRow22 fullFactorRow36 full_factor_row22_query full_factor_row36_query).trans
    (by decide +kernel)

theorem full_entry_22_36 :
    IntegerResidualGenerated.K0.EntryIdentity 22 36 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 36
    652560175251144105 (-4674721639071) 90385138137427
    (full_gram_row22_query 36) (full_residual_row22_query 36)
    complete_dot_22_36 (by decide +kernel)

theorem complete_dot_22_37 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 37 k) = (-88279387333494) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 37
    fullFactorRow22 fullFactorRow37 full_factor_row22_query full_factor_row37_query).trans
    (by decide +kernel)

theorem full_entry_22_37 :
    IntegerResidualGenerated.K0.EntryIdentity 22 37 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 37
    (-637357154710120020) (-17583218043138) (-88279387333494)
    (full_gram_row22_query 37) (full_residual_row22_query 37)
    complete_dot_22_37 (by decide +kernel)

theorem complete_dot_22_38 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 38 k) = 57589054332833 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 38
    fullFactorRow22 fullFactorRow38 full_factor_row22_query full_factor_row38_query).trans
    (by decide +kernel)

theorem full_entry_22_38 :
    IntegerResidualGenerated.K0.EntryIdentity 22 38 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 38
    415779953383582884 53815862177091 57589054332833
    (full_gram_row22_query 38) (full_residual_row22_query 38)
    complete_dot_22_38 (by decide +kernel)

theorem complete_dot_22_39 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 39 k) = 57589052499962 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 39
    fullFactorRow22 fullFactorRow39 full_factor_row22_query full_factor_row39_query).trans
    (by decide +kernel)

theorem full_entry_22_39 :
    IntegerResidualGenerated.K0.EntryIdentity 22 39 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 39
    415779953383582884 67048774735374 57589052499962
    (full_gram_row22_query 39) (full_residual_row22_query 39)
    complete_dot_22_39 (by decide +kernel)

theorem complete_dot_22_40 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 40 k) = 57589053849159 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 40
    fullFactorRow22 fullFactorRow40 full_factor_row22_query full_factor_row40_query).trans
    (by decide +kernel)

theorem full_entry_22_40 :
    IntegerResidualGenerated.K0.EntryIdentity 22 40 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 40
    415779953383582884 57307878663093 57589053849159
    (full_gram_row22_query 40) (full_residual_row22_query 40)
    complete_dot_22_40 (by decide +kernel)

theorem complete_dot_22_41 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 41 k) = 23843236324853 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 41
    fullFactorRow22 fullFactorRow41 full_factor_row22_query full_factor_row41_query).trans
    (by decide +kernel)

theorem full_entry_22_41 :
    IntegerResidualGenerated.K0.EntryIdentity 22 41 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 41
    172142765725633560 11874840641631 23843236324853
    (full_gram_row22_query 41) (full_residual_row22_query 41)
    complete_dot_22_41 (by decide +kernel)

theorem complete_dot_22_42 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 42 k) = 23843234447491 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 42
    fullFactorRow22 fullFactorRow42 full_factor_row22_query full_factor_row42_query).trans
    (by decide +kernel)

theorem full_entry_22_42 :
    IntegerResidualGenerated.K0.EntryIdentity 22 42 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 42
    172142765725633560 25428968120457 23843234447491
    (full_gram_row22_query 42) (full_residual_row22_query 42)
    complete_dot_22_42 (by decide +kernel)

theorem complete_dot_22_43 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 43 k) = 17551925989854 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 43
    fullFactorRow22 fullFactorRow43 full_factor_row22_query full_factor_row43_query).trans
    (by decide +kernel)

theorem full_entry_22_43 :
    IntegerResidualGenerated.K0.EntryIdentity 22 43 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 43
    126720950987036340 29627490156858 17551925989854
    (full_gram_row22_query 43) (full_residual_row22_query 43)
    complete_dot_22_43 (by decide +kernel)

theorem complete_dot_22_44 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 44 k) = 17551925724427 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 44
    fullFactorRow22 fullFactorRow44 full_factor_row22_query full_factor_row44_query).trans
    (by decide +kernel)

theorem full_entry_22_44 :
    IntegerResidualGenerated.K0.EntryIdentity 22 44 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 44
    126720950987036340 31543812844929 17551925724427
    (full_gram_row22_query 44) (full_residual_row22_query 44)
    complete_dot_22_44 (by decide +kernel)

theorem complete_dot_22_45 :
    (∑ k, IntegerResidualGenerated.K0.cnum 22 k * IntegerResidualGenerated.K0.cnum 45 k) = 23843232222242 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 22 45
    fullFactorRow22 fullFactorRow45 full_factor_row22_query full_factor_row45_query).trans
    (by decide +kernel)

theorem full_entry_22_45 :
    IntegerResidualGenerated.K0.EntryIdentity 22 45 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 22 45
    172142765725633560 41494760768934 23843232222242
    (full_gram_row22_query 45) (full_residual_row22_query 45)
    complete_dot_22_45 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
