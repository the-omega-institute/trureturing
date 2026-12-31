/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row00Part00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Upper/Rows00/Row00Part00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_dot_00_00
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Factor.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row01
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row02
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row03
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row04
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row05
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row06
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row07
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row08
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row09
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row10
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row11
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row12
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row13
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row14
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row15
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row16
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row17
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row18
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row19
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row20
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row21
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row22
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Factor.Row23
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Gram.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.Paired.Complete.Queries.Residual.Row00
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Pilot
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Factor.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_dot_00_00 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 0 k) = 367179369705625 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 0
    fullFactorRow00 fullFactorRow00 (complete_factor_query 0) (complete_factor_query 0)).trans
    (by decide +kernel)

theorem full_entry_00_00 :
    IntegerResidualGenerated.H0.EntryIdentity 0 0 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 0
    705873821133973635 1917166354979679375 367179369705625
    (full_gram_row00_query 0) (full_residual_row00_query 0)
    complete_dot_00_00 (by decide +kernel)

theorem complete_dot_00_01 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 1 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 1
    fullFactorRow00 fullFactorRow01 full_factor_row00_query full_factor_row01_query).trans
    (by decide +kernel)

theorem full_entry_00_01 :
    IntegerResidualGenerated.H0.EntryIdentity 0 1 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 1
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 1) (full_residual_row00_query 1)
    complete_dot_00_01 (by decide +kernel)

theorem complete_dot_00_02 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 2 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 2
    fullFactorRow00 fullFactorRow02 full_factor_row00_query full_factor_row02_query).trans
    (by decide +kernel)

theorem full_entry_00_02 :
    IntegerResidualGenerated.H0.EntryIdentity 0 2 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 2
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 2) (full_residual_row00_query 2)
    complete_dot_00_02 (by decide +kernel)

theorem complete_dot_00_03 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 3 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 3
    fullFactorRow00 fullFactorRow03 full_factor_row00_query full_factor_row03_query).trans
    (by decide +kernel)

theorem full_entry_00_03 :
    IntegerResidualGenerated.H0.EntryIdentity 0 3 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 3
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 3) (full_residual_row00_query 3)
    complete_dot_00_03 (by decide +kernel)

theorem complete_dot_00_04 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 4 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 4
    fullFactorRow00 fullFactorRow04 full_factor_row00_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_00_04 :
    IntegerResidualGenerated.H0.EntryIdentity 0 4 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 4
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 4) (full_residual_row00_query 4)
    complete_dot_00_04 (by decide +kernel)

theorem complete_dot_00_05 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 5 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 5
    fullFactorRow00 fullFactorRow05 full_factor_row00_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_00_05 :
    IntegerResidualGenerated.H0.EntryIdentity 0 5 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 5
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 5) (full_residual_row00_query 5)
    complete_dot_00_05 (by decide +kernel)

theorem complete_dot_00_06 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 6 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 6
    fullFactorRow00 fullFactorRow06 full_factor_row00_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_00_06 :
    IntegerResidualGenerated.H0.EntryIdentity 0 6 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 6
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 6) (full_residual_row00_query 6)
    complete_dot_00_06 (by decide +kernel)

theorem complete_dot_00_07 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 7 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 7
    fullFactorRow00 fullFactorRow07 full_factor_row00_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_00_07 :
    IntegerResidualGenerated.H0.EntryIdentity 0 7 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 7
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 7) (full_residual_row00_query 7)
    complete_dot_00_07 (by decide +kernel)

theorem complete_dot_00_08 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 8 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 8
    fullFactorRow00 fullFactorRow08 full_factor_row00_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_00_08 :
    IntegerResidualGenerated.H0.EntryIdentity 0 8 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 8
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 8) (full_residual_row00_query 8)
    complete_dot_00_08 (by decide +kernel)

theorem complete_dot_00_09 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 9 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 9
    fullFactorRow00 fullFactorRow09 full_factor_row00_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_00_09 :
    IntegerResidualGenerated.H0.EntryIdentity 0 9 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 9
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 9) (full_residual_row00_query 9)
    complete_dot_00_09 (by decide +kernel)

theorem complete_dot_00_10 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 10 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 10
    fullFactorRow00 fullFactorRow10 full_factor_row00_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_00_10 :
    IntegerResidualGenerated.H0.EntryIdentity 0 10 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 10
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 10) (full_residual_row00_query 10)
    complete_dot_00_10 (by decide +kernel)

theorem complete_dot_00_11 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 11 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 11
    fullFactorRow00 fullFactorRow11 full_factor_row00_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_00_11 :
    IntegerResidualGenerated.H0.EntryIdentity 0 11 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 11
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 11) (full_residual_row00_query 11)
    complete_dot_00_11 (by decide +kernel)

theorem complete_dot_00_12 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 12 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 12
    fullFactorRow00 fullFactorRow12 full_factor_row00_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_00_12 :
    IntegerResidualGenerated.H0.EntryIdentity 0 12 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 12
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 12) (full_residual_row00_query 12)
    complete_dot_00_12 (by decide +kernel)

theorem complete_dot_00_13 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 13 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 13
    fullFactorRow00 fullFactorRow13 full_factor_row00_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_00_13 :
    IntegerResidualGenerated.H0.EntryIdentity 0 13 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 13
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 13) (full_residual_row00_query 13)
    complete_dot_00_13 (by decide +kernel)

theorem complete_dot_00_14 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 14 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 14
    fullFactorRow00 fullFactorRow14 full_factor_row00_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_00_14 :
    IntegerResidualGenerated.H0.EntryIdentity 0 14 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 14
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 14) (full_residual_row00_query 14)
    complete_dot_00_14 (by decide +kernel)

theorem complete_dot_00_15 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 15 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 15
    fullFactorRow00 fullFactorRow15 full_factor_row00_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_00_15 :
    IntegerResidualGenerated.H0.EntryIdentity 0 15 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 15
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 15) (full_residual_row00_query 15)
    complete_dot_00_15 (by decide +kernel)

theorem complete_dot_00_16 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 16 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 16
    fullFactorRow00 fullFactorRow16 full_factor_row00_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_00_16 :
    IntegerResidualGenerated.H0.EntryIdentity 0 16 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 16
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 16) (full_residual_row00_query 16)
    complete_dot_00_16 (by decide +kernel)

theorem complete_dot_00_17 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 17 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 17
    fullFactorRow00 fullFactorRow17 full_factor_row00_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_00_17 :
    IntegerResidualGenerated.H0.EntryIdentity 0 17 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 17
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 17) (full_residual_row00_query 17)
    complete_dot_00_17 (by decide +kernel)

theorem complete_dot_00_18 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 18 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 18
    fullFactorRow00 fullFactorRow18 full_factor_row00_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_00_18 :
    IntegerResidualGenerated.H0.EntryIdentity 0 18 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 18
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 18) (full_residual_row00_query 18)
    complete_dot_00_18 (by decide +kernel)

theorem complete_dot_00_19 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 19 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 19
    fullFactorRow00 fullFactorRow19 full_factor_row00_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_00_19 :
    IntegerResidualGenerated.H0.EntryIdentity 0 19 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 19
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 19) (full_residual_row00_query 19)
    complete_dot_00_19 (by decide +kernel)

theorem complete_dot_00_20 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 20 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 20
    fullFactorRow00 fullFactorRow20 full_factor_row00_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_00_20 :
    IntegerResidualGenerated.H0.EntryIdentity 0 20 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 20
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 20) (full_residual_row00_query 20)
    complete_dot_00_20 (by decide +kernel)

theorem complete_dot_00_21 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 21 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 21
    fullFactorRow00 fullFactorRow21 full_factor_row00_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_00_21 :
    IntegerResidualGenerated.H0.EntryIdentity 0 21 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 21
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 21) (full_residual_row00_query 21)
    complete_dot_00_21 (by decide +kernel)

theorem complete_dot_00_22 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 22 k) = 55038988796750 := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 22
    fullFactorRow00 fullFactorRow22 full_factor_row00_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_00_22 :
    IntegerResidualGenerated.H0.EntryIdentity 0 22 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 22
    105520791548988660 (-12811129236750) 55038988796750
    (full_gram_row00_query 22) (full_residual_row00_query 22)
    complete_dot_00_22 (by decide +kernel)

theorem complete_dot_00_23 :
    (∑ k, IntegerResidualGenerated.H0.cnum 0 k * IntegerResidualGenerated.H0.cnum 23 k) = (-185965006656775) := by
  exact (full_dot_of_row_queries IntegerResidualGenerated.H0 (by rfl) 0 23
    fullFactorRow00 fullFactorRow23 full_factor_row00_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_00_23 :
    IntegerResidualGenerated.H0.EntryIdentity 0 23 := by
  exact entry_of_actual_dot IntegerResidualGenerated.H0 0 23
    (-356532288383410920) 8343964766775 (-185965006656775)
    (full_gram_row00_query 23) (full_residual_row00_query 23)
    complete_dot_00_23 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_dot_00_00 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 0 k) = 330820659202576 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 0
    fullFactorRow00 fullFactorRow00 (complete_factor_query 0) (complete_factor_query 0)).trans
    (by decide +kernel)

theorem full_entry_00_00 :
    IntegerResidualGenerated.K0.EntryIdentity 0 0 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 0
    2395669757908121145 7219694755161409752 330820659202576
    (full_gram_row00_query 0) (full_residual_row00_query 0)
    complete_dot_00_00 (by decide +kernel)

theorem complete_dot_00_01 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 1 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 1
    fullFactorRow00 fullFactorRow01 full_factor_row00_query full_factor_row01_query).trans
    (by decide +kernel)

theorem full_entry_00_01 :
    IntegerResidualGenerated.K0.EntryIdentity 0 1 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 1
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 1) (full_residual_row00_query 1)
    complete_dot_00_01 (by decide +kernel)

theorem complete_dot_00_02 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 2 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 2
    fullFactorRow00 fullFactorRow02 full_factor_row00_query full_factor_row02_query).trans
    (by decide +kernel)

theorem full_entry_00_02 :
    IntegerResidualGenerated.K0.EntryIdentity 0 2 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 2
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 2) (full_residual_row00_query 2)
    complete_dot_00_02 (by decide +kernel)

theorem complete_dot_00_03 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 3 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 3
    fullFactorRow00 fullFactorRow03 full_factor_row00_query full_factor_row03_query).trans
    (by decide +kernel)

theorem full_entry_00_03 :
    IntegerResidualGenerated.K0.EntryIdentity 0 3 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 3
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 3) (full_residual_row00_query 3)
    complete_dot_00_03 (by decide +kernel)

theorem complete_dot_00_04 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 4 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 4
    fullFactorRow00 fullFactorRow04 full_factor_row00_query full_factor_row04_query).trans
    (by decide +kernel)

theorem full_entry_00_04 :
    IntegerResidualGenerated.K0.EntryIdentity 0 4 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 4
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 4) (full_residual_row00_query 4)
    complete_dot_00_04 (by decide +kernel)

theorem complete_dot_00_05 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 5 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 5
    fullFactorRow00 fullFactorRow05 full_factor_row00_query full_factor_row05_query).trans
    (by decide +kernel)

theorem full_entry_00_05 :
    IntegerResidualGenerated.K0.EntryIdentity 0 5 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 5
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 5) (full_residual_row00_query 5)
    complete_dot_00_05 (by decide +kernel)

theorem complete_dot_00_06 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 6 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 6
    fullFactorRow00 fullFactorRow06 full_factor_row00_query full_factor_row06_query).trans
    (by decide +kernel)

theorem full_entry_00_06 :
    IntegerResidualGenerated.K0.EntryIdentity 0 6 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 6
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 6) (full_residual_row00_query 6)
    complete_dot_00_06 (by decide +kernel)

theorem complete_dot_00_07 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 7 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 7
    fullFactorRow00 fullFactorRow07 full_factor_row00_query full_factor_row07_query).trans
    (by decide +kernel)

theorem full_entry_00_07 :
    IntegerResidualGenerated.K0.EntryIdentity 0 7 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 7
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 7) (full_residual_row00_query 7)
    complete_dot_00_07 (by decide +kernel)

theorem complete_dot_00_08 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 8 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 8
    fullFactorRow00 fullFactorRow08 full_factor_row00_query full_factor_row08_query).trans
    (by decide +kernel)

theorem full_entry_00_08 :
    IntegerResidualGenerated.K0.EntryIdentity 0 8 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 8
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 8) (full_residual_row00_query 8)
    complete_dot_00_08 (by decide +kernel)

theorem complete_dot_00_09 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 9 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 9
    fullFactorRow00 fullFactorRow09 full_factor_row00_query full_factor_row09_query).trans
    (by decide +kernel)

theorem full_entry_00_09 :
    IntegerResidualGenerated.K0.EntryIdentity 0 9 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 9
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 9) (full_residual_row00_query 9)
    complete_dot_00_09 (by decide +kernel)

theorem complete_dot_00_10 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 10 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 10
    fullFactorRow00 fullFactorRow10 full_factor_row00_query full_factor_row10_query).trans
    (by decide +kernel)

theorem full_entry_00_10 :
    IntegerResidualGenerated.K0.EntryIdentity 0 10 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 10
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 10) (full_residual_row00_query 10)
    complete_dot_00_10 (by decide +kernel)

theorem complete_dot_00_11 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 11 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 11
    fullFactorRow00 fullFactorRow11 full_factor_row00_query full_factor_row11_query).trans
    (by decide +kernel)

theorem full_entry_00_11 :
    IntegerResidualGenerated.K0.EntryIdentity 0 11 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 11
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 11) (full_residual_row00_query 11)
    complete_dot_00_11 (by decide +kernel)

theorem complete_dot_00_12 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 12 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 12
    fullFactorRow00 fullFactorRow12 full_factor_row00_query full_factor_row12_query).trans
    (by decide +kernel)

theorem full_entry_00_12 :
    IntegerResidualGenerated.K0.EntryIdentity 0 12 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 12
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 12) (full_residual_row00_query 12)
    complete_dot_00_12 (by decide +kernel)

theorem complete_dot_00_13 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 13 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 13
    fullFactorRow00 fullFactorRow13 full_factor_row00_query full_factor_row13_query).trans
    (by decide +kernel)

theorem full_entry_00_13 :
    IntegerResidualGenerated.K0.EntryIdentity 0 13 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 13
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 13) (full_residual_row00_query 13)
    complete_dot_00_13 (by decide +kernel)

theorem complete_dot_00_14 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 14 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 14
    fullFactorRow00 fullFactorRow14 full_factor_row00_query full_factor_row14_query).trans
    (by decide +kernel)

theorem full_entry_00_14 :
    IntegerResidualGenerated.K0.EntryIdentity 0 14 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 14
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 14) (full_residual_row00_query 14)
    complete_dot_00_14 (by decide +kernel)

theorem complete_dot_00_15 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 15 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 15
    fullFactorRow00 fullFactorRow15 full_factor_row00_query full_factor_row15_query).trans
    (by decide +kernel)

theorem full_entry_00_15 :
    IntegerResidualGenerated.K0.EntryIdentity 0 15 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 15
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 15) (full_residual_row00_query 15)
    complete_dot_00_15 (by decide +kernel)

theorem complete_dot_00_16 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 16 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 16
    fullFactorRow00 fullFactorRow16 full_factor_row00_query full_factor_row16_query).trans
    (by decide +kernel)

theorem full_entry_00_16 :
    IntegerResidualGenerated.K0.EntryIdentity 0 16 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 16
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 16) (full_residual_row00_query 16)
    complete_dot_00_16 (by decide +kernel)

theorem complete_dot_00_17 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 17 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 17
    fullFactorRow00 fullFactorRow17 full_factor_row00_query full_factor_row17_query).trans
    (by decide +kernel)

theorem full_entry_00_17 :
    IntegerResidualGenerated.K0.EntryIdentity 0 17 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 17
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 17) (full_residual_row00_query 17)
    complete_dot_00_17 (by decide +kernel)

theorem complete_dot_00_18 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 18 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 18
    fullFactorRow00 fullFactorRow18 full_factor_row00_query full_factor_row18_query).trans
    (by decide +kernel)

theorem full_entry_00_18 :
    IntegerResidualGenerated.K0.EntryIdentity 0 18 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 18
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 18) (full_residual_row00_query 18)
    complete_dot_00_18 (by decide +kernel)

theorem complete_dot_00_19 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 19 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 19
    fullFactorRow00 fullFactorRow19 full_factor_row00_query full_factor_row19_query).trans
    (by decide +kernel)

theorem full_entry_00_19 :
    IntegerResidualGenerated.K0.EntryIdentity 0 19 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 19
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 19) (full_residual_row00_query 19)
    complete_dot_00_19 (by decide +kernel)

theorem complete_dot_00_20 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 20 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 20
    fullFactorRow00 fullFactorRow20 full_factor_row00_query full_factor_row20_query).trans
    (by decide +kernel)

theorem full_entry_00_20 :
    IntegerResidualGenerated.K0.EntryIdentity 0 20 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 20
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 20) (full_residual_row00_query 20)
    complete_dot_00_20 (by decide +kernel)

theorem complete_dot_00_21 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 21 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 21
    fullFactorRow00 fullFactorRow21 full_factor_row00_query full_factor_row21_query).trans
    (by decide +kernel)

theorem full_entry_00_21 :
    IntegerResidualGenerated.K0.EntryIdentity 0 21 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 21
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 21) (full_residual_row00_query 21)
    complete_dot_00_21 (by decide +kernel)

theorem complete_dot_00_22 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 22 k) = 106742127069968 := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 22
    fullFactorRow00 fullFactorRow22 full_factor_row00_query full_factor_row22_query).trans
    (by decide +kernel)

theorem full_entry_00_22 :
    IntegerResidualGenerated.K0.EntryIdentity 0 22 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 22
    770653921371295500 (-5611028577264) 106742127069968
    (full_gram_row00_query 22) (full_residual_row00_query 22)
    complete_dot_00_22 (by decide +kernel)

theorem complete_dot_00_23 :
    (∑ k, IntegerResidualGenerated.K0.cnum 0 k * IntegerResidualGenerated.K0.cnum 23 k) = (-253445991063252) := by
  exact (H0Queries.full_dot_of_row_queries IntegerResidualGenerated.K0 (by rfl) 0 23
    fullFactorRow00 fullFactorRow23 full_factor_row00_query full_factor_row23_query).trans
    (by decide +kernel)

theorem full_entry_00_23 :
    IntegerResidualGenerated.K0.EntryIdentity 0 23 := by
  exact H0Queries.entry_of_actual_dot IntegerResidualGenerated.K0 0 23
    (-1829822547589322220) (-24352614138204) (-253445991063252)
    (full_gram_row00_query 23) (full_residual_row00_query 23)
    complete_dot_00_23 (by decide +kernel)

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
