/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row02
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row02_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row02.full_residual_row02_query
   digest: Exact full_residual_row02_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow02 : Index → Int :=
  ![8343964766775, 4258828712886, 1917204725593174446,
    4659140281686, 11558546181156, (-6515992781610),
    7723253983170, 8574718073610, 11558546181156,
    (-6515992781610), 7723253983170, 8574718073610,
    11558546181156, (-6515992781610), 7723253983170,
    8574718073610, 11558546181156, (-6515992781610),
    7723253983170, 8574718073610, 3791858840770,
    3791858840770, 3791858840770, 11558546181156,
    (-6515992781610), 7723253983170, 8574718073610,
    3791858840770, 3791858840770, 3791858840770,
    11558546181156, (-6515992781610), 7723253983170,
    8574718073610, 3791858840770, 3791858840770,
    3791858840770, 11558546181156, (-6515992781610),
    7723253983170, 8574718073610, 3791858840770,
    3791858840770, 3791858840770, 3791858840770,
    3791858840770, 3791858840770, 11558546181156,
    (-6515992781610), 7723253983170, 8574718073610,
    3791858840770, 3791858840770, 3791858840770,
    3791858840770, 3791858840770, 3791858840770,
    11558546181156, (-6515992781610), 7723253983170,
    8574718073610, 3791858840770, 3791858840770,
    3791858840770, 3791858840770, 3791858840770,
    3791858840770]

def fullResidualRow02List : List Int :=
  [8343964766775, 4258828712886, 1917204725593174446,
    4659140281686, 11558546181156, (-6515992781610),
    7723253983170, 8574718073610, 11558546181156,
    (-6515992781610), 7723253983170, 8574718073610,
    11558546181156, (-6515992781610), 7723253983170,
    8574718073610, 11558546181156, (-6515992781610),
    7723253983170, 8574718073610, 3791858840770,
    3791858840770, 3791858840770, 11558546181156,
    (-6515992781610), 7723253983170, 8574718073610,
    3791858840770, 3791858840770, 3791858840770,
    11558546181156, (-6515992781610), 7723253983170,
    8574718073610, 3791858840770, 3791858840770,
    3791858840770, 11558546181156, (-6515992781610),
    7723253983170, 8574718073610, 3791858840770,
    3791858840770, 3791858840770, 3791858840770,
    3791858840770, 3791858840770, 11558546181156,
    (-6515992781610), 7723253983170, 8574718073610,
    3791858840770, 3791858840770, 3791858840770,
    3791858840770, 3791858840770, 3791858840770,
    11558546181156, (-6515992781610), 7723253983170,
    8574718073610, 3791858840770, 3791858840770,
    3791858840770, 3791858840770, 3791858840770,
    3791858840770]

theorem full_residual_row02_slice :
    (completeResidualFlat.drop 134).take 67 = fullResidualRow02List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row02_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 2 j = fullResidualRow02 j := by
  change IntegerResidualGenerated.H0.residualNumerators[134 + j.val]! = fullResidualRow02 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow02List
    134 67 j (fullResidualRow02 j) complete_residual_actual_toList full_residual_row02_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
