/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row03
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row03_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row03.full_residual_row03_query
   digest: Exact full_residual_row03_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow03 : Index → Int :=
  ![8343964766775, 4258828712886, 4659140281686,
    1917185524679452170, (-9346724720502), 15709934360094,
    15333649154226, 10905635095080, (-9346724720502),
    15709934360094, 15333649154226, 10905635095080,
    (-9346724720502), 15709934360094, 15333649154226,
    10905635095080, (-9346724720502), 15709934360094,
    15333649154226, 10905635095080, 8893722421870,
    8893722421870, 8893722421870, (-9346724720502),
    15709934360094, 15333649154226, 10905635095080,
    8893722421870, 8893722421870, 8893722421870,
    (-9346724720502), 15709934360094, 15333649154226,
    10905635095080, 8893722421870, 8893722421870,
    8893722421870, (-9346724720502), 15709934360094,
    15333649154226, 10905635095080, 8893722421870,
    8893722421870, 8893722421870, 8893722421870,
    8893722421870, 8893722421870, (-9346724720502),
    15709934360094, 15333649154226, 10905635095080,
    8893722421870, 8893722421870, 8893722421870,
    8893722421870, 8893722421870, 8893722421870,
    (-9346724720502), 15709934360094, 15333649154226,
    10905635095080, 8893722421870, 8893722421870,
    8893722421870, 8893722421870, 8893722421870,
    8893722421870]

def fullResidualRow03List : List Int :=
  [8343964766775, 4258828712886, 4659140281686,
    1917185524679452170, (-9346724720502), 15709934360094,
    15333649154226, 10905635095080, (-9346724720502),
    15709934360094, 15333649154226, 10905635095080,
    (-9346724720502), 15709934360094, 15333649154226,
    10905635095080, (-9346724720502), 15709934360094,
    15333649154226, 10905635095080, 8893722421870,
    8893722421870, 8893722421870, (-9346724720502),
    15709934360094, 15333649154226, 10905635095080,
    8893722421870, 8893722421870, 8893722421870,
    (-9346724720502), 15709934360094, 15333649154226,
    10905635095080, 8893722421870, 8893722421870,
    8893722421870, (-9346724720502), 15709934360094,
    15333649154226, 10905635095080, 8893722421870,
    8893722421870, 8893722421870, 8893722421870,
    8893722421870, 8893722421870, (-9346724720502),
    15709934360094, 15333649154226, 10905635095080,
    8893722421870, 8893722421870, 8893722421870,
    8893722421870, 8893722421870, 8893722421870,
    (-9346724720502), 15709934360094, 15333649154226,
    10905635095080, 8893722421870, 8893722421870,
    8893722421870, 8893722421870, 8893722421870,
    8893722421870]

theorem full_residual_row03_slice :
    (completeResidualFlat.drop 201).take 67 = fullResidualRow03List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row03_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 3 j = fullResidualRow03 j := by
  change IntegerResidualGenerated.H0.residualNumerators[201 + j.val]! = fullResidualRow03 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow03List
    201 67 j (fullResidualRow03 j) complete_residual_actual_toList full_residual_row03_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
