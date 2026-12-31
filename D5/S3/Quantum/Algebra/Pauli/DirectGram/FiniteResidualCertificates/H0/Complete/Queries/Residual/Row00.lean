/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row00
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row00_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row00.full_residual_row00_query
   digest: Exact full_residual_row00_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow00 : Index → Int :=
  ![1917166354979679375, 8343964766775, 8343964766775,
    8343964766775, 8343964766775, (-12811129236750),
    (-12811129236750), (-12811129236750), 8343964766775,
    (-12811129236750), (-12811129236750), (-12811129236750),
    8343964766775, (-12811129236750), (-12811129236750),
    (-12811129236750), 8343964766775, (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), 8343964766775,
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    8343964766775, (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), 8343964766775, (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), 8343964766775,
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    8343964766775, (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750)]

def fullResidualRow00List : List Int :=
  [1917166354979679375, 8343964766775, 8343964766775,
    8343964766775, 8343964766775, (-12811129236750),
    (-12811129236750), (-12811129236750), 8343964766775,
    (-12811129236750), (-12811129236750), (-12811129236750),
    8343964766775, (-12811129236750), (-12811129236750),
    (-12811129236750), 8343964766775, (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), 8343964766775,
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    8343964766775, (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), 8343964766775, (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), 8343964766775,
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    8343964766775, (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750), (-12811129236750), (-12811129236750),
    (-12811129236750)]

theorem full_residual_row00_slice :
    (completeResidualFlat.drop 0).take 67 = fullResidualRow00List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row00_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 0 j = fullResidualRow00 j := by
  change IntegerResidualGenerated.H0.residualNumerators[0 + j.val]! = fullResidualRow00 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow00List
    0 67 j (fullResidualRow00 j) complete_residual_actual_toList full_residual_row00_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
