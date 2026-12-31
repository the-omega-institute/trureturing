/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row10
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row10_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row10.full_residual_row10_query
   digest: Exact full_residual_row10_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow10 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, 4550129734410, 17147942299059,
    (-12824846550703), (-12395212523265), (-3375673759161),
    17300939903918, 1917188459030353509, (-7672165639897),
    12754346623278, 30106280851647, (-24496737480688),
    (-30760485431676), 13081690795888, 23756735839122,
    1066845145587, 7643276855643, (-12071511919467),
    (-8611860357165), 12382862301381, 13081690795888,
    23756735839122, 1066845145587, 7643276855643,
    (-12071511919467), (-8611860357165), 12382862301381,
    13081690795888, 23756735839122, 1066845145587,
    7643276855643, (-12071511919467), (-8611860357165),
    12382862301381, 13081690795888, 23756735839122,
    1066845145587, 7643276855643, (-12071511919467),
    (-8611860357165), 12382862301381, 3937124367033,
    3937124367033, 3937124367033, 13081690795888,
    23756735839122, 1066845145587, 7643276855643,
    (-12071511919467), (-8611860357165), 12382862301381,
    3937124367033, 3937124367033, 3937124367033,
    13081690795888, 23756735839122, 1066845145587,
    7643276855643, (-12071511919467), (-8611860357165),
    12382862301381, 3937124367033, 3937124367033,
    3937124367033]

def fullResidualRow10List : List Int :=
  [(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, 4550129734410, 17147942299059,
    (-12824846550703), (-12395212523265), (-3375673759161),
    17300939903918, 1917188459030353509, (-7672165639897),
    12754346623278, 30106280851647, (-24496737480688),
    (-30760485431676), 13081690795888, 23756735839122,
    1066845145587, 7643276855643, (-12071511919467),
    (-8611860357165), 12382862301381, 13081690795888,
    23756735839122, 1066845145587, 7643276855643,
    (-12071511919467), (-8611860357165), 12382862301381,
    13081690795888, 23756735839122, 1066845145587,
    7643276855643, (-12071511919467), (-8611860357165),
    12382862301381, 13081690795888, 23756735839122,
    1066845145587, 7643276855643, (-12071511919467),
    (-8611860357165), 12382862301381, 3937124367033,
    3937124367033, 3937124367033, 13081690795888,
    23756735839122, 1066845145587, 7643276855643,
    (-12071511919467), (-8611860357165), 12382862301381,
    3937124367033, 3937124367033, 3937124367033,
    13081690795888, 23756735839122, 1066845145587,
    7643276855643, (-12071511919467), (-8611860357165),
    12382862301381, 3937124367033, 3937124367033,
    3937124367033]

theorem full_residual_row10_slice :
    (completeResidualFlat.drop 670).take 67 = fullResidualRow10List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row10_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 10 j = fullResidualRow10 j := by
  change IntegerResidualGenerated.H0.residualNumerators[670 + j.val]! = fullResidualRow10 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow10List
    670 67 j (fullResidualRow10 j) complete_residual_actual_toList full_residual_row10_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
