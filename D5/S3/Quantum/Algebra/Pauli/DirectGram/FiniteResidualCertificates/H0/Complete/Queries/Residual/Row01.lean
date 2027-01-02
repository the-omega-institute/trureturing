/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row01
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row01_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row01.full_residual_row01_query
   digest: Exact full_residual_row01_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow01 : Index → Int :=
  ![8343964766775, 1917193803498466350, 4258828712886,
    4258828712886, (-7262953463220), 18031146510102,
    (-5084096705142), (-5084096705142), (-7262953463220),
    18031146510102, (-5084096705142), (-5084096705142),
    (-7262953463220), 18031146510102, (-5084096705142),
    (-5084096705142), (-7262953463220), 18031146510102,
    (-5084096705142), (-5084096705142), (-5052680175686),
    (-5052680175686), (-5052680175686), (-7262953463220),
    18031146510102, (-5084096705142), (-5084096705142),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-7262953463220), 18031146510102, (-5084096705142),
    (-5084096705142), (-5052680175686), (-5052680175686),
    (-5052680175686), (-7262953463220), 18031146510102,
    (-5084096705142), (-5084096705142), (-5052680175686),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-5052680175686), (-5052680175686), (-7262953463220),
    18031146510102, (-5084096705142), (-5084096705142),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-7262953463220), 18031146510102, (-5084096705142),
    (-5084096705142), (-5052680175686), (-5052680175686),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-5052680175686)]

def fullResidualRow01List : List Int :=
  [8343964766775, 1917193803498466350, 4258828712886,
    4258828712886, (-7262953463220), 18031146510102,
    (-5084096705142), (-5084096705142), (-7262953463220),
    18031146510102, (-5084096705142), (-5084096705142),
    (-7262953463220), 18031146510102, (-5084096705142),
    (-5084096705142), (-7262953463220), 18031146510102,
    (-5084096705142), (-5084096705142), (-5052680175686),
    (-5052680175686), (-5052680175686), (-7262953463220),
    18031146510102, (-5084096705142), (-5084096705142),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-7262953463220), 18031146510102, (-5084096705142),
    (-5084096705142), (-5052680175686), (-5052680175686),
    (-5052680175686), (-7262953463220), 18031146510102,
    (-5084096705142), (-5084096705142), (-5052680175686),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-5052680175686), (-5052680175686), (-7262953463220),
    18031146510102, (-5084096705142), (-5084096705142),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-7262953463220), 18031146510102, (-5084096705142),
    (-5084096705142), (-5052680175686), (-5052680175686),
    (-5052680175686), (-5052680175686), (-5052680175686),
    (-5052680175686)]

theorem full_residual_row01_slice :
    (completeResidualFlat.drop 67).take 67 = fullResidualRow01List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row01_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 1 j = fullResidualRow01 j := by
  change IntegerResidualGenerated.H0.residualNumerators[67 + j.val]! = fullResidualRow01 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow01List
    67 67 j (fullResidualRow01 j) complete_residual_actual_toList full_residual_row01_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
