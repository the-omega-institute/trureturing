/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row04
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row04_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row04.full_residual_row04_query
   digest: Exact full_residual_row04_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow04 : Index → Int :=
  ![8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), 1917232044637626288, 4265388342369,
    (-2090215412274), 4052011539873, 15386938171638,
    10905733489053, 4550129734410, 10692356686557,
    15386938171638, 10905733489053, 4550129734410,
    10692356686557, (-7525709694672), (-4874949891383),
    (-11230553646026), (-5088326693879), 16750933625151,
    23391278771835, 23391278771835, (-7525709694672),
    (-4874949891383), (-11230553646026), (-5088326693879),
    16750933625151, 23391278771835, 23391278771835,
    (-7525709694672), (-4874949891383), (-11230553646026),
    (-5088326693879), 16750933625151, 23391278771835,
    23391278771835, (-7525709694672), (-4874949891383),
    (-11230553646026), (-5088326693879), 16750933625151,
    23391278771835, 23391278771835, 7610595391399,
    7610595391399, 7610595391399, (-7525709694672),
    (-4874949891383), (-11230553646026), (-5088326693879),
    16750933625151, 23391278771835, 23391278771835,
    7610595391399, 7610595391399, 7610595391399,
    (-7525709694672), (-4874949891383), (-11230553646026),
    (-5088326693879), 16750933625151, 23391278771835,
    23391278771835, 7610595391399, 7610595391399,
    7610595391399]

def fullResidualRow04List : List Int :=
  [8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), 1917232044637626288, 4265388342369,
    (-2090215412274), 4052011539873, 15386938171638,
    10905733489053, 4550129734410, 10692356686557,
    15386938171638, 10905733489053, 4550129734410,
    10692356686557, (-7525709694672), (-4874949891383),
    (-11230553646026), (-5088326693879), 16750933625151,
    23391278771835, 23391278771835, (-7525709694672),
    (-4874949891383), (-11230553646026), (-5088326693879),
    16750933625151, 23391278771835, 23391278771835,
    (-7525709694672), (-4874949891383), (-11230553646026),
    (-5088326693879), 16750933625151, 23391278771835,
    23391278771835, (-7525709694672), (-4874949891383),
    (-11230553646026), (-5088326693879), 16750933625151,
    23391278771835, 23391278771835, 7610595391399,
    7610595391399, 7610595391399, (-7525709694672),
    (-4874949891383), (-11230553646026), (-5088326693879),
    16750933625151, 23391278771835, 23391278771835,
    7610595391399, 7610595391399, 7610595391399,
    (-7525709694672), (-4874949891383), (-11230553646026),
    (-5088326693879), 16750933625151, 23391278771835,
    23391278771835, 7610595391399, 7610595391399,
    7610595391399]

theorem full_residual_row04_slice :
    (completeResidualFlat.drop 268).take 67 = fullResidualRow04List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row04_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 4 j = fullResidualRow04 j := by
  change IntegerResidualGenerated.H0.residualNumerators[268 + j.val]! = fullResidualRow04 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow04List
    268 67 j (fullResidualRow04 j) complete_residual_actual_toList full_residual_row04_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
