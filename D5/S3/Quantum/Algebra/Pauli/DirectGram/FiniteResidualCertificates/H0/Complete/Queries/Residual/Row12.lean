/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row12
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row12_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row12.full_residual_row12_query
   digest: Exact full_residual_row12_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow12 : Index → Int :=
  ![8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), 15386938171638, (-13998274213521),
    (-1288579375824), (-10505030462667), 10988359516167,
    (-2764622839719), 12754346623278, 183370863936,
    1917205893335379933, (-15686471922396), (-4753008212370),
    (-15640173435447), (-1179492556125), 2767782092218,
    (-15447289621049), (-1212246661340), 59293449618,
    (-2286273521415), (-1196073127095), (-1179492556125),
    2767782092218, (-15447289621049), (-1212246661340),
    59293449618, (-2286273521415), (-1196073127095),
    (-1179492556125), 2767782092218, (-15447289621049),
    (-1212246661340), 59293449618, (-2286273521415),
    (-1196073127095), (-1179492556125), 2767782092218,
    (-15447289621049), (-1212246661340), 59293449618,
    (-2286273521415), (-1196073127095), 2771865730348,
    2771865730348, 2771865730348, (-1179492556125),
    2767782092218, (-15447289621049), (-1212246661340),
    59293449618, (-2286273521415), (-1196073127095),
    2771865730348, 2771865730348, 2771865730348,
    (-1179492556125), 2767782092218, (-15447289621049),
    (-1212246661340), 59293449618, (-2286273521415),
    (-1196073127095), 2771865730348, 2771865730348,
    2771865730348]

def fullResidualRow12List : List Int :=
  [8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), 15386938171638, (-13998274213521),
    (-1288579375824), (-10505030462667), 10988359516167,
    (-2764622839719), 12754346623278, 183370863936,
    1917205893335379933, (-15686471922396), (-4753008212370),
    (-15640173435447), (-1179492556125), 2767782092218,
    (-15447289621049), (-1212246661340), 59293449618,
    (-2286273521415), (-1196073127095), (-1179492556125),
    2767782092218, (-15447289621049), (-1212246661340),
    59293449618, (-2286273521415), (-1196073127095),
    (-1179492556125), 2767782092218, (-15447289621049),
    (-1212246661340), 59293449618, (-2286273521415),
    (-1196073127095), (-1179492556125), 2767782092218,
    (-15447289621049), (-1212246661340), 59293449618,
    (-2286273521415), (-1196073127095), 2771865730348,
    2771865730348, 2771865730348, (-1179492556125),
    2767782092218, (-15447289621049), (-1212246661340),
    59293449618, (-2286273521415), (-1196073127095),
    2771865730348, 2771865730348, 2771865730348,
    (-1179492556125), 2767782092218, (-15447289621049),
    (-1212246661340), 59293449618, (-2286273521415),
    (-1196073127095), 2771865730348, 2771865730348,
    2771865730348]

theorem full_residual_row12_slice :
    (completeResidualFlat.drop 804).take 67 = fullResidualRow12List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row12_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 12 j = fullResidualRow12 j := by
  change IntegerResidualGenerated.H0.residualNumerators[804 + j.val]! = fullResidualRow12 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow12List
    804 67 j (fullResidualRow12 j) complete_residual_actual_toList full_residual_row12_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
