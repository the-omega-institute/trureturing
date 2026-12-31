/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row08
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row08_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row08.full_residual_row08_query
   digest: Exact full_residual_row08_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow08 : Index → Int :=
  ![8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), 15386938171638, (-13998274213521),
    (-1288579375824), (-10505030462667), 1917188757586479234,
    (-13306155683238), (-3375673759161), (-11945069508504),
    10988359516167, 4340589251115, 14271071175192,
    5701675425849, 514193482491, (-4543920215120),
    (-21088277792153), (-7928347471616), 8952282052545,
    8558440420398, (-5987642861226), 514193482491,
    (-4543920215120), (-21088277792153), (-7928347471616),
    8952282052545, 8558440420398, (-5987642861226),
    514193482491, (-4543920215120), (-21088277792153),
    (-7928347471616), 8952282052545, 8558440420398,
    (-5987642861226), 514193482491, (-4543920215120),
    (-21088277792153), (-7928347471616), 8952282052545,
    8558440420398, (-5987642861226), 9865910125357,
    9865910125357, 9865910125357, 514193482491,
    (-4543920215120), (-21088277792153), (-7928347471616),
    8952282052545, 8558440420398, (-5987642861226),
    9865910125357, 9865910125357, 9865910125357,
    514193482491, (-4543920215120), (-21088277792153),
    (-7928347471616), 8952282052545, 8558440420398,
    (-5987642861226), 9865910125357, 9865910125357,
    9865910125357]

def fullResidualRow08List : List Int :=
  [8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), 15386938171638, (-13998274213521),
    (-1288579375824), (-10505030462667), 1917188757586479234,
    (-13306155683238), (-3375673759161), (-11945069508504),
    10988359516167, 4340589251115, 14271071175192,
    5701675425849, 514193482491, (-4543920215120),
    (-21088277792153), (-7928347471616), 8952282052545,
    8558440420398, (-5987642861226), 514193482491,
    (-4543920215120), (-21088277792153), (-7928347471616),
    8952282052545, 8558440420398, (-5987642861226),
    514193482491, (-4543920215120), (-21088277792153),
    (-7928347471616), 8952282052545, 8558440420398,
    (-5987642861226), 514193482491, (-4543920215120),
    (-21088277792153), (-7928347471616), 8952282052545,
    8558440420398, (-5987642861226), 9865910125357,
    9865910125357, 9865910125357, 514193482491,
    (-4543920215120), (-21088277792153), (-7928347471616),
    8952282052545, 8558440420398, (-5987642861226),
    9865910125357, 9865910125357, 9865910125357,
    514193482491, (-4543920215120), (-21088277792153),
    (-7928347471616), 8952282052545, 8558440420398,
    (-5987642861226), 9865910125357, 9865910125357,
    9865910125357]

theorem full_residual_row08_slice :
    (completeResidualFlat.drop 536).take 67 = fullResidualRow08List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row08_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 8 j = fullResidualRow08 j := by
  change IntegerResidualGenerated.H0.residualNumerators[536 + j.val]! = fullResidualRow08 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow08List
    536 67 j (fullResidualRow08 j) complete_residual_actual_toList full_residual_row08_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
