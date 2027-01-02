/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row33
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row33_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row33.full_residual_row33_query
   digest: Exact full_residual_row33_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow33 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), 15536134337841, (-647394682077),
    (-8238962322591), 15026025624137, 6736640171547,
    651237139839, (-1324323458601), 6209796958482,
    19515039437322, 13050440888628, 30316704378059,
    631284829032, (-1270860391515), (-7452338199735),
    21924314555154, (-6602173844596), (-10146027867448),
    1917212296688942682, 22351880972928, 19574899681272,
    14909996883288, 13860036057868, 12317432065653,
    (-14041531807017), (-4927820597193), 2720537631669,
    2688491616954, 2379703389492, (-5767369674066),
    2980759055703, (-425091914598), 13860036057868,
    12317432065653, (-14041531807017), (-4927820597193),
    2720537631669, 2688491616954, 2379703389492,
    (-5767369674066), 2980759055703, (-425091914598),
    13860036057868, 12317432065653, (-14041531807017),
    (-4927820597193), 2720537631669, 2688491616954,
    2379703389492, (-5767369674066), 2980759055703,
    (-425091914598)]

def fullResidualRow33List : List Int :=
  [(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), 15536134337841, (-647394682077),
    (-8238962322591), 15026025624137, 6736640171547,
    651237139839, (-1324323458601), 6209796958482,
    19515039437322, 13050440888628, 30316704378059,
    631284829032, (-1270860391515), (-7452338199735),
    21924314555154, (-6602173844596), (-10146027867448),
    1917212296688942682, 22351880972928, 19574899681272,
    14909996883288, 13860036057868, 12317432065653,
    (-14041531807017), (-4927820597193), 2720537631669,
    2688491616954, 2379703389492, (-5767369674066),
    2980759055703, (-425091914598), 13860036057868,
    12317432065653, (-14041531807017), (-4927820597193),
    2720537631669, 2688491616954, 2379703389492,
    (-5767369674066), 2980759055703, (-425091914598),
    13860036057868, 12317432065653, (-14041531807017),
    (-4927820597193), 2720537631669, 2688491616954,
    2379703389492, (-5767369674066), 2980759055703,
    (-425091914598)]

theorem full_residual_row33_slice :
    (completeResidualFlat.drop 2211).take 67 = fullResidualRow33List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row33_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 33 j = fullResidualRow33 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2211 + j.val]! = fullResidualRow33 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow33List
    2211 67 j (fullResidualRow33 j) complete_residual_actual_toList full_residual_row33_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
