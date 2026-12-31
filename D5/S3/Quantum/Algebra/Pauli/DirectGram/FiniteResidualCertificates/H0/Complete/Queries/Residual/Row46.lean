/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row46
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row46_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row46.full_residual_row46_query
   digest: Exact full_residual_row46_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow46 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 19244660588985, (-17766053266104),
    (-19004352302793), (-13454477192013), (-1757238947607),
    2350425545325, 8037848324649, 7996148990232,
    (-7913384779014), (-12445530993753), (-558068066127),
    699149910030, (-751803144378), 7088055446043,
    20268993625749, (-7347404947233), (-14787262555416),
    (-425091914598), (-15320127484155), (-2808477592557),
    6073778519172, 3213736491834, 3174065688300,
    14081457381927, 1644944514720, (-9124776809499),
    (-37141751444577), (-34577144259294), 18776615265221,
    29774433661214, 1917226201329150855, (-5793238679826),
    403306623720, 3535593190701, (-8745783605988),
    (-868165741872), (-16472032699551), (-24636989146341),
    13543311087306, 23434183638723, 12706674459578,
    (-5793238679826), 403306623720, 3535593190701,
    (-8745783605988), (-868165741872), (-16472032699551),
    (-24636989146341), 13543311087306, 23434183638723,
    12706674459578]

def fullResidualRow46List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 7610595391399, (-16436775105465),
    (-12521764389420), (-17323904269386), 9865910125357,
    2355481472058, 3937124367033, 2813153777577,
    2771865730348, 4829077208670, 11400302808180,
    11340842736366, 19244660588985, (-17766053266104),
    (-19004352302793), (-13454477192013), (-1757238947607),
    2350425545325, 8037848324649, 7996148990232,
    (-7913384779014), (-12445530993753), (-558068066127),
    699149910030, (-751803144378), 7088055446043,
    20268993625749, (-7347404947233), (-14787262555416),
    (-425091914598), (-15320127484155), (-2808477592557),
    6073778519172, 3213736491834, 3174065688300,
    14081457381927, 1644944514720, (-9124776809499),
    (-37141751444577), (-34577144259294), 18776615265221,
    29774433661214, 1917226201329150855, (-5793238679826),
    403306623720, 3535593190701, (-8745783605988),
    (-868165741872), (-16472032699551), (-24636989146341),
    13543311087306, 23434183638723, 12706674459578,
    (-5793238679826), 403306623720, 3535593190701,
    (-8745783605988), (-868165741872), (-16472032699551),
    (-24636989146341), 13543311087306, 23434183638723,
    12706674459578]

theorem full_residual_row46_slice :
    (completeResidualFlat.drop 3082).take 67 = fullResidualRow46List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row46_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 46 j = fullResidualRow46 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3082 + j.val]! = fullResidualRow46 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow46List
    3082 67 j (fullResidualRow46 j) complete_residual_actual_toList full_residual_row46_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
