/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row18
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row18_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row18.full_residual_row18_query
   digest: Exact full_residual_row18_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow18 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, 3360977528634, (-10467948921760),
    1917206820762191673, (-15823072837759), (-23371886632302),
    (-18003852284769), (-18947289642060), (-25235311364289),
    6216976701936, 5499185446997, (-8238962322591),
    (-22128187847766), (-16760153500233), (-17703590857524),
    (-25235311364289), 6216976701936, 5499185446997,
    (-8238962322591), (-22128187847766), (-16760153500233),
    (-17703590857524), (-3013259529137), 13740263615793,
    (-12186130773882), (-16490182841418), 9822360111135,
    15190394458668, 14246957101377, 7714754950695,
    (-19004352302793), (-19004352302793), (-3013259529137),
    13740263615793, (-12186130773882), (-16490182841418),
    9822360111135, 15190394458668, 14246957101377,
    7714754950695, (-19004352302793), (-19004352302793),
    (-3013259529137), 13740263615793, (-12186130773882),
    (-16490182841418), 9822360111135, 15190394458668,
    14246957101377, 7714754950695, (-19004352302793),
    (-19004352302793)]

def fullResidualRow18List : List Int :=
  [(-12811129236750), (-5084096705142), 7723253983170,
    15333649154226, (-11230553646026), (-2849015897871),
    (-1844367056883), 880375251756, (-21088277792153),
    5277406726020, 1066845145587, 8667919178490,
    (-15447289621049), 1415088362259, 3181333797291,
    3875114150193, 3360977528634, (-10467948921760),
    1917206820762191673, (-15823072837759), (-23371886632302),
    (-18003852284769), (-18947289642060), (-25235311364289),
    6216976701936, 5499185446997, (-8238962322591),
    (-22128187847766), (-16760153500233), (-17703590857524),
    (-25235311364289), 6216976701936, 5499185446997,
    (-8238962322591), (-22128187847766), (-16760153500233),
    (-17703590857524), (-3013259529137), 13740263615793,
    (-12186130773882), (-16490182841418), 9822360111135,
    15190394458668, 14246957101377, 7714754950695,
    (-19004352302793), (-19004352302793), (-3013259529137),
    13740263615793, (-12186130773882), (-16490182841418),
    9822360111135, 15190394458668, 14246957101377,
    7714754950695, (-19004352302793), (-19004352302793),
    (-3013259529137), 13740263615793, (-12186130773882),
    (-16490182841418), 9822360111135, 15190394458668,
    14246957101377, 7714754950695, (-19004352302793),
    (-19004352302793)]

theorem full_residual_row18_slice :
    (completeResidualFlat.drop 1206).take 67 = fullResidualRow18List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row18_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 18 j = fullResidualRow18 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1206 + j.val]! = fullResidualRow18 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow18List
    1206 67 j (fullResidualRow18 j) complete_residual_actual_toList full_residual_row18_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
