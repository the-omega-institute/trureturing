/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row24
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row24_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row24.full_residual_row24_query
   digest: Exact full_residual_row24_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow24 : Index → Int :=
  ![(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-4501756376172), (-22666785822813),
    (-58844080852623), (-40404795050169), (-6775630740846),
    (-18264780405531), 13472460890163, (-55108685906318),
    7219752809738750721, (-13765000647684), (-644767086612),
    31908266985969, 19470330852489, 46115726163111,
    (-73187651613285), 49181456625576, (-11010182378877),
    2110051182195, 63014261645016, 50576325511536,
    77221720822158, 14003317710954, 11987693137332,
    (-47057199030666), (-58082687653518), 8935312925817,
    (-7351765765110), (-19260434779506), 12240565462719,
    (-8131323391983), 22974671267064, 14003317710954,
    11987693137332, (-47057199030666), (-58082687653518),
    8935312925817, (-7351765765110), (-19260434779506),
    12240565462719, (-8131323391983), 22974671267064,
    14003317710954, 11987693137332, (-47057199030666),
    (-58082687653518), 8935312925817, (-7351765765110),
    (-19260434779506), 12240565462719, (-8131323391983),
    22974671267064]

def fullResidualRow24List : List Int :=
  [(-5611028577264), (-53237364063356), 17619252667632,
    (-24282865869768), (-65960158962852), 32000716179234,
    (-17554506357564), 9945681197166, 5361184451997,
    35882809780653, (-48392106179274), (-10813794175206),
    (-1528370570529), 31631605284609, (-32016643027281),
    (-2704790613888), (-4501756376172), (-22666785822813),
    (-58844080852623), (-40404795050169), (-6775630740846),
    (-18264780405531), 13472460890163, (-55108685906318),
    7219752809738750721, (-13765000647684), (-644767086612),
    31908266985969, 19470330852489, 46115726163111,
    (-73187651613285), 49181456625576, (-11010182378877),
    2110051182195, 63014261645016, 50576325511536,
    77221720822158, 14003317710954, 11987693137332,
    (-47057199030666), (-58082687653518), 8935312925817,
    (-7351765765110), (-19260434779506), 12240565462719,
    (-8131323391983), 22974671267064, 14003317710954,
    11987693137332, (-47057199030666), (-58082687653518),
    8935312925817, (-7351765765110), (-19260434779506),
    12240565462719, (-8131323391983), 22974671267064,
    14003317710954, 11987693137332, (-47057199030666),
    (-58082687653518), 8935312925817, (-7351765765110),
    (-19260434779506), 12240565462719, (-8131323391983),
    22974671267064]

theorem full_residual_row24_slice :
    (completeResidualFlat.drop 1608).take 67 = fullResidualRow24List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row24_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 24 j = fullResidualRow24 j := by
  change IntegerResidualGenerated.K0.residualNumerators[1608 + j.val]! = fullResidualRow24 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow24List
    1608 67 j (fullResidualRow24 j) complete_residual_actual_toList full_residual_row24_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
