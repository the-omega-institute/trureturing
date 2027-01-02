/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row57
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row57_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row57.full_residual_row57_query
   digest: Exact full_residual_row57_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow57 : Index → Int :=
  ![8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, (-16960758122334), 24526935975256,
    (-3013259529137), 21042373310530, 35785062337024,
    36736413900043, 18946186259572, (-5881508531067),
    4287121706296, (-14525721775565), 591841396861,
    35122345384555, 33774324934636, 18846708451285,
    11075802638160, 22360594705306, 425675668990,
    13860036057868, 12551431343308, 11644365206188,
    (-1092250967951), (-9922072490583), (-11361595608246),
    (-6208270517904), (-4794706717398), 12995244846129,
    3369500103801, 13892677048224, (-9166979457948),
    1909191108513, (-5793238679826), (-18039555206211),
    (-3066796723731), 2516523958494, 3586699805091,
    3874960561446, (-2891921151717), 9022442023140,
    (-518830843128), 6491623588281, (-1612513491186),
    1917165700752092934, (-11209497000834), (-6921414307797),
    (-6347364067176), (-2003738143968), (-11955175074975),
    (-881953163652), (-10384782315468), (-1452337715961),
    (-10622423213820)]

def fullResidualRow57List : List Int :=
  [8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, (-16960758122334), 24526935975256,
    (-3013259529137), 21042373310530, 35785062337024,
    36736413900043, 18946186259572, (-5881508531067),
    4287121706296, (-14525721775565), 591841396861,
    35122345384555, 33774324934636, 18846708451285,
    11075802638160, 22360594705306, 425675668990,
    13860036057868, 12551431343308, 11644365206188,
    (-1092250967951), (-9922072490583), (-11361595608246),
    (-6208270517904), (-4794706717398), 12995244846129,
    3369500103801, 13892677048224, (-9166979457948),
    1909191108513, (-5793238679826), (-18039555206211),
    (-3066796723731), 2516523958494, 3586699805091,
    3874960561446, (-2891921151717), 9022442023140,
    (-518830843128), 6491623588281, (-1612513491186),
    1917165700752092934, (-11209497000834), (-6921414307797),
    (-6347364067176), (-2003738143968), (-11955175074975),
    (-881953163652), (-10384782315468), (-1452337715961),
    (-10622423213820)]

theorem full_residual_row57_slice :
    (completeResidualFlat.drop 3819).take 67 = fullResidualRow57List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row57_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 57 j = fullResidualRow57 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3819 + j.val]! = fullResidualRow57 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow57List
    3819 67 j (fullResidualRow57 j) complete_residual_actual_toList full_residual_row57_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
