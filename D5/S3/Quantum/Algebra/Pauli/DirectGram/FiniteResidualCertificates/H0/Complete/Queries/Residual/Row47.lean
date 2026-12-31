/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row47
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row47_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row47.full_residual_row47_query
   digest: Exact full_residual_row47_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow47 : Index → Int :=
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
    1909191108513, (-5793238679826), 1917165061083730887,
    (-3814601590503), (-208867988175), 57128312967,
    6736077602265, (-5201042748462), 5376070811694,
    (-4110970189887), 5834302939905, (-3808959267960),
    (-18039555206211), 2734595986239, 6340329588567,
    6606325889709, 13285275179007, 1348154828280,
    11925268388436, 2438227386855, 12383500516647,
    2740238308782]

def fullResidualRow47List : List Int :=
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
    1909191108513, (-5793238679826), 1917165061083730887,
    (-3814601590503), (-208867988175), 57128312967,
    6736077602265, (-5201042748462), 5376070811694,
    (-4110970189887), 5834302939905, (-3808959267960),
    (-18039555206211), 2734595986239, 6340329588567,
    6606325889709, 13285275179007, 1348154828280,
    11925268388436, 2438227386855, 12383500516647,
    2740238308782]

theorem full_residual_row47_slice :
    (completeResidualFlat.drop 3149).take 67 = fullResidualRow47List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row47_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 47 j = fullResidualRow47 j := by
  change IntegerResidualGenerated.H0.residualNumerators[3149 + j.val]! = fullResidualRow47 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow47List
    3149 67 j (fullResidualRow47 j) complete_residual_actual_toList full_residual_row47_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
