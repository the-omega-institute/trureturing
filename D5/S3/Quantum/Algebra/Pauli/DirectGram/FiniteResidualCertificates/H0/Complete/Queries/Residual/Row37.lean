/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row37
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row37_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row37.full_residual_row37_query
   digest: Exact full_residual_row37_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow37 : Index → Int :=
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
    (-1092250967951), 1917159352383854865, 9035570398866,
    10004205528900, 8422014314439, 10668513758199,
    (-4112912314500), 6242954333055, 6600054108516,
    14936851198137, 3213736491834, (-9922072490583),
    3242554556787, 4211189686821, 2628998472360,
    4875497916120, (-9905928156579), 449938490976,
    807038266437, 9143835356058, (-2579279350245),
    (-9922072490583), 3242554556787, 4211189686821,
    2628998472360, 4875497916120, (-9905928156579),
    449938490976, 807038266437, 9143835356058,
    (-2579279350245)]

def fullResidualRow37List : List Int :=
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
    (-1092250967951), 1917159352383854865, 9035570398866,
    10004205528900, 8422014314439, 10668513758199,
    (-4112912314500), 6242954333055, 6600054108516,
    14936851198137, 3213736491834, (-9922072490583),
    3242554556787, 4211189686821, 2628998472360,
    4875497916120, (-9905928156579), 449938490976,
    807038266437, 9143835356058, (-2579279350245),
    (-9922072490583), 3242554556787, 4211189686821,
    2628998472360, 4875497916120, (-9905928156579),
    449938490976, 807038266437, 9143835356058,
    (-2579279350245)]

theorem full_residual_row37_slice :
    (completeResidualFlat.drop 2479).take 67 = fullResidualRow37List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row37_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 37 j = fullResidualRow37 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2479 + j.val]! = fullResidualRow37 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow37List
    2479 67 j (fullResidualRow37 j) complete_residual_actual_toList full_residual_row37_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
