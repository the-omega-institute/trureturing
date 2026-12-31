/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row23
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row23_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row23.full_residual_row23_query
   digest: Exact full_residual_row23_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow23 : Index → Int :=
  ![8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, 7404227017506, (-10113796840602),
    (-25235311364289), (-7241482729221), 17845195884633,
    4384840167396, (-7336643000856), 1917171678814875054,
    19248101348058, 3623005223706, 21209865768102,
    31733224846620, 21865489076871, 9255394748325,
    (-825588339114), 4248032538438, (-11377063585914),
    6209796958482, 16733156037000, 6865420267251,
    (-5744674061295), (-5881508531067), 13890753452290,
    6444542239993, 4683006457987, 13013781619267,
    4510862897398, 11732809522720, 19647393582648,
    22996217799852, 7996148990232, (-5881508531067),
    13890753452290, 6444542239993, 4683006457987,
    13013781619267, 4510862897398, 11732809522720,
    19647393582648, 22996217799852, 7996148990232,
    (-5881508531067), 13890753452290, 6444542239993,
    4683006457987, 13013781619267, 4510862897398,
    11732809522720, 19647393582648, 22996217799852,
    7996148990232]

def fullResidualRow23List : List Int :=
  [8343964766775, (-7262953463220), 11558546181156,
    (-9346724720502), (-7525709694672), (-435684396290),
    8061912175603, 8828190574489, 514193482491,
    (-265285488611), 13081690795888, 14799987943741,
    (-1179492556125), 818086452469, 12159733758601,
    19533169938139, 7404227017506, (-10113796840602),
    (-25235311364289), (-7241482729221), 17845195884633,
    4384840167396, (-7336643000856), 1917171678814875054,
    19248101348058, 3623005223706, 21209865768102,
    31733224846620, 21865489076871, 9255394748325,
    (-825588339114), 4248032538438, (-11377063585914),
    6209796958482, 16733156037000, 6865420267251,
    (-5744674061295), (-5881508531067), 13890753452290,
    6444542239993, 4683006457987, 13013781619267,
    4510862897398, 11732809522720, 19647393582648,
    22996217799852, 7996148990232, (-5881508531067),
    13890753452290, 6444542239993, 4683006457987,
    13013781619267, 4510862897398, 11732809522720,
    19647393582648, 22996217799852, 7996148990232,
    (-5881508531067), 13890753452290, 6444542239993,
    4683006457987, 13013781619267, 4510862897398,
    11732809522720, 19647393582648, 22996217799852,
    7996148990232]

theorem full_residual_row23_slice :
    (completeResidualFlat.drop 1541).take 67 = fullResidualRow23List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row23_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 23 j = fullResidualRow23 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1541 + j.val]! = fullResidualRow23 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow23List
    1541 67 j (fullResidualRow23 j) complete_residual_actual_toList full_residual_row23_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
