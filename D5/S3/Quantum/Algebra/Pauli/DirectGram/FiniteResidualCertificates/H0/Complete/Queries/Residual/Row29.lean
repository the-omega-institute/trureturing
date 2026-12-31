/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row29
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row29_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row29.full_residual_row29_query
   digest: Exact full_residual_row29_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow29 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), 9454483268490, (-11114151848514),
    (-17703590857524), (-5567371100148), 5337412813161,
    (-214252963353), 9238358156126, 9255394748325,
    (-7510815657267), (-12264341071476), (-2044973383518),
    9523089345440, 11275148402903, 1917197050638793638,
    (-3726561186660), (-11988685001865), (-17493256653015),
    (-7452338199735), 19800491494212, 14514752999604,
    2622689920235, 18846708451285, (-2004979393131),
    2337112769277, (-3740341547085), (-14172329010840),
    (-11066931187884), (-652786374162), 7750072620147,
    14642125559568, 7088055446043, 18846708451285,
    (-2004979393131), 2337112769277, (-3740341547085),
    (-14172329010840), (-11066931187884), (-652786374162),
    7750072620147, 14642125559568, 7088055446043,
    18846708451285, (-2004979393131), 2337112769277,
    (-3740341547085), (-14172329010840), (-11066931187884),
    (-652786374162), 7750072620147, 14642125559568,
    7088055446043]

def fullResidualRow29List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), 9454483268490, (-11114151848514),
    (-17703590857524), (-5567371100148), 5337412813161,
    (-214252963353), 9238358156126, 9255394748325,
    (-7510815657267), (-12264341071476), (-2044973383518),
    9523089345440, 11275148402903, 1917197050638793638,
    (-3726561186660), (-11988685001865), (-17493256653015),
    (-7452338199735), 19800491494212, 14514752999604,
    2622689920235, 18846708451285, (-2004979393131),
    2337112769277, (-3740341547085), (-14172329010840),
    (-11066931187884), (-652786374162), 7750072620147,
    14642125559568, 7088055446043, 18846708451285,
    (-2004979393131), 2337112769277, (-3740341547085),
    (-14172329010840), (-11066931187884), (-652786374162),
    7750072620147, 14642125559568, 7088055446043,
    18846708451285, (-2004979393131), 2337112769277,
    (-3740341547085), (-14172329010840), (-11066931187884),
    (-652786374162), 7750072620147, 14642125559568,
    7088055446043]

theorem full_residual_row29_slice :
    (completeResidualFlat.drop 1943).take 67 = fullResidualRow29List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row29_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 29 j = fullResidualRow29 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1943 + j.val]! = fullResidualRow29 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow29List
    1943 67 j (fullResidualRow29 j) complete_residual_actual_toList full_residual_row29_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
