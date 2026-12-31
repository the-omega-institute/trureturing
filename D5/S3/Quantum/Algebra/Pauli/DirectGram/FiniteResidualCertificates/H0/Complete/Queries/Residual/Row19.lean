/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row19
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row19_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row19.full_residual_row19_query
   digest: Exact full_residual_row19_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow19 : Index → Int :=
  ![(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), 10861740778185, (-19516110022024),
    (-15823072837759), 1917199223009660733, (-15797196112191),
    (-16683242057547), (-18790012058025), (-7241482729221),
    1061872449066, (-2018944939869), 15026025624137,
    (-2574555154314), (-3460601099670), (-5567371100148),
    (-7241482729221), 1061872449066, (-2018944939869),
    15026025624137, (-2574555154314), (-3460601099670),
    (-5567371100148), 21042373310530, 21086853229728,
    (-6698632805007), 4230295814823, 5064561255897,
    4178515310541, 2071745310063, 1285687888134,
    (-13454477192013), (-13454477192013), 21042373310530,
    21086853229728, (-6698632805007), 4230295814823,
    5064561255897, 4178515310541, 2071745310063,
    1285687888134, (-13454477192013), (-13454477192013),
    21042373310530, 21086853229728, (-6698632805007),
    4230295814823, 5064561255897, 4178515310541,
    2071745310063, 1285687888134, (-13454477192013),
    (-13454477192013)]

def fullResidualRow19List : List Int :=
  [(-12811129236750), (-5084096705142), 8574718073610,
    10905635095080, (-5088326693879), (-11512072667667),
    (-663966580563), (-20643119111394), (-7928347471616),
    (-4106019147516), 7643276855643, (-8468313766692),
    (-1212246661340), (-7225123040421), 8258832580713,
    (-8873247707103), 10861740778185, (-19516110022024),
    (-15823072837759), 1917199223009660733, (-15797196112191),
    (-16683242057547), (-18790012058025), (-7241482729221),
    1061872449066, (-2018944939869), 15026025624137,
    (-2574555154314), (-3460601099670), (-5567371100148),
    (-7241482729221), 1061872449066, (-2018944939869),
    15026025624137, (-2574555154314), (-3460601099670),
    (-5567371100148), 21042373310530, 21086853229728,
    (-6698632805007), 4230295814823, 5064561255897,
    4178515310541, 2071745310063, 1285687888134,
    (-13454477192013), (-13454477192013), 21042373310530,
    21086853229728, (-6698632805007), 4230295814823,
    5064561255897, 4178515310541, 2071745310063,
    1285687888134, (-13454477192013), (-13454477192013),
    21042373310530, 21086853229728, (-6698632805007),
    4230295814823, 5064561255897, 4178515310541,
    2071745310063, 1285687888134, (-13454477192013),
    (-13454477192013)]

theorem full_residual_row19_slice :
    (completeResidualFlat.drop 1273).take 67 = fullResidualRow19List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row19_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 19 j = fullResidualRow19 j := by
  change IntegerResidualGenerated.H0.residualNumerators[1273 + j.val]! = fullResidualRow19 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow19List
    1273 67 j (fullResidualRow19 j) complete_residual_actual_toList full_residual_row19_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
