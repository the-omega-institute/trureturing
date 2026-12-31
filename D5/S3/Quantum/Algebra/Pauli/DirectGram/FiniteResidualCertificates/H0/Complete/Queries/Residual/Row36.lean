/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row36
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row36_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/H0/Complete/Queries/Residual/Row36.full_residual_row36_query
   digest: Exact full_residual_row36_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.RowSliceSupport
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Correspondence.ResidualAll
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.PilotEntryQueries

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

def fullResidualRow36 : Index → Int :=
  ![(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), 9454483268490, (-11114151848514),
    (-17703590857524), (-5567371100148), 5337412813161,
    (-214252963353), 9238358156126, (-5744674061295),
    9665421603981, 4334513853813, 13277012255364,
    7823485693881, 15119043251598, 2622689920235,
    7267249642521, 7756291110360, 4138072695120,
    14909996883288, (-2620151201998), (-12992319809656),
    1917174249035624865, (-1092250967951), (-15211957826208),
    (-9443078927997), (-15671424631863), (-24586685626503),
    (-3745040874432), 15838297938684, 10806468702744,
    8639880113865, 6073778519172, (-1092250967951),
    (-15211957826208), (-9443078927997), (-15671424631863),
    (-24586685626503), (-3745040874432), 15838297938684,
    10806468702744, 8639880113865, 6073778519172,
    (-1092250967951), (-15211957826208), (-9443078927997),
    (-15671424631863), (-24586685626503), (-3745040874432),
    15838297938684, 10806468702744, 8639880113865,
    6073778519172]

def fullResidualRow36List : List Int :=
  [(-12811129236750), (-5052680175686), 3791858840770,
    8893722421870, 23391278771835, 6658945601022,
    2675743879809, (-980657510547), (-5987642861226),
    19712013055020, 12382862301381, 9131872234485,
    (-1196073127095), 7490908313538, (-2896722520185),
    (-3374084479974), 9454483268490, (-11114151848514),
    (-17703590857524), (-5567371100148), 5337412813161,
    (-214252963353), 9238358156126, (-5744674061295),
    9665421603981, 4334513853813, 13277012255364,
    7823485693881, 15119043251598, 2622689920235,
    7267249642521, 7756291110360, 4138072695120,
    14909996883288, (-2620151201998), (-12992319809656),
    1917174249035624865, (-1092250967951), (-15211957826208),
    (-9443078927997), (-15671424631863), (-24586685626503),
    (-3745040874432), 15838297938684, 10806468702744,
    8639880113865, 6073778519172, (-1092250967951),
    (-15211957826208), (-9443078927997), (-15671424631863),
    (-24586685626503), (-3745040874432), 15838297938684,
    10806468702744, 8639880113865, 6073778519172,
    (-1092250967951), (-15211957826208), (-9443078927997),
    (-15671424631863), (-24586685626503), (-3745040874432),
    15838297938684, 10806468702744, 8639880113865,
    6073778519172]

theorem full_residual_row36_slice :
    (completeResidualFlat.drop 2412).take 67 = fullResidualRow36List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row36_query (j : Index) :
    IntegerResidualGenerated.H0.rnum 36 j = fullResidualRow36 j := by
  change IntegerResidualGenerated.H0.residualNumerators[2412 + j.val]! = fullResidualRow36 j
  refine array_entry_of_cached_list_row
    IntegerResidualGenerated.H0.residualNumerators completeResidualFlat fullResidualRow36List
    2412 67 j (fullResidualRow36 j) complete_residual_actual_toList full_residual_row36_slice ?_
  fin_cases j <;> decide +kernel
end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries
