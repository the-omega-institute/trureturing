/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row08
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row08_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row08.full_residual_row08_query
   digest: Exact full_residual_row08_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow08 : Index → Int :=
  ![(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 70637715142434, (-51141367220031),
    (-48520640159442), (-25062377540805), 7219907173416595680,
    (-48896677700750), (-36165488827556), (-22057250990753),
    104023945371555, (-50432046182100), (-37700857308906),
    (-23592619472103), 56198996944695, 5361184451997,
    35072817355719, (-2235280204278), (-61164289285011),
    (-67938554636876), (-69473923118226), 56198996944695,
    5361184451997, 35072817355719, (-2235280204278),
    (-61164289285011), (-67938554636876), (-69473923118226),
    56198996944695, 5361184451997, 35072817355719,
    (-2235280204278), (-61164289285011), (-67938554636876),
    (-69473923118226), 56198996944695, 5361184451997,
    35072817355719, (-2235280204278), (-61164289285011),
    (-67938554636876), (-69473923118226), (-11648427461451),
    (-11648427461451), (-11648427461451), 56198996944695,
    5361184451997, 35072817355719, (-2235280204278),
    (-61164289285011), (-67938554636876), (-69473923118226),
    (-11648427461451), (-11648427461451), (-11648427461451),
    56198996944695, 5361184451997, 35072817355719,
    (-2235280204278), (-61164289285011), (-67938554636876),
    (-69473923118226), (-11648427461451), (-11648427461451),
    (-11648427461451)]

def fullResidualRow08List : List Int :=
  [(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 70637715142434, (-51141367220031),
    (-48520640159442), (-25062377540805), 7219907173416595680,
    (-48896677700750), (-36165488827556), (-22057250990753),
    104023945371555, (-50432046182100), (-37700857308906),
    (-23592619472103), 56198996944695, 5361184451997,
    35072817355719, (-2235280204278), (-61164289285011),
    (-67938554636876), (-69473923118226), 56198996944695,
    5361184451997, 35072817355719, (-2235280204278),
    (-61164289285011), (-67938554636876), (-69473923118226),
    56198996944695, 5361184451997, 35072817355719,
    (-2235280204278), (-61164289285011), (-67938554636876),
    (-69473923118226), 56198996944695, 5361184451997,
    35072817355719, (-2235280204278), (-61164289285011),
    (-67938554636876), (-69473923118226), (-11648427461451),
    (-11648427461451), (-11648427461451), 56198996944695,
    5361184451997, 35072817355719, (-2235280204278),
    (-61164289285011), (-67938554636876), (-69473923118226),
    (-11648427461451), (-11648427461451), (-11648427461451),
    56198996944695, 5361184451997, 35072817355719,
    (-2235280204278), (-61164289285011), (-67938554636876),
    (-69473923118226), (-11648427461451), (-11648427461451),
    (-11648427461451)]

theorem full_residual_row08_slice :
    (completeResidualFlat.drop 536).take 67 = fullResidualRow08List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row08_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 8 j = fullResidualRow08 j := by
  change IntegerResidualGenerated.K0.residualNumerators[536 + j.val]! = fullResidualRow08 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow08List
    536 67 j (fullResidualRow08 j) complete_residual_actual_toList full_residual_row08_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
