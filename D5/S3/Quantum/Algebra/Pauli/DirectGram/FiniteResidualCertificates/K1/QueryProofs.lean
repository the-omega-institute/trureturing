/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryProofs
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite symmetric consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K1/QueryProofs.symmetric
   digest: Exact symmetric prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryGram
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryFactor
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K1.QueryResidual
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.CachedQueries

/- Complete original K1 claims using actual queries and all 40 finite summands. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K1Queries

local instance : NeZero IntegerResidualGenerated.K1.dimension := ⟨by decide⟩

private theorem entry_row00 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 0 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 0 j
  fin_cases j <;> decide +kernel

private theorem entry_row01 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 1 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 1 j
  fin_cases j <;> decide +kernel

private theorem entry_row02 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 2 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 2 j
  fin_cases j <;> decide +kernel

private theorem entry_row03 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 3 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 3 j
  fin_cases j <;> decide +kernel

private theorem entry_row04 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 4 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 4 j
  fin_cases j <;> decide +kernel

private theorem entry_row05 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 5 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 5 j
  fin_cases j <;> decide +kernel

private theorem entry_row06 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 6 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 6 j
  fin_cases j <;> decide +kernel

private theorem entry_row07 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 7 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 7 j
  fin_cases j <;> decide +kernel

private theorem entry_row08 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 8 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 8 j
  fin_cases j <;> decide +kernel

private theorem entry_row09 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 9 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 9 j
  fin_cases j <;> decide +kernel

private theorem entry_row10 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 10 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 10 j
  fin_cases j <;> decide +kernel

private theorem entry_row11 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 11 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 11 j
  fin_cases j <;> decide +kernel

private theorem entry_row12 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 12 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 12 j
  fin_cases j <;> decide +kernel

private theorem entry_row13 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 13 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 13 j
  fin_cases j <;> decide +kernel

private theorem entry_row14 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 14 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 14 j
  fin_cases j <;> decide +kernel

private theorem entry_row15 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 15 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 15 j
  fin_cases j <;> decide +kernel

private theorem entry_row16 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 16 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 16 j
  fin_cases j <;> decide +kernel

private theorem entry_row17 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 17 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 17 j
  fin_cases j <;> decide +kernel

private theorem entry_row18 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 18 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 18 j
  fin_cases j <;> decide +kernel

private theorem entry_row19 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 19 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 19 j
  fin_cases j <;> decide +kernel

private theorem entry_row20 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 20 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 20 j
  fin_cases j <;> decide +kernel

private theorem entry_row21 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 21 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 21 j
  fin_cases j <;> decide +kernel

private theorem entry_row22 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 22 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 22 j
  fin_cases j <;> decide +kernel

private theorem entry_row23 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 23 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 23 j
  fin_cases j <;> decide +kernel

private theorem entry_row24 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 24 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 24 j
  fin_cases j <;> decide +kernel

private theorem entry_row25 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 25 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 25 j
  fin_cases j <;> decide +kernel

private theorem entry_row26 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 26 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 26 j
  fin_cases j <;> decide +kernel

private theorem entry_row27 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 27 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 27 j
  fin_cases j <;> decide +kernel

private theorem entry_row28 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 28 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 28 j
  fin_cases j <;> decide +kernel

private theorem entry_row29 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 29 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 29 j
  fin_cases j <;> decide +kernel

private theorem entry_row30 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 30 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 30 j
  fin_cases j <;> decide +kernel

private theorem entry_row31 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 31 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 31 j
  fin_cases j <;> decide +kernel

private theorem entry_row32 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 32 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 32 j
  fin_cases j <;> decide +kernel

private theorem entry_row33 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 33 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 33 j
  fin_cases j <;> decide +kernel

private theorem entry_row34 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 34 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 34 j
  fin_cases j <;> decide +kernel

private theorem entry_row35 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 35 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 35 j
  fin_cases j <;> decide +kernel

private theorem entry_row36 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 36 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 36 j
  fin_cases j <;> decide +kernel

private theorem entry_row37 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 37 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 37 j
  fin_cases j <;> decide +kernel

private theorem entry_row38 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 38 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 38 j
  fin_cases j <;> decide +kernel

private theorem entry_row39 (j : Index) :
    IntegerResidualGenerated.K1.EntryIdentity 39 j := by
  apply CachedQueries.entry_of_queries (b := IntegerResidualGenerated.K1)
    gramValues factorValues residualValues gram_query factor_query residual_query 39 j
  fin_cases j <;> decide +kernel

theorem entry (i j : Index) : IntegerResidualGenerated.K1.EntryIdentity i j := by
  fin_cases i
  · exact entry_row00 j
  · exact entry_row01 j
  · exact entry_row02 j
  · exact entry_row03 j
  · exact entry_row04 j
  · exact entry_row05 j
  · exact entry_row06 j
  · exact entry_row07 j
  · exact entry_row08 j
  · exact entry_row09 j
  · exact entry_row10 j
  · exact entry_row11 j
  · exact entry_row12 j
  · exact entry_row13 j
  · exact entry_row14 j
  · exact entry_row15 j
  · exact entry_row16 j
  · exact entry_row17 j
  · exact entry_row18 j
  · exact entry_row19 j
  · exact entry_row20 j
  · exact entry_row21 j
  · exact entry_row22 j
  · exact entry_row23 j
  · exact entry_row24 j
  · exact entry_row25 j
  · exact entry_row26 j
  · exact entry_row27 j
  · exact entry_row28 j
  · exact entry_row29 j
  · exact entry_row30 j
  · exact entry_row31 j
  · exact entry_row32 j
  · exact entry_row33 j
  · exact entry_row34 j
  · exact entry_row35 j
  · exact entry_row36 j
  · exact entry_row37 j
  · exact entry_row38 j
  · exact entry_row39 j

private theorem symmetric_row00 (j : Index) :
    IntegerResidualGenerated.K1.rnum 0 j = IntegerResidualGenerated.K1.rnum j 0 := by
  refine (residual_query 0 j).trans
    (Eq.trans ?_ (residual_query j 0).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row01 (j : Index) :
    IntegerResidualGenerated.K1.rnum 1 j = IntegerResidualGenerated.K1.rnum j 1 := by
  refine (residual_query 1 j).trans
    (Eq.trans ?_ (residual_query j 1).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row02 (j : Index) :
    IntegerResidualGenerated.K1.rnum 2 j = IntegerResidualGenerated.K1.rnum j 2 := by
  refine (residual_query 2 j).trans
    (Eq.trans ?_ (residual_query j 2).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row03 (j : Index) :
    IntegerResidualGenerated.K1.rnum 3 j = IntegerResidualGenerated.K1.rnum j 3 := by
  refine (residual_query 3 j).trans
    (Eq.trans ?_ (residual_query j 3).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row04 (j : Index) :
    IntegerResidualGenerated.K1.rnum 4 j = IntegerResidualGenerated.K1.rnum j 4 := by
  refine (residual_query 4 j).trans
    (Eq.trans ?_ (residual_query j 4).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row05 (j : Index) :
    IntegerResidualGenerated.K1.rnum 5 j = IntegerResidualGenerated.K1.rnum j 5 := by
  refine (residual_query 5 j).trans
    (Eq.trans ?_ (residual_query j 5).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row06 (j : Index) :
    IntegerResidualGenerated.K1.rnum 6 j = IntegerResidualGenerated.K1.rnum j 6 := by
  refine (residual_query 6 j).trans
    (Eq.trans ?_ (residual_query j 6).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row07 (j : Index) :
    IntegerResidualGenerated.K1.rnum 7 j = IntegerResidualGenerated.K1.rnum j 7 := by
  refine (residual_query 7 j).trans
    (Eq.trans ?_ (residual_query j 7).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row08 (j : Index) :
    IntegerResidualGenerated.K1.rnum 8 j = IntegerResidualGenerated.K1.rnum j 8 := by
  refine (residual_query 8 j).trans
    (Eq.trans ?_ (residual_query j 8).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row09 (j : Index) :
    IntegerResidualGenerated.K1.rnum 9 j = IntegerResidualGenerated.K1.rnum j 9 := by
  refine (residual_query 9 j).trans
    (Eq.trans ?_ (residual_query j 9).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row10 (j : Index) :
    IntegerResidualGenerated.K1.rnum 10 j = IntegerResidualGenerated.K1.rnum j 10 := by
  refine (residual_query 10 j).trans
    (Eq.trans ?_ (residual_query j 10).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row11 (j : Index) :
    IntegerResidualGenerated.K1.rnum 11 j = IntegerResidualGenerated.K1.rnum j 11 := by
  refine (residual_query 11 j).trans
    (Eq.trans ?_ (residual_query j 11).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row12 (j : Index) :
    IntegerResidualGenerated.K1.rnum 12 j = IntegerResidualGenerated.K1.rnum j 12 := by
  refine (residual_query 12 j).trans
    (Eq.trans ?_ (residual_query j 12).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row13 (j : Index) :
    IntegerResidualGenerated.K1.rnum 13 j = IntegerResidualGenerated.K1.rnum j 13 := by
  refine (residual_query 13 j).trans
    (Eq.trans ?_ (residual_query j 13).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row14 (j : Index) :
    IntegerResidualGenerated.K1.rnum 14 j = IntegerResidualGenerated.K1.rnum j 14 := by
  refine (residual_query 14 j).trans
    (Eq.trans ?_ (residual_query j 14).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row15 (j : Index) :
    IntegerResidualGenerated.K1.rnum 15 j = IntegerResidualGenerated.K1.rnum j 15 := by
  refine (residual_query 15 j).trans
    (Eq.trans ?_ (residual_query j 15).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row16 (j : Index) :
    IntegerResidualGenerated.K1.rnum 16 j = IntegerResidualGenerated.K1.rnum j 16 := by
  refine (residual_query 16 j).trans
    (Eq.trans ?_ (residual_query j 16).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row17 (j : Index) :
    IntegerResidualGenerated.K1.rnum 17 j = IntegerResidualGenerated.K1.rnum j 17 := by
  refine (residual_query 17 j).trans
    (Eq.trans ?_ (residual_query j 17).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row18 (j : Index) :
    IntegerResidualGenerated.K1.rnum 18 j = IntegerResidualGenerated.K1.rnum j 18 := by
  refine (residual_query 18 j).trans
    (Eq.trans ?_ (residual_query j 18).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row19 (j : Index) :
    IntegerResidualGenerated.K1.rnum 19 j = IntegerResidualGenerated.K1.rnum j 19 := by
  refine (residual_query 19 j).trans
    (Eq.trans ?_ (residual_query j 19).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row20 (j : Index) :
    IntegerResidualGenerated.K1.rnum 20 j = IntegerResidualGenerated.K1.rnum j 20 := by
  refine (residual_query 20 j).trans
    (Eq.trans ?_ (residual_query j 20).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row21 (j : Index) :
    IntegerResidualGenerated.K1.rnum 21 j = IntegerResidualGenerated.K1.rnum j 21 := by
  refine (residual_query 21 j).trans
    (Eq.trans ?_ (residual_query j 21).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row22 (j : Index) :
    IntegerResidualGenerated.K1.rnum 22 j = IntegerResidualGenerated.K1.rnum j 22 := by
  refine (residual_query 22 j).trans
    (Eq.trans ?_ (residual_query j 22).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row23 (j : Index) :
    IntegerResidualGenerated.K1.rnum 23 j = IntegerResidualGenerated.K1.rnum j 23 := by
  refine (residual_query 23 j).trans
    (Eq.trans ?_ (residual_query j 23).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row24 (j : Index) :
    IntegerResidualGenerated.K1.rnum 24 j = IntegerResidualGenerated.K1.rnum j 24 := by
  refine (residual_query 24 j).trans
    (Eq.trans ?_ (residual_query j 24).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row25 (j : Index) :
    IntegerResidualGenerated.K1.rnum 25 j = IntegerResidualGenerated.K1.rnum j 25 := by
  refine (residual_query 25 j).trans
    (Eq.trans ?_ (residual_query j 25).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row26 (j : Index) :
    IntegerResidualGenerated.K1.rnum 26 j = IntegerResidualGenerated.K1.rnum j 26 := by
  refine (residual_query 26 j).trans
    (Eq.trans ?_ (residual_query j 26).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row27 (j : Index) :
    IntegerResidualGenerated.K1.rnum 27 j = IntegerResidualGenerated.K1.rnum j 27 := by
  refine (residual_query 27 j).trans
    (Eq.trans ?_ (residual_query j 27).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row28 (j : Index) :
    IntegerResidualGenerated.K1.rnum 28 j = IntegerResidualGenerated.K1.rnum j 28 := by
  refine (residual_query 28 j).trans
    (Eq.trans ?_ (residual_query j 28).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row29 (j : Index) :
    IntegerResidualGenerated.K1.rnum 29 j = IntegerResidualGenerated.K1.rnum j 29 := by
  refine (residual_query 29 j).trans
    (Eq.trans ?_ (residual_query j 29).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row30 (j : Index) :
    IntegerResidualGenerated.K1.rnum 30 j = IntegerResidualGenerated.K1.rnum j 30 := by
  refine (residual_query 30 j).trans
    (Eq.trans ?_ (residual_query j 30).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row31 (j : Index) :
    IntegerResidualGenerated.K1.rnum 31 j = IntegerResidualGenerated.K1.rnum j 31 := by
  refine (residual_query 31 j).trans
    (Eq.trans ?_ (residual_query j 31).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row32 (j : Index) :
    IntegerResidualGenerated.K1.rnum 32 j = IntegerResidualGenerated.K1.rnum j 32 := by
  refine (residual_query 32 j).trans
    (Eq.trans ?_ (residual_query j 32).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row33 (j : Index) :
    IntegerResidualGenerated.K1.rnum 33 j = IntegerResidualGenerated.K1.rnum j 33 := by
  refine (residual_query 33 j).trans
    (Eq.trans ?_ (residual_query j 33).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row34 (j : Index) :
    IntegerResidualGenerated.K1.rnum 34 j = IntegerResidualGenerated.K1.rnum j 34 := by
  refine (residual_query 34 j).trans
    (Eq.trans ?_ (residual_query j 34).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row35 (j : Index) :
    IntegerResidualGenerated.K1.rnum 35 j = IntegerResidualGenerated.K1.rnum j 35 := by
  refine (residual_query 35 j).trans
    (Eq.trans ?_ (residual_query j 35).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row36 (j : Index) :
    IntegerResidualGenerated.K1.rnum 36 j = IntegerResidualGenerated.K1.rnum j 36 := by
  refine (residual_query 36 j).trans
    (Eq.trans ?_ (residual_query j 36).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row37 (j : Index) :
    IntegerResidualGenerated.K1.rnum 37 j = IntegerResidualGenerated.K1.rnum j 37 := by
  refine (residual_query 37 j).trans
    (Eq.trans ?_ (residual_query j 37).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row38 (j : Index) :
    IntegerResidualGenerated.K1.rnum 38 j = IntegerResidualGenerated.K1.rnum j 38 := by
  refine (residual_query 38 j).trans
    (Eq.trans ?_ (residual_query j 38).symm)
  fin_cases j <;> decide +kernel

private theorem symmetric_row39 (j : Index) :
    IntegerResidualGenerated.K1.rnum 39 j = IntegerResidualGenerated.K1.rnum j 39 := by
  refine (residual_query 39 j).trans
    (Eq.trans ?_ (residual_query j 39).symm)
  fin_cases j <;> decide +kernel

theorem symmetric (i j : Index) :
    IntegerResidualGenerated.K1.rnum i j = IntegerResidualGenerated.K1.rnum j i := by
  fin_cases i
  · exact symmetric_row00 j
  · exact symmetric_row01 j
  · exact symmetric_row02 j
  · exact symmetric_row03 j
  · exact symmetric_row04 j
  · exact symmetric_row05 j
  · exact symmetric_row06 j
  · exact symmetric_row07 j
  · exact symmetric_row08 j
  · exact symmetric_row09 j
  · exact symmetric_row10 j
  · exact symmetric_row11 j
  · exact symmetric_row12 j
  · exact symmetric_row13 j
  · exact symmetric_row14 j
  · exact symmetric_row15 j
  · exact symmetric_row16 j
  · exact symmetric_row17 j
  · exact symmetric_row18 j
  · exact symmetric_row19 j
  · exact symmetric_row20 j
  · exact symmetric_row21 j
  · exact symmetric_row22 j
  · exact symmetric_row23 j
  · exact symmetric_row24 j
  · exact symmetric_row25 j
  · exact symmetric_row26 j
  · exact symmetric_row27 j
  · exact symmetric_row28 j
  · exact symmetric_row29 j
  · exact symmetric_row30 j
  · exact symmetric_row31 j
  · exact symmetric_row32 j
  · exact symmetric_row33 j
  · exact symmetric_row34 j
  · exact symmetric_row35 j
  · exact symmetric_row36 j
  · exact symmetric_row37 j
  · exact symmetric_row38 j
  · exact symmetric_row39 j

theorem dominates (i : Index) : IntegerResidualGenerated.K1.RowDominates i := by
  apply CachedQueries.row_of_queries (b := IntegerResidualGenerated.K1)
    residualValues residual_query i
  fin_cases i <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K1Queries
