/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows24
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows24.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_gram_symmetric_row24
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row24 (j : Index) :
    IntegerResidualGenerated.H0.gnum 24 j = IntegerResidualGenerated.H0.gnum j 24 := by
  refine (complete_gram_query 24 j).trans
    (Eq.trans ?_ (complete_gram_query j 24).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row24 (j : Index) :
    IntegerResidualGenerated.H0.rnum 24 j = IntegerResidualGenerated.H0.rnum j 24 := by
  refine (complete_residual_query 24 j).trans
    (Eq.trans ?_ (complete_residual_query j 24).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row25 (j : Index) :
    IntegerResidualGenerated.H0.gnum 25 j = IntegerResidualGenerated.H0.gnum j 25 := by
  refine (complete_gram_query 25 j).trans
    (Eq.trans ?_ (complete_gram_query j 25).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row25 (j : Index) :
    IntegerResidualGenerated.H0.rnum 25 j = IntegerResidualGenerated.H0.rnum j 25 := by
  refine (complete_residual_query 25 j).trans
    (Eq.trans ?_ (complete_residual_query j 25).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row26 (j : Index) :
    IntegerResidualGenerated.H0.gnum 26 j = IntegerResidualGenerated.H0.gnum j 26 := by
  refine (complete_gram_query 26 j).trans
    (Eq.trans ?_ (complete_gram_query j 26).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row26 (j : Index) :
    IntegerResidualGenerated.H0.rnum 26 j = IntegerResidualGenerated.H0.rnum j 26 := by
  refine (complete_residual_query 26 j).trans
    (Eq.trans ?_ (complete_residual_query j 26).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row27 (j : Index) :
    IntegerResidualGenerated.H0.gnum 27 j = IntegerResidualGenerated.H0.gnum j 27 := by
  refine (complete_gram_query 27 j).trans
    (Eq.trans ?_ (complete_gram_query j 27).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row27 (j : Index) :
    IntegerResidualGenerated.H0.rnum 27 j = IntegerResidualGenerated.H0.rnum j 27 := by
  refine (complete_residual_query 27 j).trans
    (Eq.trans ?_ (complete_residual_query j 27).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row28 (j : Index) :
    IntegerResidualGenerated.H0.gnum 28 j = IntegerResidualGenerated.H0.gnum j 28 := by
  refine (complete_gram_query 28 j).trans
    (Eq.trans ?_ (complete_gram_query j 28).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row28 (j : Index) :
    IntegerResidualGenerated.H0.rnum 28 j = IntegerResidualGenerated.H0.rnum j 28 := by
  refine (complete_residual_query 28 j).trans
    (Eq.trans ?_ (complete_residual_query j 28).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row29 (j : Index) :
    IntegerResidualGenerated.H0.gnum 29 j = IntegerResidualGenerated.H0.gnum j 29 := by
  refine (complete_gram_query 29 j).trans
    (Eq.trans ?_ (complete_gram_query j 29).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row29 (j : Index) :
    IntegerResidualGenerated.H0.rnum 29 j = IntegerResidualGenerated.H0.rnum j 29 := by
  refine (complete_residual_query 29 j).trans
    (Eq.trans ?_ (complete_residual_query j 29).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row30 (j : Index) :
    IntegerResidualGenerated.H0.gnum 30 j = IntegerResidualGenerated.H0.gnum j 30 := by
  refine (complete_gram_query 30 j).trans
    (Eq.trans ?_ (complete_gram_query j 30).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row30 (j : Index) :
    IntegerResidualGenerated.H0.rnum 30 j = IntegerResidualGenerated.H0.rnum j 30 := by
  refine (complete_residual_query 30 j).trans
    (Eq.trans ?_ (complete_residual_query j 30).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row31 (j : Index) :
    IntegerResidualGenerated.H0.gnum 31 j = IntegerResidualGenerated.H0.gnum j 31 := by
  refine (complete_gram_query 31 j).trans
    (Eq.trans ?_ (complete_gram_query j 31).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row31 (j : Index) :
    IntegerResidualGenerated.H0.rnum 31 j = IntegerResidualGenerated.H0.rnum j 31 := by
  refine (complete_residual_query 31 j).trans
    (Eq.trans ?_ (complete_residual_query j 31).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row24 (j : Index) :
    IntegerResidualGenerated.K0.gnum 24 j = IntegerResidualGenerated.K0.gnum j 24 := by
  refine (complete_gram_query 24 j).trans
    (Eq.trans ?_ (complete_gram_query j 24).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row24 (j : Index) :
    IntegerResidualGenerated.K0.rnum 24 j = IntegerResidualGenerated.K0.rnum j 24 := by
  refine (complete_residual_query 24 j).trans
    (Eq.trans ?_ (complete_residual_query j 24).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row25 (j : Index) :
    IntegerResidualGenerated.K0.gnum 25 j = IntegerResidualGenerated.K0.gnum j 25 := by
  refine (complete_gram_query 25 j).trans
    (Eq.trans ?_ (complete_gram_query j 25).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row25 (j : Index) :
    IntegerResidualGenerated.K0.rnum 25 j = IntegerResidualGenerated.K0.rnum j 25 := by
  refine (complete_residual_query 25 j).trans
    (Eq.trans ?_ (complete_residual_query j 25).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row26 (j : Index) :
    IntegerResidualGenerated.K0.gnum 26 j = IntegerResidualGenerated.K0.gnum j 26 := by
  refine (complete_gram_query 26 j).trans
    (Eq.trans ?_ (complete_gram_query j 26).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row26 (j : Index) :
    IntegerResidualGenerated.K0.rnum 26 j = IntegerResidualGenerated.K0.rnum j 26 := by
  refine (complete_residual_query 26 j).trans
    (Eq.trans ?_ (complete_residual_query j 26).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row27 (j : Index) :
    IntegerResidualGenerated.K0.gnum 27 j = IntegerResidualGenerated.K0.gnum j 27 := by
  refine (complete_gram_query 27 j).trans
    (Eq.trans ?_ (complete_gram_query j 27).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row27 (j : Index) :
    IntegerResidualGenerated.K0.rnum 27 j = IntegerResidualGenerated.K0.rnum j 27 := by
  refine (complete_residual_query 27 j).trans
    (Eq.trans ?_ (complete_residual_query j 27).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row28 (j : Index) :
    IntegerResidualGenerated.K0.gnum 28 j = IntegerResidualGenerated.K0.gnum j 28 := by
  refine (complete_gram_query 28 j).trans
    (Eq.trans ?_ (complete_gram_query j 28).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row28 (j : Index) :
    IntegerResidualGenerated.K0.rnum 28 j = IntegerResidualGenerated.K0.rnum j 28 := by
  refine (complete_residual_query 28 j).trans
    (Eq.trans ?_ (complete_residual_query j 28).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row29 (j : Index) :
    IntegerResidualGenerated.K0.gnum 29 j = IntegerResidualGenerated.K0.gnum j 29 := by
  refine (complete_gram_query 29 j).trans
    (Eq.trans ?_ (complete_gram_query j 29).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row29 (j : Index) :
    IntegerResidualGenerated.K0.rnum 29 j = IntegerResidualGenerated.K0.rnum j 29 := by
  refine (complete_residual_query 29 j).trans
    (Eq.trans ?_ (complete_residual_query j 29).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row30 (j : Index) :
    IntegerResidualGenerated.K0.gnum 30 j = IntegerResidualGenerated.K0.gnum j 30 := by
  refine (complete_gram_query 30 j).trans
    (Eq.trans ?_ (complete_gram_query j 30).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row30 (j : Index) :
    IntegerResidualGenerated.K0.rnum 30 j = IntegerResidualGenerated.K0.rnum j 30 := by
  refine (complete_residual_query 30 j).trans
    (Eq.trans ?_ (complete_residual_query j 30).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row31 (j : Index) :
    IntegerResidualGenerated.K0.gnum 31 j = IntegerResidualGenerated.K0.gnum j 31 := by
  refine (complete_gram_query 31 j).trans
    (Eq.trans ?_ (complete_gram_query j 31).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row31 (j : Index) :
    IntegerResidualGenerated.K0.rnum 31 j = IntegerResidualGenerated.K0.rnum j 31 := by
  refine (complete_residual_query 31 j).trans
    (Eq.trans ?_ (complete_residual_query j 31).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
