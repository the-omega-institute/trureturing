/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows00
   generality: I
   mirror-B: none(waiver:Unchanged exact prerequisites consumed by Consumer.degree_two_quantitative; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; no empirical evidence is asserted.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/Paired/Complete/Symmetry/Rows00.PauliDirectGramDraft.FiniteResidualCertificates.H0Queries.complete_gram_symmetric_row00
   digest: Unchanged exact prerequisite statements and proofs grouped within their existing domain. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.H0.Complete.Queries.Residual.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Gram.All
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Queries.Residual.All

/- Complete actual H0 certificate source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

local instance : NeZero IntegerResidualGenerated.H0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row00 (j : Index) :
    IntegerResidualGenerated.H0.gnum 0 j = IntegerResidualGenerated.H0.gnum j 0 := by
  refine (complete_gram_query 0 j).trans
    (Eq.trans ?_ (complete_gram_query j 0).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row00 (j : Index) :
    IntegerResidualGenerated.H0.rnum 0 j = IntegerResidualGenerated.H0.rnum j 0 := by
  refine (complete_residual_query 0 j).trans
    (Eq.trans ?_ (complete_residual_query j 0).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row01 (j : Index) :
    IntegerResidualGenerated.H0.gnum 1 j = IntegerResidualGenerated.H0.gnum j 1 := by
  refine (complete_gram_query 1 j).trans
    (Eq.trans ?_ (complete_gram_query j 1).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row01 (j : Index) :
    IntegerResidualGenerated.H0.rnum 1 j = IntegerResidualGenerated.H0.rnum j 1 := by
  refine (complete_residual_query 1 j).trans
    (Eq.trans ?_ (complete_residual_query j 1).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row02 (j : Index) :
    IntegerResidualGenerated.H0.gnum 2 j = IntegerResidualGenerated.H0.gnum j 2 := by
  refine (complete_gram_query 2 j).trans
    (Eq.trans ?_ (complete_gram_query j 2).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row02 (j : Index) :
    IntegerResidualGenerated.H0.rnum 2 j = IntegerResidualGenerated.H0.rnum j 2 := by
  refine (complete_residual_query 2 j).trans
    (Eq.trans ?_ (complete_residual_query j 2).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row03 (j : Index) :
    IntegerResidualGenerated.H0.gnum 3 j = IntegerResidualGenerated.H0.gnum j 3 := by
  refine (complete_gram_query 3 j).trans
    (Eq.trans ?_ (complete_gram_query j 3).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row03 (j : Index) :
    IntegerResidualGenerated.H0.rnum 3 j = IntegerResidualGenerated.H0.rnum j 3 := by
  refine (complete_residual_query 3 j).trans
    (Eq.trans ?_ (complete_residual_query j 3).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row04 (j : Index) :
    IntegerResidualGenerated.H0.gnum 4 j = IntegerResidualGenerated.H0.gnum j 4 := by
  refine (complete_gram_query 4 j).trans
    (Eq.trans ?_ (complete_gram_query j 4).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row04 (j : Index) :
    IntegerResidualGenerated.H0.rnum 4 j = IntegerResidualGenerated.H0.rnum j 4 := by
  refine (complete_residual_query 4 j).trans
    (Eq.trans ?_ (complete_residual_query j 4).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row05 (j : Index) :
    IntegerResidualGenerated.H0.gnum 5 j = IntegerResidualGenerated.H0.gnum j 5 := by
  refine (complete_gram_query 5 j).trans
    (Eq.trans ?_ (complete_gram_query j 5).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row05 (j : Index) :
    IntegerResidualGenerated.H0.rnum 5 j = IntegerResidualGenerated.H0.rnum j 5 := by
  refine (complete_residual_query 5 j).trans
    (Eq.trans ?_ (complete_residual_query j 5).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row06 (j : Index) :
    IntegerResidualGenerated.H0.gnum 6 j = IntegerResidualGenerated.H0.gnum j 6 := by
  refine (complete_gram_query 6 j).trans
    (Eq.trans ?_ (complete_gram_query j 6).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row06 (j : Index) :
    IntegerResidualGenerated.H0.rnum 6 j = IntegerResidualGenerated.H0.rnum j 6 := by
  refine (complete_residual_query 6 j).trans
    (Eq.trans ?_ (complete_residual_query j 6).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row07 (j : Index) :
    IntegerResidualGenerated.H0.gnum 7 j = IntegerResidualGenerated.H0.gnum j 7 := by
  refine (complete_gram_query 7 j).trans
    (Eq.trans ?_ (complete_gram_query j 7).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row07 (j : Index) :
    IntegerResidualGenerated.H0.rnum 7 j = IntegerResidualGenerated.H0.rnum j 7 := by
  refine (complete_residual_query 7 j).trans
    (Eq.trans ?_ (complete_residual_query j 7).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.H0Queries

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

theorem complete_gram_symmetric_row00 (j : Index) :
    IntegerResidualGenerated.K0.gnum 0 j = IntegerResidualGenerated.K0.gnum j 0 := by
  refine (complete_gram_query 0 j).trans
    (Eq.trans ?_ (complete_gram_query j 0).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row00 (j : Index) :
    IntegerResidualGenerated.K0.rnum 0 j = IntegerResidualGenerated.K0.rnum j 0 := by
  refine (complete_residual_query 0 j).trans
    (Eq.trans ?_ (complete_residual_query j 0).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row01 (j : Index) :
    IntegerResidualGenerated.K0.gnum 1 j = IntegerResidualGenerated.K0.gnum j 1 := by
  refine (complete_gram_query 1 j).trans
    (Eq.trans ?_ (complete_gram_query j 1).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row01 (j : Index) :
    IntegerResidualGenerated.K0.rnum 1 j = IntegerResidualGenerated.K0.rnum j 1 := by
  refine (complete_residual_query 1 j).trans
    (Eq.trans ?_ (complete_residual_query j 1).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row02 (j : Index) :
    IntegerResidualGenerated.K0.gnum 2 j = IntegerResidualGenerated.K0.gnum j 2 := by
  refine (complete_gram_query 2 j).trans
    (Eq.trans ?_ (complete_gram_query j 2).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row02 (j : Index) :
    IntegerResidualGenerated.K0.rnum 2 j = IntegerResidualGenerated.K0.rnum j 2 := by
  refine (complete_residual_query 2 j).trans
    (Eq.trans ?_ (complete_residual_query j 2).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row03 (j : Index) :
    IntegerResidualGenerated.K0.gnum 3 j = IntegerResidualGenerated.K0.gnum j 3 := by
  refine (complete_gram_query 3 j).trans
    (Eq.trans ?_ (complete_gram_query j 3).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row03 (j : Index) :
    IntegerResidualGenerated.K0.rnum 3 j = IntegerResidualGenerated.K0.rnum j 3 := by
  refine (complete_residual_query 3 j).trans
    (Eq.trans ?_ (complete_residual_query j 3).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row04 (j : Index) :
    IntegerResidualGenerated.K0.gnum 4 j = IntegerResidualGenerated.K0.gnum j 4 := by
  refine (complete_gram_query 4 j).trans
    (Eq.trans ?_ (complete_gram_query j 4).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row04 (j : Index) :
    IntegerResidualGenerated.K0.rnum 4 j = IntegerResidualGenerated.K0.rnum j 4 := by
  refine (complete_residual_query 4 j).trans
    (Eq.trans ?_ (complete_residual_query j 4).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row05 (j : Index) :
    IntegerResidualGenerated.K0.gnum 5 j = IntegerResidualGenerated.K0.gnum j 5 := by
  refine (complete_gram_query 5 j).trans
    (Eq.trans ?_ (complete_gram_query j 5).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row05 (j : Index) :
    IntegerResidualGenerated.K0.rnum 5 j = IntegerResidualGenerated.K0.rnum j 5 := by
  refine (complete_residual_query 5 j).trans
    (Eq.trans ?_ (complete_residual_query j 5).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row06 (j : Index) :
    IntegerResidualGenerated.K0.gnum 6 j = IntegerResidualGenerated.K0.gnum j 6 := by
  refine (complete_gram_query 6 j).trans
    (Eq.trans ?_ (complete_gram_query j 6).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row06 (j : Index) :
    IntegerResidualGenerated.K0.rnum 6 j = IntegerResidualGenerated.K0.rnum j 6 := by
  refine (complete_residual_query 6 j).trans
    (Eq.trans ?_ (complete_residual_query j 6).symm)
  fin_cases j <;> decide +kernel

theorem complete_gram_symmetric_row07 (j : Index) :
    IntegerResidualGenerated.K0.gnum 7 j = IntegerResidualGenerated.K0.gnum j 7 := by
  refine (complete_gram_query 7 j).trans
    (Eq.trans ?_ (complete_gram_query j 7).symm)
  fin_cases j <;> decide +kernel

theorem complete_residual_symmetric_row07 (j : Index) :
    IntegerResidualGenerated.K0.rnum 7 j = IntegerResidualGenerated.K0.rnum j 7 := by
  refine (complete_residual_query 7 j).trans
    (Eq.trans ?_ (complete_residual_query j 7).symm)
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
