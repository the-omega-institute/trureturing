/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row12
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite full_residual_row12_query consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteResidualCertificates/K0/Complete/Queries/Residual/Row12.full_residual_row12_query
   digest: Exact full_residual_row12_query prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteResidualCertificates.K0.Complete.Correspondence.ResidualAll

/-! Complete K0 source; new obligations remain PENDING_KERNEL. -/

open scoped BigOperators

namespace PauliDirectGramDraft.FiniteResidualCertificates.K0Queries

local instance : NeZero IntegerResidualGenerated.K0.dimension := ⟨by decide⟩

def fullResidualRow12 : Index → Int :=
  ![(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 70637715142434, (-51141367220031),
    (-48520640159442), (-25062377540805), 104023945371555,
    (-84044587415679), (-78314888925603), (-72962567970237),
    7219789807602664908, (-52633574447366), (-44335037405252),
    (-33944773290032), 96096913717068, (-1528370570529),
    31687292521467, (-5709268917099), (-25887640913343),
    (-27731830849371), (-25703850036458), 96096913717068,
    (-1528370570529), 31687292521467, (-5709268917099),
    (-25887640913343), (-27731830849371), (-25703850036458),
    96096913717068, (-1528370570529), 31687292521467,
    (-5709268917099), (-25887640913343), (-27731830849371),
    (-25703850036458), 96096913717068, (-1528370570529),
    31687292521467, (-5709268917099), (-25887640913343),
    (-27731830849371), (-25703850036458), (-28129407595839),
    (-28129407595839), (-28129407595839), 96096913717068,
    (-1528370570529), 31687292521467, (-5709268917099),
    (-25887640913343), (-27731830849371), (-25703850036458),
    (-28129407595839), (-28129407595839), (-28129407595839),
    96096913717068, (-1528370570529), 31687292521467,
    (-5709268917099), (-25887640913343), (-27731830849371),
    (-25703850036458), (-28129407595839), (-28129407595839),
    (-28129407595839)]

def fullResidualRow12List : List Int :=
  [(-24352614138204), 113057914898907, 45407645560233,
    112730873621553, 70637715142434, (-51141367220031),
    (-48520640159442), (-25062377540805), 104023945371555,
    (-84044587415679), (-78314888925603), (-72962567970237),
    7219789807602664908, (-52633574447366), (-44335037405252),
    (-33944773290032), 96096913717068, (-1528370570529),
    31687292521467, (-5709268917099), (-25887640913343),
    (-27731830849371), (-25703850036458), 96096913717068,
    (-1528370570529), 31687292521467, (-5709268917099),
    (-25887640913343), (-27731830849371), (-25703850036458),
    96096913717068, (-1528370570529), 31687292521467,
    (-5709268917099), (-25887640913343), (-27731830849371),
    (-25703850036458), 96096913717068, (-1528370570529),
    31687292521467, (-5709268917099), (-25887640913343),
    (-27731830849371), (-25703850036458), (-28129407595839),
    (-28129407595839), (-28129407595839), 96096913717068,
    (-1528370570529), 31687292521467, (-5709268917099),
    (-25887640913343), (-27731830849371), (-25703850036458),
    (-28129407595839), (-28129407595839), (-28129407595839),
    96096913717068, (-1528370570529), 31687292521467,
    (-5709268917099), (-25887640913343), (-27731830849371),
    (-25703850036458), (-28129407595839), (-28129407595839),
    (-28129407595839)]

theorem full_residual_row12_slice :
    (completeResidualFlat.drop 804).take 67 = fullResidualRow12List := by
  rw [List.take_eq_takeTR]
  decide +kernel

theorem full_residual_row12_query (j : Index) :
    IntegerResidualGenerated.K0.rnum 12 j = fullResidualRow12 j := by
  change IntegerResidualGenerated.K0.residualNumerators[804 + j.val]! = fullResidualRow12 j
  refine H0Queries.array_entry_of_cached_list_row
    IntegerResidualGenerated.K0.residualNumerators completeResidualFlat fullResidualRow12List
    804 67 j (fullResidualRow12 j) complete_residual_actual_toList full_residual_row12_slice ?_
  fin_cases j <;> decide +kernel

end PauliDirectGramDraft.FiniteResidualCertificates.K0Queries
