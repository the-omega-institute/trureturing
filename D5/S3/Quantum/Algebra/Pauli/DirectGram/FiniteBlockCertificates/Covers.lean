/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Covers
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite holo_cover_checked consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Covers.holo_cover_checked
   digest: Exact holo_cover_checked prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.MapRows
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.MapDimensionSums

/-! Exact original coverage checks, derived from complete forward rows and
checked dimension sums. Leaf acceptance and this assembly remain pending. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly

theorem all_holo_cover_checked : allSortedPairs (checkHoloCover directData) = true := by
  unfold allSortedPairs
  apply allFin_complete
  intro a
  apply allFin_complete
  intro b
  split_ifs with hab
  · exact CoverFromRows.holo_cover_of_rows_and_dimension_sum directData holo_rows
      MapDimensionSums.holo_dimension_sum ⟨(a,b),hab⟩
  · rfl

theorem holo_cover_checked (p : Pair) : checkHoloCover directData p = true :=
  allSortedPairs_sound _ all_holo_cover_checked p

theorem all_mixed_cover_checked :
    allFin 67 (fun a => allFin 67 (fun c => checkMixedCover directData (a,c))) = true := by
  apply allFin_complete
  intro a
  apply allFin_complete
  intro b
  exact CoverFromRows.mixed_cover_of_rows_and_dimension_sum directData mixed_rows
    MapDimensionSums.mixed_dimension_sum (a,b)

theorem mixed_cover_checked (p : CoeffIndex × CoeffIndex) :
    checkMixedCover directData p = true :=
  allFin_sound 67 _ (allFin_sound 67 _ all_mixed_cover_checked p.1) p.2

end PauliDirectGramDraft.FiniteBlockCertificates
