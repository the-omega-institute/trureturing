/- GID: D5/S3/Quantum/Algebra/Pauli/DirectGram/SmokeQuarticMetadata
   generality: I
   mirror-B: none(waiver:Internal exact prerequisite literal_words_valid consumed by Consumer.degree_two_quantitative through the recorded source proof path; exposition is in Consumer.)
   mirror-E: none(waiver:Exact algebraic input and Lean proof only; this source asserts no empirical evidence.)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Quantum/Algebra/Pauli/DirectGram/FiniteBlockCertificates/Consumer.degree_two_quantitative; premises=D5/S3/Quantum/Algebra/Pauli/DirectGram/SmokeQuarticMetadata.literal_words_valid
   digest: Exact literal_words_valid prerequisite for the unchanged complex four-qubit degree-two moment bound. -/

import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticCheck
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/-! Actual-data metadata checks with separate array-size proof checkpoints. -/

namespace PauliDirectGramDraft.Quartic.Generated

theorem local_phase_tables_valid : LocalPhaseTablesValid := by
  decide

theorem literal_words_valid : checkWords directData = true := by
  decide

private theorem metadata_holo_grams_count : directData.holoGrams.size = 5 := by
  decide +kernel

private theorem metadata_mixed_grams_count : directData.mixedGrams.size = 5 := by
  decide +kernel

private theorem metadata_holo_maps_count : directData.holoMaps.size = 256 := by
  change (LiteralData.holoMaps000To127 ++ LiteralData.holoMaps128To255).size = 256
  rw [Array.size_append]
  decide +kernel

private theorem metadata_mixed_maps_count : directData.mixedMaps.size = 256 := by
  change (LiteralData.mixedMaps000To127 ++ LiteralData.mixedMaps128To255).size = 256
  rw [Array.size_append]
  unfold LiteralData.mixedMaps000To127
  simp only [Array.size_append]
  decide +kernel

private theorem metadata_holo_locations_count : directData.holoLocations.size = 2278 := by
  change LiteralData.holoLocations.toList.length = 2278
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_mixed_locations_count : directData.mixedLocations.size = 4489 := by
  change LiteralData.mixedLocations.toList.length = 4489
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_sorted_pairs_count : directData.sortedPairs.size = 2278 := by
  change LiteralData.sortedPairs.toList.length = 2278
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_holo_columns_count : directData.holoPairsByXor.size = 256 := by
  change LiteralData.holoPairsByXor.size = 256
  unfold LiteralData.holoPairsByXor
  simp only [Array.size_append]
  decide +kernel

private theorem metadata_extents :
    directData.holoGrams.size = 5 ∧ directData.mixedGrams.size = 5 ∧
    directData.holoMaps.size = 256 ∧ directData.mixedMaps.size = 256 ∧
    directData.holoLocations.size = 2278 ∧ directData.mixedLocations.size = 4489 ∧
    directData.sortedPairs.size = 2278 ∧ directData.holoPairsByXor.size = 256 :=
  ⟨metadata_holo_grams_count, metadata_mixed_grams_count,
    metadata_holo_maps_count, metadata_mixed_maps_count,
    metadata_holo_locations_count, metadata_mixed_locations_count,
    metadata_sorted_pairs_count, metadata_holo_columns_count⟩

private theorem metadata_holo_numerators0 :
    directData.holoGrams[0]!.numerators.size =
      directData.holoGrams[0]!.dimension * directData.holoGrams[0]!.dimension := by
  change LiteralData.holoGram0.numerators.size = 67 * 67
  unfold LiteralData.holoGram0
  simp only [Array.size_append]
  decide +kernel

private theorem metadata_holo_numerators1 :
    directData.holoGrams[1]!.numerators.size =
      directData.holoGrams[1]!.dimension * directData.holoGrams[1]!.dimension := by
  change LiteralData.holoGram1.numerators.toList.length = 20 * 20
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_holo_numerators2 :
    directData.holoGrams[2]!.numerators.size =
      directData.holoGrams[2]!.dimension * directData.holoGrams[2]!.dimension := by
  change LiteralData.holoGram2.numerators.toList.length = 14 * 14
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_holo_numerators3 :
    directData.holoGrams[3]!.numerators.size =
      directData.holoGrams[3]!.dimension * directData.holoGrams[3]!.dimension := by
  change LiteralData.holoGram3.numerators.toList.length = 9 * 9
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_holo_numerators4 :
    directData.holoGrams[4]!.numerators.size =
      directData.holoGrams[4]!.dimension * directData.holoGrams[4]!.dimension := by
  change LiteralData.holoGram4.numerators.toList.length = 3 * 3
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_mixed_numerators0 :
    directData.mixedGrams[0]!.numerators.size =
      directData.mixedGrams[0]!.dimension * directData.mixedGrams[0]!.dimension := by
  change LiteralData.mixedGram0.numerators.size = 67 * 67
  unfold LiteralData.mixedGram0
  simp only [Array.size_append]
  decide +kernel

private theorem metadata_mixed_numerators1 :
    directData.mixedGrams[1]!.numerators.size =
      directData.mixedGrams[1]!.dimension * directData.mixedGrams[1]!.dimension := by
  change LiteralData.mixedGram1.numerators.size = 40 * 40
  unfold LiteralData.mixedGram1
  simp only [Array.size_append]
  decide +kernel

private theorem metadata_mixed_numerators2 :
    directData.mixedGrams[2]!.numerators.size =
      directData.mixedGrams[2]!.dimension * directData.mixedGrams[2]!.dimension := by
  change LiteralData.mixedGram2.numerators.toList.length = 28 * 28
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_mixed_numerators3 :
    directData.mixedGrams[3]!.numerators.size =
      directData.mixedGrams[3]!.dimension * directData.mixedGrams[3]!.dimension := by
  change LiteralData.mixedGram3.numerators.toList.length = 18 * 18
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_mixed_numerators4 :
    directData.mixedGrams[4]!.numerators.size =
      directData.mixedGrams[4]!.dimension * directData.mixedGrams[4]!.dimension := by
  change LiteralData.mixedGram4.numerators.toList.length = 6 * 6
  rw [List.length_eq_lengthTR]
  decide +kernel

private theorem metadata_representative0 :
    0 < directData.holoGrams[0]!.denominator ∧
      directData.holoGrams[0]!.numerators.size =
        directData.holoGrams[0]!.dimension * directData.holoGrams[0]!.dimension ∧
      0 < directData.mixedGrams[0]!.denominator ∧
      directData.mixedGrams[0]!.numerators.size =
        directData.mixedGrams[0]!.dimension * directData.mixedGrams[0]!.dimension := by
  exact ⟨by decide +kernel, metadata_holo_numerators0,
    by decide +kernel, metadata_mixed_numerators0⟩

private theorem metadata_representative1 :
    0 < directData.holoGrams[1]!.denominator ∧
      directData.holoGrams[1]!.numerators.size =
        directData.holoGrams[1]!.dimension * directData.holoGrams[1]!.dimension ∧
      0 < directData.mixedGrams[1]!.denominator ∧
      directData.mixedGrams[1]!.numerators.size =
        directData.mixedGrams[1]!.dimension * directData.mixedGrams[1]!.dimension := by
  exact ⟨by decide +kernel, metadata_holo_numerators1,
    by decide +kernel, metadata_mixed_numerators1⟩

private theorem metadata_representative2 :
    0 < directData.holoGrams[2]!.denominator ∧
      directData.holoGrams[2]!.numerators.size =
        directData.holoGrams[2]!.dimension * directData.holoGrams[2]!.dimension ∧
      0 < directData.mixedGrams[2]!.denominator ∧
      directData.mixedGrams[2]!.numerators.size =
        directData.mixedGrams[2]!.dimension * directData.mixedGrams[2]!.dimension := by
  exact ⟨by decide +kernel, metadata_holo_numerators2,
    by decide +kernel, metadata_mixed_numerators2⟩

private theorem metadata_representative3 :
    0 < directData.holoGrams[3]!.denominator ∧
      directData.holoGrams[3]!.numerators.size =
        directData.holoGrams[3]!.dimension * directData.holoGrams[3]!.dimension ∧
      0 < directData.mixedGrams[3]!.denominator ∧
      directData.mixedGrams[3]!.numerators.size =
        directData.mixedGrams[3]!.dimension * directData.mixedGrams[3]!.dimension := by
  exact ⟨by decide +kernel, metadata_holo_numerators3,
    by decide +kernel, metadata_mixed_numerators3⟩

private theorem metadata_representative4 :
    0 < directData.holoGrams[4]!.denominator ∧
      directData.holoGrams[4]!.numerators.size =
        directData.holoGrams[4]!.dimension * directData.holoGrams[4]!.dimension ∧
      0 < directData.mixedGrams[4]!.denominator ∧
      directData.mixedGrams[4]!.numerators.size =
        directData.mixedGrams[4]!.dimension * directData.mixedGrams[4]!.dimension := by
  exact ⟨by decide +kernel, metadata_holo_numerators4,
    by decide +kernel, metadata_mixed_numerators4⟩

theorem literal_array_shapes : checkArrayShape directData = true := by
  unfold checkArrayShape
  simp only [Bool.and_eq_true_eq_eq_true_and_eq_true]
  refine ⟨decide_eq_true metadata_extents, ?_⟩
  apply allFin_complete
  intro k
  apply decide_eq_true
  exact Fin.cases metadata_representative0
    (Fin.cases metadata_representative1
      (Fin.cases metadata_representative2
        (Fin.cases metadata_representative3
          (Fin.cases metadata_representative4 (fun i => Fin.elim0 i))))) k

theorem literal_words_native_metadata :
    directData.words.size = 67 ∧ ∀ a : CoeffIndex, (directData.word a).Valid :=
  checkWords_sound directData literal_words_valid

end PauliDirectGramDraft.Quartic.Generated
