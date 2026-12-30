import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticCheck
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/- Small finite metadata checks, not yet compiled in the draft workspace. -/

namespace PauliDirectGramDraft.Quartic.Generated

theorem local_phase_tables_valid : LocalPhaseTablesValid := by
  decide

theorem literal_words_valid : checkWords directData = true := by
  decide

theorem literal_array_shapes : checkArrayShape directData = true := by
  decide

theorem literal_words_native_metadata :
    directData.words.size = 67 ∧ ∀ a : CoeffIndex, (directData.word a).Valid :=
  checkWords_sound directData literal_words_valid

end PauliDirectGramDraft.Quartic.Generated
