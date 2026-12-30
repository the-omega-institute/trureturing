import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticIntLiterals
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/-! The integer row smoke uses kernel reduction on the actual literal data. -/

namespace PauliDirectGramDraft.Quartic.Generated

def tinyIntPair : Pair := ⟨(5,44), by decide⟩

theorem tiny_integer_row_checked :
    checkIntSupportedRow integerGrams directData tinyIntPair = true := by
  decide +kernel

theorem tiny_integer_row_rational_consumer
    (hcompatible : integerGrams.Compatible directData)
    (q : Pair) (k : Fin directData.holoPairsByXor[directData.pairXor tinyIntPair]!.size)
    (hq : directData.decodePair
      (directData.holoPairsByXor[directData.pairXor tinyIntPair]!)[k.val]! = some q) :
    directData.CoefficientIdentity tinyIntPair q := by
  exact checkIntRowColumns_sound integerGrams directData hcompatible
    tinyIntPair _ tiny_integer_row_checked k q hq

end PauliDirectGramDraft.Quartic.Generated
