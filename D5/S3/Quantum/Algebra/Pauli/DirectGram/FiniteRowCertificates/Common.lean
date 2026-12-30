import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticIntLiterals
import D5.S3.Quantum.Algebra.Pauli.DirectGram.DirectQuarticLiterals

/- Generated proof source. Elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

/-- One first-coordinate branch; unsorted coordinates are vacuous. -/
def integerRowAt (a c : CoeffIndex) : Bool :=
  if h : a ≤ c then
    checkIntSupportedRow integerGrams directData ⟨(a,c),h⟩
  else true

/-- The corresponding exact pair-coverage branch. -/
def pairCoverageAt (a c : CoeffIndex) : Bool :=
  if h : a ≤ c then checkPairCoverage directData ⟨(a,c),h⟩ else true

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
