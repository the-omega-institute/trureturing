import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.Common

/- Generated proof source. Elaboration and kernel checking have not run. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates

/- First coordinate 66; every c : Fin 67 is included below. -/

theorem row_a066_c066 : integerRowAt 66 66 = true := by
  decide

theorem coverage_a066_c066 : pairCoverageAt 66 66 = true := by
  decide

theorem rowsAt066 (c : CoeffIndex) : integerRowAt 66 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact row_a066_c066

theorem rowsFirst066 : allFin 67 (integerRowAt 66) = true :=
  allFin_complete 67 _ rowsAt066

theorem coverageAt066 (c : CoeffIndex) : pairCoverageAt 66 c = true := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact coverage_a066_c066

theorem coverageFirst066 : allFin 67 (pairCoverageAt 66) = true :=
  allFin_complete 67 _ coverageAt066


end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates
