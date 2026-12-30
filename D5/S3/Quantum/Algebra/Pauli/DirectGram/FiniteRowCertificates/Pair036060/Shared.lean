import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.MultiplicityQueries
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteRowCertificates.First066.Shared

/-! One source-only non-diagonal row pilot. No successful kernel build is claimed. -/

namespace PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data

def pilotPair : Pair := ⟨(36,60), by decide⟩

def pilotColumns : Array Nat := #[951,1713,1806]

theorem pilot_columns :
    directData.holoPairsByXor[directData.pairXor pilotPair]! = pilotColumns := by
  decide +kernel

theorem pilot_perms :
    pairPerms pilotPair = [(36,60),(60,36)] := by
  decide +kernel

theorem pilot_multiplicity :
    pairMultiplicity pilotPair = 2 := by
  decide +kernel

theorem pilot_hxor :
    directData.pairXor pilotPair = 240 := by
  decide +kernel

theorem pilot_hloc :
    directData.holoLocations[pairNumber pilotPair]! = ⟨2,1⟩ := by
  apply First066Data.row_location_entry_of_projection_queries
  · decide +kernel
  · decide +kernel

theorem pilot_hmap :
    directData.holoMaps[240]!.representative = 4 := by
  decide +kernel

theorem pilot_hdim :
    directData.holoGrams[4]!.dimension = 3 := by
  decide +kernel

theorem pilot_hnums :
    integerGrams.holoNumerators[4]! = IntegerQuarticData.holo4 := by
  rfl

theorem pilot_mmap000 :
    directData.mixedMaps[0]!.representative = 0 := by
  decide +kernel

theorem pilot_mmap048 :
    directData.mixedMaps[48]!.representative = 2 := by
  decide +kernel

theorem pilot_mmap080 :
    directData.mixedMaps[80]!.representative = 2 := by
  decide +kernel

theorem pilot_mmap160 :
    directData.mixedMaps[160]!.representative = 2 := by
  decide +kernel

theorem pilot_mmap192 :
    directData.mixedMaps[192]!.representative = 2 := by
  decide +kernel

theorem pilot_mmap240 :
    directData.mixedMaps[240]!.representative = 4 := by
  decide +kernel

end PauliDirectGramDraft.Quartic.Generated.FiniteRowCertificates.Pair036060Data
