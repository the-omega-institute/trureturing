import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverFirst066.Mixed000To011
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverFirst066.Mixed012To023
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverFirst066.Mixed024To035
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverFirst066.Mixed036To047
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverFirst066.Mixed048To059
import D5.S3.Quantum.Algebra.Pauli.DirectGram.FiniteBlockCertificates.CoverFirst066.Mixed060To066

/-! Exact inverse-map coverage for the final first-coordinate branch. -/

namespace PauliDirectGramDraft.FiniteBlockCertificates

open Quartic Quartic.Generated DirectBlockAssembly
open Quartic.Generated.FiniteRowCertificates
open Quartic.Generated.FiniteRowCertificates.First066Data

theorem holo_cover_a066_c066 : holoCoverAt 66 66 = true := by
  have hcode := first066_hxor066
  have hloc : (directData.holoLocations[pairNumber (first066Pair 66)]!).localIndex = 66 := by
    exact congrArg SignedLocation.localIndex first066_hloc066
  have hrow : directData.holoMaps[0]!.pairNumbers[66]! = 2277 := by
    apply row_array_entry_of_list_query
    decide +kernel
  have hdecode : directData.decodePair 2277 = some (first066Pair 66) := by
    apply row_decode_of_list_query
    decide +kernel
  unfold holoCoverAt
  rw [dif_pos (le_refl (66 : CoeffIndex))]
  exact holo_cover_of_queries directData (first066Pair 66) 0 0 66 67 2277
    hcode hloc first066_holo_map first066_holo_dim hrow
    (by decide +kernel) hdecode (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem holo_cover_at066 (c : CoeffIndex) : holoCoverAt 66 c = true := by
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
  · exact holo_cover_a066_c066

theorem holo_cover_first066 : allFin 67 (holoCoverAt 66) = true :=
  allFin_complete 67 _ holo_cover_at066

theorem mixed_cover_at066 (c : CoeffIndex) :
    checkMixedCover directData (66,c) = true := by
  fin_cases c
  · exact mixed_cover_a066_c000
  · exact mixed_cover_a066_c001
  · exact mixed_cover_a066_c002
  · exact mixed_cover_a066_c003
  · exact mixed_cover_a066_c004
  · exact mixed_cover_a066_c005
  · exact mixed_cover_a066_c006
  · exact mixed_cover_a066_c007
  · exact mixed_cover_a066_c008
  · exact mixed_cover_a066_c009
  · exact mixed_cover_a066_c010
  · exact mixed_cover_a066_c011
  · exact mixed_cover_a066_c012
  · exact mixed_cover_a066_c013
  · exact mixed_cover_a066_c014
  · exact mixed_cover_a066_c015
  · exact mixed_cover_a066_c016
  · exact mixed_cover_a066_c017
  · exact mixed_cover_a066_c018
  · exact mixed_cover_a066_c019
  · exact mixed_cover_a066_c020
  · exact mixed_cover_a066_c021
  · exact mixed_cover_a066_c022
  · exact mixed_cover_a066_c023
  · exact mixed_cover_a066_c024
  · exact mixed_cover_a066_c025
  · exact mixed_cover_a066_c026
  · exact mixed_cover_a066_c027
  · exact mixed_cover_a066_c028
  · exact mixed_cover_a066_c029
  · exact mixed_cover_a066_c030
  · exact mixed_cover_a066_c031
  · exact mixed_cover_a066_c032
  · exact mixed_cover_a066_c033
  · exact mixed_cover_a066_c034
  · exact mixed_cover_a066_c035
  · exact mixed_cover_a066_c036
  · exact mixed_cover_a066_c037
  · exact mixed_cover_a066_c038
  · exact mixed_cover_a066_c039
  · exact mixed_cover_a066_c040
  · exact mixed_cover_a066_c041
  · exact mixed_cover_a066_c042
  · exact mixed_cover_a066_c043
  · exact mixed_cover_a066_c044
  · exact mixed_cover_a066_c045
  · exact mixed_cover_a066_c046
  · exact mixed_cover_a066_c047
  · exact mixed_cover_a066_c048
  · exact mixed_cover_a066_c049
  · exact mixed_cover_a066_c050
  · exact mixed_cover_a066_c051
  · exact mixed_cover_a066_c052
  · exact mixed_cover_a066_c053
  · exact mixed_cover_a066_c054
  · exact mixed_cover_a066_c055
  · exact mixed_cover_a066_c056
  · exact mixed_cover_a066_c057
  · exact mixed_cover_a066_c058
  · exact mixed_cover_a066_c059
  · exact mixed_cover_a066_c060
  · exact mixed_cover_a066_c061
  · exact mixed_cover_a066_c062
  · exact mixed_cover_a066_c063
  · exact mixed_cover_a066_c064
  · exact mixed_cover_a066_c065
  · exact mixed_cover_a066_c066

theorem mixed_cover_first066 :
    allFin 67 (fun c => checkMixedCover directData (66,c)) = true :=
  allFin_complete 67 _ mixed_cover_at066

end PauliDirectGramDraft.FiniteBlockCertificates
