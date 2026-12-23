/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/CatalogReadout
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Combine the checked witness ranges across the order-eight catalog. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part00
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part01
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part02
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part03
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part04
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part05
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part06
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part07
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part08
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.FinalWitnesses.Part09

/-! The checked chain readout for the eight-vertex catalog. -/

namespace YoshidaCycleProbe

theorem catalog8_hasChain {c : Coloring 8} (i : Nat) (hhi : i < 6178)
    (h : Relabels c (packedColoring 8 (catalog8 i))) : HasChain c := by
  have hlo : 0 ≤ i := Nat.zero_le i
  by_cases h3200 : i < 3200
  · by_cases h1280 : i < 1280
    · by_cases h640 : i < 640
      · exact witnessPart00 i hlo h640 h
      · have hlo : 640 ≤ i := Nat.le_of_not_lt h640
        exact witnessPart01 i hlo h1280 h
    · have hlo : 1280 ≤ i := Nat.le_of_not_lt h1280
      by_cases h1920 : i < 1920
      · exact witnessPart02 i hlo h1920 h
      · have hlo : 1920 ≤ i := Nat.le_of_not_lt h1920
        by_cases h2560 : i < 2560
        · exact witnessPart03 i hlo h2560 h
        · have hlo : 2560 ≤ i := Nat.le_of_not_lt h2560
          exact witnessPart04 i hlo h3200 h
  · have hlo : 3200 ≤ i := Nat.le_of_not_lt h3200
    by_cases h4480 : i < 4480
    · by_cases h3840 : i < 3840
      · exact witnessPart05 i hlo h3840 h
      · have hlo : 3840 ≤ i := Nat.le_of_not_lt h3840
        exact witnessPart06 i hlo h4480 h
    · have hlo : 4480 ≤ i := Nat.le_of_not_lt h4480
      by_cases h5120 : i < 5120
      · exact witnessPart07 i hlo h5120 h
      · have hlo : 5120 ≤ i := Nat.le_of_not_lt h5120
        by_cases h5760 : i < 5760
        · exact witnessPart08 i hlo h5760 h
        · have hlo : 5760 ≤ i := Nat.le_of_not_lt h5760
          exact witnessPart09 i hlo hhi h

end YoshidaCycleProbe
