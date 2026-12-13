/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/PrefixCover
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Derive catalog completeness through order seven from checked extensions. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Prefix.Order2
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Prefix.Order3
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Prefix.Order4
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Prefix.Order5
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Prefix.Order6
import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Prefix.Order7

/-! Completeness of the prefix catalogs through seven vertices. -/

namespace YoshidaCycleProbe

private theorem cover1 : Covers 1 1 catalog1 := covers_one catalog1 (by decide)

private theorem cover2 : Covers 2 1 catalog2 :=
  covers_of_replay cover1 step2 (fun i hi => step2_checked i (Nat.zero_le i) hi)

private theorem cover3 : Covers 3 2 catalog3 :=
  covers_of_replay cover2 step3 (fun i hi => step3_checked i (Nat.zero_le i) hi)

private theorem cover4 : Covers 4 6 catalog4 :=
  covers_of_replay cover3 step4 (fun i hi => step4_checked i (Nat.zero_le i) hi)

private theorem cover5 : Covers 5 18 catalog5 :=
  covers_of_replay cover4 step5 (fun i hi => step5_checked i (Nat.zero_le i) hi)

private theorem cover6 : Covers 6 78 catalog6 :=
  covers_of_replay cover5 step6 (fun i hi => step6_checked i (Nat.zero_le i) hi)

theorem cover7 : Covers 7 522 catalog7 :=
  covers_of_replay cover6 step7 (fun i hi => step7_checked i (Nat.zero_le i) hi)


end YoshidaCycleProbe
