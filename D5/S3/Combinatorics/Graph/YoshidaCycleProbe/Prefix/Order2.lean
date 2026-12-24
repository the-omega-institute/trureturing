/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Prefix/Order2
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/PrefixCover.cover7; instance=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Prefix/Order2.step2_checked
   digest: Replay the checked one-vertex extension rows for host order 2. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Catalogs

namespace YoshidaCycleProbe

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def data : PackedTable :=
  .page 37778936366556789096448

def step2 (i : Nat) : Extension :=
  decodeExtension (data.read 38 (i - 0))

theorem step2_checked : ∀ i, 0 ≤ i → i < 2 →
    checkStep 1 catalog1 1 catalog2 i (step2 i) = true :=
  checkBlock_sound (start := 0) (count := 2) (by decide +kernel)

end YoshidaCycleProbe
