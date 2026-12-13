/- GID: D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Prefix/Order4
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-six-cycle-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/PrefixCover.cover7; instance=D5/S3/Combinatorics/Graph/YoshidaCycleProbe/Prefix/Order4.step4_checked
   digest: Replay the checked one-vertex extension rows for host order 4. -/

import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Catalogs

namespace YoshidaCycleProbe

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def data : PackedTable :=
  .page 531142931517952795251851177499838141510352881782730509717181682494733296488530977704301283479973347989050541030677933501351556039769011727561036707653565058548848514239548322066759680

def step4 (i : Nat) : Extension :=
  decodeExtension (data.read 38 (i - 0))

theorem step4_checked : ∀ i, 0 ≤ i → i < 16 →
    checkStep 3 catalog3 6 catalog4 i (step4 i) = true :=
  checkBlock_sound (start := 0) (count := 16) (by decide +kernel)

end YoshidaCycleProbe
