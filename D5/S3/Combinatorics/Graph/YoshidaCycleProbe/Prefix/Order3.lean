import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Catalogs

namespace YoshidaCycleProbe

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def data : PackedTable :=
  .page 2854497937550440868349693155844794593174528000

def step3 (i : Nat) : Extension :=
  decodeExtension (data.read 38 (i - 0))

theorem step3_checked : ∀ i, 0 ≤ i → i < 4 →
    checkStep 2 catalog2 2 catalog3 i (step3 i) = true :=
  checkBlock_sound (start := 0) (count := 4) (by decide +kernel)

end YoshidaCycleProbe
