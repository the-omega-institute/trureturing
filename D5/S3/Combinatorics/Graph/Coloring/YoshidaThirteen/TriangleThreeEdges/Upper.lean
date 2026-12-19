/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges.census_exact; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check coverage of every order-thirteen coloring by the packed chains. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.PrefixForcing
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Patterns
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0000
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0128
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0256
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0384
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0512
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0640
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0768
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots0896
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1024
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1152
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1280
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1408
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1536
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1664
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1792
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1920
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2048
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2176
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2304
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2432
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2560
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2688
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2816
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots2944
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3072
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3200
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3328
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3456
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3584
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3712
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3840
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3968
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4096
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4224
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4352
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4480
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4608
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4736
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4864
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots4992
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5120
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5248
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5376
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5504
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5632
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5760
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5888
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots6016
import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots6144

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges

open YoshidaCycleProbe YoshidaTargetRamsey YoshidaSeven.ChainWitness
open YoshidaEleven

private theorem prefix_split {P : Nat → Prop} {start mid stop : Nat}
    (left : ∀ i, start ≤ i → i < mid → P i)
    (right : ∀ i, mid ≤ i → i < stop → P i)
    (i : Nat) (hl : start ≤ i) (hh : i < stop) : P i := by
  by_cases hm : i < mid
  · exact left i hl hm
  · exact right i (Nat.le_of_not_gt hm) hh

private theorem prefixes_covered (i : Nat) (hi : i < 6178) :
    AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  (prefix_split (prefix_split (prefix_split (prefix_split (prefix_split (Roots0000.covered patterns_checked)
  (prefix_split (Roots0128.covered patterns_checked)
  (Roots0256.covered patterns_checked)))
  (prefix_split (Roots0384.covered patterns_checked)
  (prefix_split (Roots0512.covered patterns_checked)
  (Roots0640.covered patterns_checked))))
  (prefix_split (prefix_split (Roots0768.covered patterns_checked)
  (prefix_split (Roots0896.covered patterns_checked)
  (Roots1024.covered patterns_checked)))
  (prefix_split (Roots1152.covered patterns_checked)
  (prefix_split (Roots1280.covered patterns_checked)
  (Roots1408.covered patterns_checked)))))
  (prefix_split (prefix_split (prefix_split (Roots1536.covered patterns_checked)
  (prefix_split (Roots1664.covered patterns_checked)
  (Roots1792.covered patterns_checked)))
  (prefix_split (Roots1920.covered patterns_checked)
  (prefix_split (Roots2048.covered patterns_checked)
  (Roots2176.covered patterns_checked))))
  (prefix_split (prefix_split (Roots2304.covered patterns_checked)
  (prefix_split (Roots2432.covered patterns_checked)
  (Roots2560.covered patterns_checked)))
  (prefix_split (Roots2688.covered patterns_checked)
  (prefix_split (Roots2816.covered patterns_checked)
  (Roots2944.covered patterns_checked))))))
  (prefix_split (prefix_split (prefix_split (prefix_split (Roots3072.covered patterns_checked)
  (prefix_split (Roots3200.covered patterns_checked)
  (Roots3328.covered patterns_checked)))
  (prefix_split (Roots3456.covered patterns_checked)
  (prefix_split (Roots3584.covered patterns_checked)
  (Roots3712.covered patterns_checked))))
  (prefix_split (prefix_split (Roots3840.covered patterns_checked)
  (prefix_split (Roots3968.covered patterns_checked)
  (Roots4096.covered patterns_checked)))
  (prefix_split (Roots4224.covered patterns_checked)
  (prefix_split (Roots4352.covered patterns_checked)
  (Roots4480.covered patterns_checked)))))
  (prefix_split (prefix_split (prefix_split (Roots4608.covered patterns_checked)
  (prefix_split (Roots4736.covered patterns_checked)
  (Roots4864.covered patterns_checked)))
  (prefix_split (Roots4992.covered patterns_checked)
  (prefix_split (Roots5120.covered patterns_checked)
  (Roots5248.covered patterns_checked))))
  (prefix_split (prefix_split (Roots5376.covered patterns_checked)
  (prefix_split (Roots5504.covered patterns_checked)
  (Roots5632.covered patterns_checked)))
  (prefix_split (prefix_split (Roots5760.covered patterns_checked)
  (Roots5888.covered patterns_checked))
  (prefix_split (Roots6016.covered patterns_checked)
  (Roots6144.covered patterns_checked))))))) i (Nat.zero_le i) hi

/-- The replay supplies a chain for every two-coloring on thirteen vertices. -/
theorem forces_thirteen : TargetForces target 13 :=
  forces_of_prefixes edges_ne (by
    change ∀ i j : Fin 6, edge edges i = edge edges j → i = j
    decide +kernel) 5 prefixes_covered

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges
