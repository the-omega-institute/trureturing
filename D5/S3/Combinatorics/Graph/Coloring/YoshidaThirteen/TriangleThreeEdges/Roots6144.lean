/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 6144. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots6144

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 24777), (1, leaf 24768), (2, leaf 24778), (3, leaf 24770)],
  branch [(0, leaf 24779), (1, leaf 24768), (2, leaf 24780), (3, leaf 24781)],
  branch [(0, leaf 24782), (1, leaf 24783), (2, leaf 24765), (3, leaf 24784)],
  branch [(0, leaf 24785), (1, leaf 24768), (2, leaf 24786), (3, leaf 24770)],
  branch [(0, leaf 24767), (1, leaf 24768), (2, leaf 24769), (3, leaf 24770)],
  branch [(0, leaf 24787), (1, leaf 24788), (3, leaf 24789), (32, leaf 24790)],
  branch [(0, leaf 24791), (1, leaf 24792), (2, leaf 24793), (3, leaf 24794), (7, leaf 24795), (15, leaf 24796), (31, leaf 24797)],
  branch [(0, leaf 24798), (1, leaf 24799), (2, leaf 24800), (3, leaf 24801)],
  branch [(0, leaf 24802), (1, leaf 24803), (3, leaf 24804), (128, leaf 24805)],
  branch [(0, leaf 24806), (1, leaf 24807), (2, leaf 24808), (3, leaf 24809), (7, leaf 24810), (15, leaf 24811), (31, leaf 24812), (63, leaf 24813)],
  branch [(0, leaf 24814), (1, leaf 24815), (2, leaf 24816), (3, leaf 24817), (7, leaf 24818), (15, leaf 24819), (31, leaf 24820)],
  branch [(0, leaf 24821), (1, leaf 24822), (2, leaf 24816), (3, leaf 24823), (7, leaf 24824), (15, leaf 24825)],
  branch [(0, leaf 24826), (1, leaf 24827), (2, leaf 24828), (3, leaf 24829), (7, leaf 24830), (15, leaf 24831)],
  branch [(0, leaf 24832), (1, leaf 24815), (2, leaf 24833), (3, leaf 24817), (7, leaf 24810), (15, leaf 24834), (31, leaf 24820)],
  branch [(0, leaf 24806), (1, leaf 24835), (2, leaf 24808), (3, leaf 24836), (7, leaf 24837), (15, leaf 24825)],
  branch [(0, leaf 24814), (1, leaf 24822), (2, leaf 24816), (3, leaf 24838)],
  branch [(0, leaf 24839), (1, leaf 24840), (2, leaf 24833), (3, leaf 24838)],
  branch [(0, leaf 24841), (1, leaf 24842), (2, leaf 24843), (3, leaf 24844), (7, leaf 24845)],
  branch [(0, leaf 24846), (1, leaf 24847), (2, leaf 24848), (3, leaf 24849), (7, leaf 24845)],
  branch [(0, leaf 24850), (1, leaf 24851), (2, leaf 24852), (3, leaf 24853), (7, leaf 24854)],
  branch [(0, leaf 24855), (1, leaf 24856), (2, leaf 24857), (3, leaf 24858), (7, leaf 24859)],
  branch [(0, leaf 24860), (1, leaf 24861), (2, leaf 24862), (3, leaf 24863), (7, leaf 24864)],
  branch [(0, leaf 24865), (1, leaf 24866), (2, leaf 24867), (3, leaf 24868), (7, leaf 24869)],
  branch [(0, leaf 24870), (1, leaf 24866), (2, leaf 24871), (3, leaf 24868), (7, leaf 24869)],
  branch [(0, leaf 24872), (1, leaf 24873), (2, leaf 24874), (3, leaf 24875), (7, leaf 24876), (15, leaf 24877), (31, leaf 24878)],
  branch [(0, leaf 24879), (1, leaf 24880), (2, leaf 24881), (3, leaf 24882), (7, leaf 24883), (15, leaf 24884)],
  branch [(0, leaf 24885), (1, leaf 24886), (2, leaf 24887), (3, leaf 24888)],
  branch [(0, leaf 24889), (1, leaf 24890), (2, leaf 24891), (3, leaf 24888)],
  branch [(0, leaf 24889), (1, leaf 24892), (2, leaf 24893), (3, leaf 24894)],
  branch [(0, leaf 24895), (1, leaf 24896), (2, leaf 24897), (3, leaf 24898)],
  branch [(0, leaf 24899), (1, leaf 24900), (2, leaf 24901), (3, leaf 24902), (7, leaf 24903), (15, leaf 24904)],
  branch [(0, leaf 24905), (1, leaf 24906), (2, leaf 24907), (3, leaf 24908)],
  branch [(0, leaf 24909), (1, leaf 24910), (2, leaf 24911), (3, leaf 24908)],
  branch [(0, leaf 24912), (1, leaf 24910), (2, leaf 24913), (3, leaf 24908)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 6144) (leaf 0))

private theorem checked6144_6148 (i : Nat) (hl : 6144 ≤ i) (hh : i < 6148) :
    checkRoot i = true :=
  checkBlock_sound (start := 6144) (count := 4) (by decide +kernel) i hl hh
private theorem checked6148_6152 (i : Nat) (hl : 6148 ≤ i) (hh : i < 6152) :
    checkRoot i = true :=
  checkBlock_sound (start := 6148) (count := 4) (by decide +kernel) i hl hh
private theorem checked6144_6152 (i : Nat) (hl : 6144 ≤ i) (hh : i < 6152) :
    checkRoot i = true :=
  replay_split checked6144_6148 checked6148_6152 i hl hh
private theorem checked6152_6156 (i : Nat) (hl : 6152 ≤ i) (hh : i < 6156) :
    checkRoot i = true :=
  checkBlock_sound (start := 6152) (count := 4) (by decide +kernel) i hl hh
private theorem checked6156_6160 (i : Nat) (hl : 6156 ≤ i) (hh : i < 6160) :
    checkRoot i = true :=
  checkBlock_sound (start := 6156) (count := 4) (by decide +kernel) i hl hh
private theorem checked6152_6160 (i : Nat) (hl : 6152 ≤ i) (hh : i < 6160) :
    checkRoot i = true :=
  replay_split checked6152_6156 checked6156_6160 i hl hh
private theorem checked6144_6160 (i : Nat) (hl : 6144 ≤ i) (hh : i < 6160) :
    checkRoot i = true :=
  replay_split checked6144_6152 checked6152_6160 i hl hh
private theorem checked6160_6164 (i : Nat) (hl : 6160 ≤ i) (hh : i < 6164) :
    checkRoot i = true :=
  checkBlock_sound (start := 6160) (count := 4) (by decide +kernel) i hl hh
private theorem checked6164_6168 (i : Nat) (hl : 6164 ≤ i) (hh : i < 6168) :
    checkRoot i = true :=
  checkBlock_sound (start := 6164) (count := 4) (by decide +kernel) i hl hh
private theorem checked6160_6168 (i : Nat) (hl : 6160 ≤ i) (hh : i < 6168) :
    checkRoot i = true :=
  replay_split checked6160_6164 checked6164_6168 i hl hh
private theorem checked6168_6172 (i : Nat) (hl : 6168 ≤ i) (hh : i < 6172) :
    checkRoot i = true :=
  checkBlock_sound (start := 6168) (count := 4) (by decide +kernel) i hl hh
private theorem checked6172_6176 (i : Nat) (hl : 6172 ≤ i) (hh : i < 6176) :
    checkRoot i = true :=
  checkBlock_sound (start := 6172) (count := 4) (by decide +kernel) i hl hh
private theorem checked6176_6178 (i : Nat) (hl : 6176 ≤ i) (hh : i < 6178) :
    checkRoot i = true :=
  checkBlock_sound (start := 6176) (count := 2) (by decide +kernel) i hl hh
private theorem checked6172_6178 (i : Nat) (hl : 6172 ≤ i) (hh : i < 6178) :
    checkRoot i = true :=
  replay_split checked6172_6176 checked6176_6178 i hl hh
private theorem checked6168_6178 (i : Nat) (hl : 6168 ≤ i) (hh : i < 6178) :
    checkRoot i = true :=
  replay_split checked6168_6172 checked6172_6178 i hl hh
private theorem checked6160_6178 (i : Nat) (hl : 6160 ≤ i) (hh : i < 6178) :
    checkRoot i = true :=
  replay_split checked6160_6168 checked6168_6178 i hl hh
private theorem checked6144_6178 (i : Nat) (hl : 6144 ≤ i) (hh : i < 6178) :
    checkRoot i = true :=
  replay_split checked6144_6160 checked6160_6178 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 6144 ≤ i)
    (hh : i < 6178) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked6144_6178 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots6144
