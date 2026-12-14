/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5888
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block2/Roots5888.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5888

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5663), (1, leaf 5664)],
  branch [(0, leaf 5671), (1, leaf 5757)],
  branch [(0, leaf 5677), (1, leaf 5757)],
  branch [(0, leaf 5675), (1, leaf 5757)],
  branch [(0, leaf 5724), (1, leaf 5757)],
  branch [(0, leaf 5730), (1, leaf 5731)],
  branch [(0, leaf 5732), (1, leaf 5733)],
  branch [(0, leaf 5758), (1, leaf 5759)],
  branch [(0, leaf 5760), (1, leaf 5761)],
  branch [(0, leaf 5762), (1, leaf 5763)],
  branch [(0, leaf 5762), (1, leaf 5763)],
  branch [(0, leaf 5764), (1, leaf 5765)],
  branch [(0, leaf 5766), (1, leaf 5767)],
  branch [(0, leaf 5764), (1, leaf 5765)],
  branch [(0, leaf 5768), (1, leaf 5769)],
  branch [(0, leaf 5768), (1, leaf 5769)],
  branch [(0, leaf 5770), (1, leaf 5771)],
  branch [(0, leaf 5772), (1, leaf 5773)],
  branch [(0, leaf 5774), (1, leaf 5775)],
  branch [(0, leaf 5776), (1, leaf 5777)],
  branch [(0, leaf 5778), (1, leaf 5779)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5784), (1, leaf 5785)],
  branch [(0, leaf 5778), (1, leaf 5779)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5778), (1, leaf 5779)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5780), (1, leaf 5781)],
  branch [(0, leaf 5786), (1, leaf 5777)],
  branch [(0, leaf 5776), (1, leaf 5777)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5784), (1, leaf 5785)],
  branch [(0, leaf 5776), (1, leaf 5777)],
  branch [(0, leaf 5778), (1, leaf 5779)],
  branch [(0, leaf 5782), (1, leaf 5783)],
  branch [(0, leaf 5787), (1, leaf 5777)],
  branch [(0, leaf 5786), (1, leaf 5777)],
  branch [(0, leaf 5776), (1, leaf 5788)],
  branch [(0, leaf 5778), (1, leaf 5789)],
  branch [(0, leaf 5782), (1, leaf 5790)],
  branch [(0, leaf 5782), (1, leaf 5791)],
  branch [(0, leaf 5792), (1, leaf 5793)],
  branch [(0, leaf 5778), (1, leaf 5789)],
  branch [(0, leaf 5780), (1, leaf 5794)],
  branch [(0, leaf 5782), (1, leaf 5790)],
  branch [(0, leaf 5782), (1, leaf 5790)],
  branch [(0, leaf 5782), (1, leaf 5790)],
  branch [(0, leaf 5782), (1, leaf 5791)],
  branch [(0, leaf 5792), (1, leaf 5793)],
  branch [(0, leaf 5792), (1, leaf 5795)],
  branch [(0, leaf 5796), (1, leaf 5788)],
  branch [(0, leaf 5776), (1, leaf 5788)],
  branch [(0, leaf 5782), (1, leaf 5790)],
  branch [(0, leaf 5776), (1, leaf 5788)],
  branch [(0, leaf 5782), (1, leaf 5790)],
  branch [(0, leaf 5782), (1, leaf 5790)],
  branch [(0, leaf 5797), (1, leaf 5798)],
  branch [(0, leaf 5799), (1, leaf 5798)],
  branch [(0, leaf 5800), (1, leaf 5801)],
  branch [(0, leaf 5802), (1, leaf 5803)],
  branch [(0, leaf 5800), (1, leaf 5801)],
  branch [(0, leaf 5804), (1, leaf 5788)],
  branch [(0, leaf 5805), (1, leaf 5806)],
  branch [(0, leaf 5807), (1, leaf 5806)],
  branch [(0, leaf 5808), (1, leaf 5809)],
  branch [(0, leaf 5808), (1, leaf 5809)],
  branch [(0, leaf 5808), (1, leaf 5809)],
  branch [(0, leaf 5776), (1, leaf 5810)],
  branch [(0, leaf 5811), (1, leaf 5810)],
  branch [(0, leaf 5776), (1, leaf 5810)],
  branch [(0, leaf 5812), (1, leaf 5813)],
  branch [(0, leaf 5814), (1, leaf 5815)],
  branch [(0, leaf 5816), (1, leaf 5813)],
  branch [(0, leaf 5816), (1, leaf 5813)],
  branch [(0, leaf 5817), (1, leaf 5818)],
  branch [(0, leaf 5819), (1, leaf 5820)],
  branch [(0, leaf 5814), (1, leaf 5815)],
  branch [(0, leaf 5819), (1, leaf 5820)],
  branch [(0, leaf 5812), (1, leaf 5813)],
  branch [(0, leaf 5821), (1, leaf 5822)],
  branch [(0, leaf 5812), (1, leaf 5823)],
  branch [(0, leaf 5824), (1, leaf 5825)],
  branch [(0, leaf 5826), (1, leaf 5827)],
  branch [(0, leaf 5828), (1, leaf 5829)],
  branch [(0, leaf 5824), (1, leaf 5825)],
  branch [(0, leaf 5830), (1, leaf 5827)],
  branch [(0, leaf 5831), (1, leaf 5827)],
  branch [(0, leaf 5832), (1, leaf 5827)],
  branch [(0, leaf 5828), (1, leaf 5829)],
  branch [(0, leaf 5824), (1, leaf 5825)],
  branch [(0, leaf 5832), (1, leaf 5827)],
  branch [(0, leaf 5833), (1, leaf 5834)],
  branch [(0, leaf 5835), (1, leaf 5834)],
  branch [(0, leaf 5836), (1, leaf 5834)],
  branch [(0, leaf 5837), (1, leaf 5838)],
  branch [(0, leaf 5839), (1, leaf 5840)],
  branch [(0, leaf 5833), (1, leaf 5834)],
  branch [(0, leaf 5841), (1, leaf 5842)],
  branch [(0, leaf 5843), (1, leaf 5844)],
  branch [(0, leaf 5845), (1, leaf 5846)],
  branch [(0, leaf 5847), (1, leaf 5848)],
  branch [(0, leaf 5849), (1, leaf 5848)],
  branch [(0, leaf 5850), (1, leaf 5851)],
  branch [(0, leaf 5852), (1, leaf 5853)],
  branch [(0, leaf 5854), (1, leaf 5855)],
  branch [(0, leaf 5854), (1, leaf 5855)],
  branch [(0, leaf 5854), (1, leaf 5856)],
  branch [(0, leaf 5847), (1, leaf 5848)],
  branch [(0, leaf 5854), (1, leaf 5855)],
  branch [(0, leaf 5857), (1, leaf 5858)],
  branch [(0, leaf 5859), (1, leaf 5860)],
  branch [(0, leaf 5861), (1, leaf 5862)],
  branch [(0, leaf 5863), (1, leaf 5864)],
  branch [(0, leaf 5865), (1, leaf 5866)],
  branch [(0, leaf 5867), (1, leaf 5866)],
  branch [(0, leaf 5868), (1, leaf 5866)],
  branch [(0, leaf 5869), (1, leaf 5870)],
  branch [(0, leaf 5830), (1, leaf 5871)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5872), (1, leaf 5873)],
  branch [(0, leaf 5872), (1, leaf 5873)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 5888) (leaf 0))

private theorem checked5888_5892 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5892) :
    checkRoot i = true :=
  checkBlock_sound (start := 5888) (count := 4) rfl i hl hh
private theorem checked5892_5896 (i : Nat) (hl : 5892 ≤ i) (hh : i < 5896) :
    checkRoot i = true :=
  checkBlock_sound (start := 5892) (count := 4) rfl i hl hh
private theorem checked5888_5896 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5896) :
    checkRoot i = true :=
  replay_split checked5888_5892 checked5892_5896 i hl hh
private theorem checked5896_5900 (i : Nat) (hl : 5896 ≤ i) (hh : i < 5900) :
    checkRoot i = true :=
  checkBlock_sound (start := 5896) (count := 4) rfl i hl hh
private theorem checked5900_5904 (i : Nat) (hl : 5900 ≤ i) (hh : i < 5904) :
    checkRoot i = true :=
  checkBlock_sound (start := 5900) (count := 4) rfl i hl hh
private theorem checked5896_5904 (i : Nat) (hl : 5896 ≤ i) (hh : i < 5904) :
    checkRoot i = true :=
  replay_split checked5896_5900 checked5900_5904 i hl hh
private theorem checked5888_5904 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5904) :
    checkRoot i = true :=
  replay_split checked5888_5896 checked5896_5904 i hl hh
private theorem checked5904_5908 (i : Nat) (hl : 5904 ≤ i) (hh : i < 5908) :
    checkRoot i = true :=
  checkBlock_sound (start := 5904) (count := 4) rfl i hl hh
private theorem checked5908_5912 (i : Nat) (hl : 5908 ≤ i) (hh : i < 5912) :
    checkRoot i = true :=
  checkBlock_sound (start := 5908) (count := 4) rfl i hl hh
private theorem checked5904_5912 (i : Nat) (hl : 5904 ≤ i) (hh : i < 5912) :
    checkRoot i = true :=
  replay_split checked5904_5908 checked5908_5912 i hl hh
private theorem checked5912_5916 (i : Nat) (hl : 5912 ≤ i) (hh : i < 5916) :
    checkRoot i = true :=
  checkBlock_sound (start := 5912) (count := 4) rfl i hl hh
private theorem checked5916_5920 (i : Nat) (hl : 5916 ≤ i) (hh : i < 5920) :
    checkRoot i = true :=
  checkBlock_sound (start := 5916) (count := 4) rfl i hl hh
private theorem checked5912_5920 (i : Nat) (hl : 5912 ≤ i) (hh : i < 5920) :
    checkRoot i = true :=
  replay_split checked5912_5916 checked5916_5920 i hl hh
private theorem checked5904_5920 (i : Nat) (hl : 5904 ≤ i) (hh : i < 5920) :
    checkRoot i = true :=
  replay_split checked5904_5912 checked5912_5920 i hl hh
private theorem checked5888_5920 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5920) :
    checkRoot i = true :=
  replay_split checked5888_5904 checked5904_5920 i hl hh
private theorem checked5920_5924 (i : Nat) (hl : 5920 ≤ i) (hh : i < 5924) :
    checkRoot i = true :=
  checkBlock_sound (start := 5920) (count := 4) rfl i hl hh
private theorem checked5924_5928 (i : Nat) (hl : 5924 ≤ i) (hh : i < 5928) :
    checkRoot i = true :=
  checkBlock_sound (start := 5924) (count := 4) rfl i hl hh
private theorem checked5920_5928 (i : Nat) (hl : 5920 ≤ i) (hh : i < 5928) :
    checkRoot i = true :=
  replay_split checked5920_5924 checked5924_5928 i hl hh
private theorem checked5928_5932 (i : Nat) (hl : 5928 ≤ i) (hh : i < 5932) :
    checkRoot i = true :=
  checkBlock_sound (start := 5928) (count := 4) rfl i hl hh
private theorem checked5932_5936 (i : Nat) (hl : 5932 ≤ i) (hh : i < 5936) :
    checkRoot i = true :=
  checkBlock_sound (start := 5932) (count := 4) rfl i hl hh
private theorem checked5928_5936 (i : Nat) (hl : 5928 ≤ i) (hh : i < 5936) :
    checkRoot i = true :=
  replay_split checked5928_5932 checked5932_5936 i hl hh
private theorem checked5920_5936 (i : Nat) (hl : 5920 ≤ i) (hh : i < 5936) :
    checkRoot i = true :=
  replay_split checked5920_5928 checked5928_5936 i hl hh
private theorem checked5936_5940 (i : Nat) (hl : 5936 ≤ i) (hh : i < 5940) :
    checkRoot i = true :=
  checkBlock_sound (start := 5936) (count := 4) rfl i hl hh
private theorem checked5940_5944 (i : Nat) (hl : 5940 ≤ i) (hh : i < 5944) :
    checkRoot i = true :=
  checkBlock_sound (start := 5940) (count := 4) rfl i hl hh
private theorem checked5936_5944 (i : Nat) (hl : 5936 ≤ i) (hh : i < 5944) :
    checkRoot i = true :=
  replay_split checked5936_5940 checked5940_5944 i hl hh
private theorem checked5944_5948 (i : Nat) (hl : 5944 ≤ i) (hh : i < 5948) :
    checkRoot i = true :=
  checkBlock_sound (start := 5944) (count := 4) rfl i hl hh
private theorem checked5948_5952 (i : Nat) (hl : 5948 ≤ i) (hh : i < 5952) :
    checkRoot i = true :=
  checkBlock_sound (start := 5948) (count := 4) rfl i hl hh
private theorem checked5944_5952 (i : Nat) (hl : 5944 ≤ i) (hh : i < 5952) :
    checkRoot i = true :=
  replay_split checked5944_5948 checked5948_5952 i hl hh
private theorem checked5936_5952 (i : Nat) (hl : 5936 ≤ i) (hh : i < 5952) :
    checkRoot i = true :=
  replay_split checked5936_5944 checked5944_5952 i hl hh
private theorem checked5920_5952 (i : Nat) (hl : 5920 ≤ i) (hh : i < 5952) :
    checkRoot i = true :=
  replay_split checked5920_5936 checked5936_5952 i hl hh
private theorem checked5888_5952 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5952) :
    checkRoot i = true :=
  replay_split checked5888_5920 checked5920_5952 i hl hh
private theorem checked5952_5956 (i : Nat) (hl : 5952 ≤ i) (hh : i < 5956) :
    checkRoot i = true :=
  checkBlock_sound (start := 5952) (count := 4) rfl i hl hh
private theorem checked5956_5960 (i : Nat) (hl : 5956 ≤ i) (hh : i < 5960) :
    checkRoot i = true :=
  checkBlock_sound (start := 5956) (count := 4) rfl i hl hh
private theorem checked5952_5960 (i : Nat) (hl : 5952 ≤ i) (hh : i < 5960) :
    checkRoot i = true :=
  replay_split checked5952_5956 checked5956_5960 i hl hh
private theorem checked5960_5964 (i : Nat) (hl : 5960 ≤ i) (hh : i < 5964) :
    checkRoot i = true :=
  checkBlock_sound (start := 5960) (count := 4) rfl i hl hh
private theorem checked5964_5968 (i : Nat) (hl : 5964 ≤ i) (hh : i < 5968) :
    checkRoot i = true :=
  checkBlock_sound (start := 5964) (count := 4) rfl i hl hh
private theorem checked5960_5968 (i : Nat) (hl : 5960 ≤ i) (hh : i < 5968) :
    checkRoot i = true :=
  replay_split checked5960_5964 checked5964_5968 i hl hh
private theorem checked5952_5968 (i : Nat) (hl : 5952 ≤ i) (hh : i < 5968) :
    checkRoot i = true :=
  replay_split checked5952_5960 checked5960_5968 i hl hh
private theorem checked5968_5972 (i : Nat) (hl : 5968 ≤ i) (hh : i < 5972) :
    checkRoot i = true :=
  checkBlock_sound (start := 5968) (count := 4) rfl i hl hh
private theorem checked5972_5976 (i : Nat) (hl : 5972 ≤ i) (hh : i < 5976) :
    checkRoot i = true :=
  checkBlock_sound (start := 5972) (count := 4) rfl i hl hh
private theorem checked5968_5976 (i : Nat) (hl : 5968 ≤ i) (hh : i < 5976) :
    checkRoot i = true :=
  replay_split checked5968_5972 checked5972_5976 i hl hh
private theorem checked5976_5980 (i : Nat) (hl : 5976 ≤ i) (hh : i < 5980) :
    checkRoot i = true :=
  checkBlock_sound (start := 5976) (count := 4) rfl i hl hh
private theorem checked5980_5984 (i : Nat) (hl : 5980 ≤ i) (hh : i < 5984) :
    checkRoot i = true :=
  checkBlock_sound (start := 5980) (count := 4) rfl i hl hh
private theorem checked5976_5984 (i : Nat) (hl : 5976 ≤ i) (hh : i < 5984) :
    checkRoot i = true :=
  replay_split checked5976_5980 checked5980_5984 i hl hh
private theorem checked5968_5984 (i : Nat) (hl : 5968 ≤ i) (hh : i < 5984) :
    checkRoot i = true :=
  replay_split checked5968_5976 checked5976_5984 i hl hh
private theorem checked5952_5984 (i : Nat) (hl : 5952 ≤ i) (hh : i < 5984) :
    checkRoot i = true :=
  replay_split checked5952_5968 checked5968_5984 i hl hh
private theorem checked5984_5988 (i : Nat) (hl : 5984 ≤ i) (hh : i < 5988) :
    checkRoot i = true :=
  checkBlock_sound (start := 5984) (count := 4) rfl i hl hh
private theorem checked5988_5992 (i : Nat) (hl : 5988 ≤ i) (hh : i < 5992) :
    checkRoot i = true :=
  checkBlock_sound (start := 5988) (count := 4) rfl i hl hh
private theorem checked5984_5992 (i : Nat) (hl : 5984 ≤ i) (hh : i < 5992) :
    checkRoot i = true :=
  replay_split checked5984_5988 checked5988_5992 i hl hh
private theorem checked5992_5996 (i : Nat) (hl : 5992 ≤ i) (hh : i < 5996) :
    checkRoot i = true :=
  checkBlock_sound (start := 5992) (count := 4) rfl i hl hh
private theorem checked5996_6000 (i : Nat) (hl : 5996 ≤ i) (hh : i < 6000) :
    checkRoot i = true :=
  checkBlock_sound (start := 5996) (count := 4) rfl i hl hh
private theorem checked5992_6000 (i : Nat) (hl : 5992 ≤ i) (hh : i < 6000) :
    checkRoot i = true :=
  replay_split checked5992_5996 checked5996_6000 i hl hh
private theorem checked5984_6000 (i : Nat) (hl : 5984 ≤ i) (hh : i < 6000) :
    checkRoot i = true :=
  replay_split checked5984_5992 checked5992_6000 i hl hh
private theorem checked6000_6004 (i : Nat) (hl : 6000 ≤ i) (hh : i < 6004) :
    checkRoot i = true :=
  checkBlock_sound (start := 6000) (count := 4) rfl i hl hh
private theorem checked6004_6008 (i : Nat) (hl : 6004 ≤ i) (hh : i < 6008) :
    checkRoot i = true :=
  checkBlock_sound (start := 6004) (count := 4) rfl i hl hh
private theorem checked6000_6008 (i : Nat) (hl : 6000 ≤ i) (hh : i < 6008) :
    checkRoot i = true :=
  replay_split checked6000_6004 checked6004_6008 i hl hh
private theorem checked6008_6012 (i : Nat) (hl : 6008 ≤ i) (hh : i < 6012) :
    checkRoot i = true :=
  checkBlock_sound (start := 6008) (count := 4) rfl i hl hh
private theorem checked6012_6016 (i : Nat) (hl : 6012 ≤ i) (hh : i < 6016) :
    checkRoot i = true :=
  checkBlock_sound (start := 6012) (count := 4) rfl i hl hh
private theorem checked6008_6016 (i : Nat) (hl : 6008 ≤ i) (hh : i < 6016) :
    checkRoot i = true :=
  replay_split checked6008_6012 checked6012_6016 i hl hh
private theorem checked6000_6016 (i : Nat) (hl : 6000 ≤ i) (hh : i < 6016) :
    checkRoot i = true :=
  replay_split checked6000_6008 checked6008_6016 i hl hh
private theorem checked5984_6016 (i : Nat) (hl : 5984 ≤ i) (hh : i < 6016) :
    checkRoot i = true :=
  replay_split checked5984_6000 checked6000_6016 i hl hh
private theorem checked5952_6016 (i : Nat) (hl : 5952 ≤ i) (hh : i < 6016) :
    checkRoot i = true :=
  replay_split checked5952_5984 checked5984_6016 i hl hh
private theorem checked5888_6016 (i : Nat) (hl : 5888 ≤ i) (hh : i < 6016) :
    checkRoot i = true :=
  replay_split checked5888_5952 checked5952_6016 i hl hh

theorem covered (i : Nat) (hl : 5888 ≤ i)
    (hh : i < 6016) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked5888_6016 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots5888
