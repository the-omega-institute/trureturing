/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5888
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block2/Roots5888.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5888

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 9620), (1, leaf 9608)],
  branch [(0, leaf 9616), (1, leaf 9617)],
  branch [(0, leaf 9626), (1, leaf 9624)],
  branch [(0, leaf 9623), (1, leaf 9624)],
  branch [(0, leaf 9734), (1, leaf 9690)],
  branch [(0, leaf 9735), (1, leaf 9736)],
  branch [(0, leaf 9697), (1, leaf 9737)],
  branch [(0, leaf 9738), (1, leaf 9739)],
  branch [(0, leaf 9740), (1, leaf 9741)],
  branch [(0, leaf 9742), (1, leaf 9743)],
  branch [(0, leaf 9742), (1, leaf 9743)],
  branch [(0, leaf 9744), (1, leaf 9745)],
  branch [(0, leaf 9746), (1, leaf 9747)],
  branch [(0, leaf 9744), (1, leaf 9745)],
  branch [(0, leaf 9748), (1, leaf 9749)],
  branch [(0, leaf 9748), (1, leaf 9749)],
  branch [(0, leaf 9750), (1, leaf 9751)],
  branch [(0, leaf 9752), (1, leaf 9753)],
  branch [(0, leaf 9754), (1, leaf 9755)],
  branch [(0, leaf 9756), (1, leaf 9757)],
  branch [(0, leaf 9758), (1, leaf 9759)],
  branch [(0, leaf 9760), (1, leaf 9761)],
  branch [(0, leaf 9762), (1, leaf 9763)],
  branch [(0, leaf 9764), (1, leaf 9765)],
  branch [(0, leaf 9758), (1, leaf 9759)],
  branch [(0, leaf 9760), (1, leaf 9761)],
  branch [(0, leaf 9762), (1, leaf 9763)],
  branch [(0, leaf 9762), (1, leaf 9763)],
  branch [(0, leaf 9762), (1, leaf 9766)],
  branch [(0, leaf 9758), (1, leaf 9759)],
  branch [(0, leaf 9760), (1, leaf 9761)],
  branch [(0, leaf 9762), (1, leaf 9763)],
  branch [(0, leaf 9760), (1, leaf 9761)],
  branch [(0, leaf 9762), (1, leaf 9763)],
  branch [(0, leaf 9760), (1, leaf 9761)],
  branch [(0, leaf 9767), (1, leaf 9768)],
  branch [(0, leaf 9756), (1, leaf 9757)],
  branch [(0, leaf 9762), (1, leaf 9763)],
  branch [(0, leaf 9769), (1, leaf 9765)],
  branch [(0, leaf 9756), (1, leaf 9757)],
  branch [(0, leaf 9758), (1, leaf 9759)],
  branch [(0, leaf 9762), (1, leaf 9763)],
  branch [(0, leaf 9770), (1, leaf 9768)],
  branch [(0, leaf 9767), (1, leaf 9768)],
  branch [(0, leaf 9771), (1, leaf 9772)],
  branch [(0, leaf 9773), (1, leaf 9774), (3, leaf 9775)],
  branch [(0, leaf 9776), (1, leaf 9777), (3, leaf 9778)],
  branch [(0, leaf 9779), (1, leaf 9780)],
  branch [(0, leaf 9781), (1, leaf 9782)],
  branch [(0, leaf 9773), (1, leaf 9774), (3, leaf 9775)],
  branch [(0, leaf 9783), (1, leaf 9784)],
  branch [(0, leaf 9776), (1, leaf 9780)],
  branch [(0, leaf 9776), (1, leaf 9777), (3, leaf 9778)],
  branch [(0, leaf 9776), (1, leaf 9777), (3, leaf 9778)],
  branch [(0, leaf 9779), (1, leaf 9780)],
  branch [(0, leaf 9781), (1, leaf 9782)],
  branch [(0, leaf 9781), (1, leaf 9782)],
  branch [(0, leaf 9785), (1, leaf 9772)],
  branch [(0, leaf 9771), (1, leaf 9772)],
  branch [(0, leaf 9776), (1, leaf 9780)],
  branch [(0, leaf 9771), (1, leaf 9772)],
  branch [(0, leaf 9776), (1, leaf 9780)],
  branch [(0, leaf 9776), (1, leaf 9780)],
  branch [(0, leaf 9786), (1, leaf 9787)],
  branch [(0, leaf 9788), (1, leaf 9789)],
  branch [(0, leaf 9790), (1, leaf 9791)],
  branch [(0, leaf 9792), (1, leaf 9793)],
  branch [(0, leaf 9790), (1, leaf 9791)],
  branch [(0, leaf 9794), (1, leaf 9795)],
  branch [(0, leaf 9796), (1, leaf 9797)],
  branch [(0, leaf 9798), (1, leaf 9797)],
  branch [(0, leaf 9799), (1, leaf 9800)],
  branch [(0, leaf 9801), (1, leaf 9800)],
  branch [(0, leaf 9802), (1, leaf 9800)],
  branch [(0, leaf 9803), (1, leaf 9804)],
  branch [(0, leaf 9805), (1, leaf 9804)],
  branch [(0, leaf 9803), (1, leaf 9804)],
  branch [(0, leaf 9806), (1, leaf 9807)],
  branch [(0, leaf 9808), (1, leaf 9809)],
  branch [(0, leaf 9810), (1, leaf 9807)],
  branch [(0, leaf 9810), (1, leaf 9807)],
  branch [(0, leaf 9811), (1, leaf 9812)],
  branch [(0, leaf 9813), (1, leaf 9814)],
  branch [(0, leaf 9815), (1, leaf 9809)],
  branch [(0, leaf 9813), (1, leaf 9814)],
  branch [(0, leaf 9806), (1, leaf 9807)],
  branch [(0, leaf 9816), (1, leaf 9817)],
  branch [(0, leaf 9818), (1, leaf 9807)],
  branch [(0, leaf 9819), (1, leaf 9820)],
  branch [(0, leaf 9821), (1, leaf 9822)],
  branch [(0, leaf 9823), (1, leaf 9824)],
  branch [(0, leaf 9825), (1, leaf 9820)],
  branch [(0, leaf 9826), (1, leaf 9827)],
  branch [(0, leaf 9828), (1, leaf 9829)],
  branch [(0, leaf 9830), (1, leaf 9831)],
  branch [(0, leaf 9823), (1, leaf 9824)],
  branch [(0, leaf 9832), (1, leaf 9820)],
  branch [(0, leaf 9830), (1, leaf 9831)],
  branch [(0, leaf 9833), (1, leaf 9834)],
  branch [(0, leaf 9835), (1, leaf 9834)],
  branch [(0, leaf 9836), (1, leaf 9837)],
  branch [(0, leaf 9838), (1, leaf 9839)],
  branch [(0, leaf 9840), (1, leaf 9841)],
  branch [(0, leaf 9833), (1, leaf 9834)],
  branch [(0, leaf 9842), (1, leaf 9843)],
  branch [(0, leaf 9844), (1, leaf 9845)],
  branch [(0, leaf 9846), (1, leaf 9847)],
  branch [(0, leaf 9848), (1, leaf 9849)],
  branch [(0, leaf 9850), (1, leaf 9851)],
  branch [(0, leaf 9852), (1, leaf 9853)],
  branch [(0, leaf 9854), (1, leaf 9855)],
  branch [(0, leaf 9856), (1, leaf 9857)],
  branch [(0, leaf 9856), (1, leaf 9857)],
  branch [(0, leaf 9856), (1, leaf 9858)],
  branch [(0, leaf 9848), (1, leaf 9849)],
  branch [(0, leaf 9856), (1, leaf 9857)],
  branch [(0, leaf 9859), (1, leaf 9860)],
  branch [(0, leaf 9861), (1, leaf 9862)],
  branch [(0, leaf 9863), (1, leaf 9864)],
  branch [(0, leaf 9865), (1, leaf 9866)],
  branch [(0, leaf 9867), (1, leaf 9862)],
  branch [(0, leaf 9868), (1, leaf 9869)],
  branch [(0, leaf 9870), (1, leaf 9869)],
  branch [(0, leaf 9871), (1, leaf 9872)],
  branch [(0, leaf 9873), (1, leaf 9874)],
  branch [(0, leaf 9875), (1, leaf 9876)],
  branch [(0, leaf 9875), (1, leaf 9877)],
  branch [(0, leaf 9875), (1, leaf 9878)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots5888
