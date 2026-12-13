/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5888
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block2/Roots5888.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5888

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6926), (1, leaf 6927)],
  branch [(0, leaf 6930), (1, leaf 6931)],
  branch [(0, leaf 6933), (1, leaf 6923)],
  branch [(0, leaf 6932), (1, leaf 6923)],
  branch [(0, leaf 6880), (1, leaf 6934)],
  branch [(0, leaf 6885), (1, leaf 6886)],
  branch [(0, leaf 6887), (1, leaf 6888)],
  branch [(0, leaf 6935), (1, leaf 6936)],
  branch [(0, leaf 6937), (1, leaf 6938)],
  branch [(0, leaf 6939), (1, leaf 6940)],
  branch [(0, leaf 6939), (1, leaf 6940)],
  branch [(0, leaf 6941), (1, leaf 6942)],
  branch [(0, leaf 6943), (1, leaf 6944)],
  branch [(0, leaf 6941), (1, leaf 6942)],
  branch [(0, leaf 6945), (1, leaf 6946)],
  branch [(0, leaf 6945), (1, leaf 6946)],
  branch [(0, leaf 6947), (1, leaf 6948)],
  branch [(0, leaf 6949), (1, leaf 6950)],
  branch [(0, leaf 6951), (1, leaf 6952)],
  branch [(0, leaf 6953), (1, leaf 6954)],
  branch [(0, leaf 6955), (1, leaf 6956)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6959), (1, leaf 6960)],
  branch [(0, leaf 6961), (1, leaf 6962)],
  branch [(0, leaf 6955), (1, leaf 6956)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6963), (1, leaf 6964)],
  branch [(0, leaf 6965), (1, leaf 6966)],
  branch [(0, leaf 6967), (1, leaf 6968)],
  branch [(0, leaf 6955), (1, leaf 6956)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6963), (1, leaf 6964)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6965), (1, leaf 6969)],
  branch [(0, leaf 6957), (1, leaf 6958)],
  branch [(0, leaf 6970), (1, leaf 6971)],
  branch [(0, leaf 6953), (1, leaf 6954)],
  branch [(0, leaf 6959), (1, leaf 6960)],
  branch [(0, leaf 6961), (1, leaf 6962)],
  branch [(0, leaf 6953), (1, leaf 6954)],
  branch [(0, leaf 6955), (1, leaf 6956)],
  branch [(0, leaf 6959), (1, leaf 6960)],
  branch [(0, leaf 6972), (1, leaf 6971)],
  branch [(0, leaf 6970), (1, leaf 6971)],
  branch [(0, leaf 6973), (1, leaf 6974)],
  branch [(0, leaf 6955), (1, leaf 6975)],
  branch [(0, leaf 6976), (1, leaf 6977)],
  branch [(0, leaf 6976), (1, leaf 6978)],
  branch [(0, leaf 6979), (1, leaf 6980)],
  branch [(0, leaf 6955), (1, leaf 6975)],
  branch [(0, leaf 6981), (1, leaf 6982)],
  branch [(0, leaf 6976), (1, leaf 6983)],
  branch [(0, leaf 6976), (1, leaf 6983)],
  branch [(0, leaf 6976), (1, leaf 6977)],
  branch [(0, leaf 6976), (1, leaf 6978)],
  branch [(0, leaf 6979), (1, leaf 6980)],
  branch [(0, leaf 6984), (1, leaf 6985)],
  branch [(0, leaf 6986), (1, leaf 6987)],
  branch [(0, leaf 6973), (1, leaf 6974)],
  branch [(0, leaf 6976), (1, leaf 6988)],
  branch [(0, leaf 6973), (1, leaf 6974)],
  branch [(0, leaf 6976), (1, leaf 6988)],
  branch [(0, leaf 6976), (1, leaf 6977)],
  branch [(0, leaf 6989), (1, leaf 6990)],
  branch [(0, leaf 6991), (1, leaf 6992)],
  branch [(0, leaf 6993), (1, leaf 6994)],
  branch [(0, leaf 6995), (1, leaf 6996)],
  branch [(0, leaf 6993), (1, leaf 6994)],
  branch [(0, leaf 6997), (1, leaf 6998)],
  branch [(0, leaf 6999), (1, leaf 7000)],
  branch [(0, leaf 7001), (1, leaf 7000)],
  branch [(0, leaf 7002), (1, leaf 7003)],
  branch [(0, leaf 7002), (1, leaf 7003)],
  branch [(0, leaf 7002), (1, leaf 7003)],
  branch [(0, leaf 7004), (1, leaf 7005)],
  branch [(0, leaf 7006), (1, leaf 7005)],
  branch [(0, leaf 7004), (1, leaf 7005)],
  branch [(0, leaf 7007), (1, leaf 7008)],
  branch [(0, leaf 7009), (1, leaf 7010)],
  branch [(0, leaf 7011), (1, leaf 7012)],
  branch [(0, leaf 7011), (1, leaf 7012)],
  branch [(0, leaf 7013), (1, leaf 7014)],
  branch [(0, leaf 7015), (1, leaf 7016)],
  branch [(0, leaf 7009), (1, leaf 7010)],
  branch [(0, leaf 7017), (1, leaf 7018)],
  branch [(0, leaf 7007), (1, leaf 7008)],
  branch [(0, leaf 7019), (1, leaf 7020)],
  branch [(0, leaf 7021), (1, leaf 7022)],
  branch [(0, leaf 7023), (1, leaf 7024)],
  branch [(0, leaf 7025), (1, leaf 7026)],
  branch [(0, leaf 7027), (1, leaf 7028)],
  branch [(0, leaf 7023), (1, leaf 7024)],
  branch [(0, leaf 7029), (1, leaf 7030)],
  branch [(0, leaf 7031), (1, leaf 7032)],
  branch [(0, leaf 7033), (1, leaf 7034)],
  branch [(0, leaf 7027), (1, leaf 7028)],
  branch [(0, leaf 7023), (1, leaf 7024)],
  branch [(0, leaf 7033), (1, leaf 7034)],
  branch [(0, leaf 7035), (1, leaf 7036)],
  branch [(0, leaf 6890), (1, leaf 7037)],
  branch [(0, leaf 7038), (1, leaf 7039)],
  branch [(0, leaf 7040), (1, leaf 7041)],
  branch [(0, leaf 7042), (1, leaf 7043)],
  branch [(0, leaf 7035), (1, leaf 7036)],
  branch [(0, leaf 7044), (1, leaf 7045)],
  branch [(0, leaf 7046), (1, leaf 7047)],
  branch [(0, leaf 7048), (1, leaf 7049)],
  branch [(0, leaf 7050), (1, leaf 7051)],
  branch [(0, leaf 7052), (1, leaf 7053)],
  branch [(0, leaf 7054), (1, leaf 7055)],
  branch [(0, leaf 7056), (1, leaf 7057)],
  branch [(0, leaf 7058), (1, leaf 7059)],
  branch [(0, leaf 7058), (1, leaf 7060)],
  branch [(0, leaf 7058), (1, leaf 7061)],
  branch [(0, leaf 7050), (1, leaf 7051)],
  branch [(0, leaf 7058), (1, leaf 7062)],
  branch [(0, leaf 7063), (1, leaf 7064)],
  branch [(0, leaf 7065), (1, leaf 7066)],
  branch [(0, leaf 7067), (1, leaf 7068)],
  branch [(0, leaf 7069), (1, leaf 7070)],
  branch [(0, leaf 7071), (1, leaf 7072)],
  branch [(0, leaf 7073), (1, leaf 7074)],
  branch [(0, leaf 7075), (1, leaf 7074)],
  branch [(0, leaf 7076), (1, leaf 7077)],
  branch [(0, leaf 7078), (1, leaf 7079)],
  branch [(0, leaf 7080), (1, leaf 7081)],
  branch [(0, leaf 7082), (1, leaf 7081)],
  branch [(0, leaf 7082), (1, leaf 7081)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 5888 ≤ i)
    (hh : i < 6016) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5888_6016 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots5888
