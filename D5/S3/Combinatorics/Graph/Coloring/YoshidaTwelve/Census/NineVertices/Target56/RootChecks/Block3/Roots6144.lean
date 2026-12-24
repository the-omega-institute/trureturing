/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block3/Roots6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block3/Roots6144.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots6144

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 10039), (1, leaf 10033)],
  branch [(0, leaf 10040), (1, leaf 10033)],
  branch [(0, leaf 10034), (1, leaf 10035)],
  branch [(0, leaf 10041), (1, leaf 10033)],
  branch [(0, leaf 10036), (1, leaf 10033)],
  branch [(0, leaf 10037), (1, leaf 10042)],
  branch [(0, leaf 10043), (1, leaf 10044)],
  branch [(0, leaf 10045), (1, leaf 10044)],
  branch [(0, leaf 10046), (1, leaf 10047)],
  branch [(0, leaf 10048), (1, leaf 10049)],
  branch [(0, leaf 10050), (1, leaf 10051)],
  branch [(0, leaf 10050), (1, leaf 10051)],
  branch [(0, leaf 10052), (1, leaf 10053)],
  branch [(0, leaf 10054), (1, leaf 10055)],
  branch [(0, leaf 10048), (1, leaf 10049)],
  branch [(0, leaf 10050), (1, leaf 10051)],
  branch [(0, leaf 10054), (1, leaf 10055)],
  branch [(0, leaf 10056), (1, leaf 10057)],
  branch [(0, leaf 10058), (1, leaf 10059)],
  branch [(0, leaf 10060), (1, leaf 10061)],
  branch [(0, leaf 10062), (1, leaf 10051)],
  branch [(0, leaf 10063), (1, leaf 10064)],
  branch [(0, leaf 10065), (1, leaf 10066)],
  branch [(0, leaf 10067), (1, leaf 10066)],
  branch [(0, leaf 10068), (1, leaf 10069)],
  branch [(0, leaf 10070), (1, leaf 10071)],
  branch [(0, leaf 10072), (1, leaf 10073)],
  branch [(0, leaf 10074), (1, leaf 10075)],
  branch [(0, leaf 10076), (1, leaf 10077)],
  branch [(0, leaf 10078), (1, leaf 10079)],
  branch [(0, leaf 10080), (1, leaf 10081)],
  branch [(0, leaf 10082), (1, leaf 10083)],
  branch [(0, leaf 10084), (1, leaf 10085)],
  branch [(0, leaf 10086), (1, leaf 10087)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 6144) (leaf 0))

private theorem checked6144_6148 (i : Nat) (hl : 6144 ≤ i) (hh : i < 6148) :
    checkRoot i = true :=
  checkBlock_sound (start := 6144) (count := 4) rfl i hl hh
private theorem checked6148_6152 (i : Nat) (hl : 6148 ≤ i) (hh : i < 6152) :
    checkRoot i = true :=
  checkBlock_sound (start := 6148) (count := 4) rfl i hl hh
private theorem checked6144_6152 (i : Nat) (hl : 6144 ≤ i) (hh : i < 6152) :
    checkRoot i = true :=
  replay_split checked6144_6148 checked6148_6152 i hl hh
private theorem checked6152_6156 (i : Nat) (hl : 6152 ≤ i) (hh : i < 6156) :
    checkRoot i = true :=
  checkBlock_sound (start := 6152) (count := 4) rfl i hl hh
private theorem checked6156_6160 (i : Nat) (hl : 6156 ≤ i) (hh : i < 6160) :
    checkRoot i = true :=
  checkBlock_sound (start := 6156) (count := 4) rfl i hl hh
private theorem checked6152_6160 (i : Nat) (hl : 6152 ≤ i) (hh : i < 6160) :
    checkRoot i = true :=
  replay_split checked6152_6156 checked6156_6160 i hl hh
private theorem checked6144_6160 (i : Nat) (hl : 6144 ≤ i) (hh : i < 6160) :
    checkRoot i = true :=
  replay_split checked6144_6152 checked6152_6160 i hl hh
private theorem checked6160_6164 (i : Nat) (hl : 6160 ≤ i) (hh : i < 6164) :
    checkRoot i = true :=
  checkBlock_sound (start := 6160) (count := 4) rfl i hl hh
private theorem checked6164_6168 (i : Nat) (hl : 6164 ≤ i) (hh : i < 6168) :
    checkRoot i = true :=
  checkBlock_sound (start := 6164) (count := 4) rfl i hl hh
private theorem checked6160_6168 (i : Nat) (hl : 6160 ≤ i) (hh : i < 6168) :
    checkRoot i = true :=
  replay_split checked6160_6164 checked6164_6168 i hl hh
private theorem checked6168_6172 (i : Nat) (hl : 6168 ≤ i) (hh : i < 6172) :
    checkRoot i = true :=
  checkBlock_sound (start := 6168) (count := 4) rfl i hl hh
private theorem checked6172_6176 (i : Nat) (hl : 6172 ≤ i) (hh : i < 6176) :
    checkRoot i = true :=
  checkBlock_sound (start := 6172) (count := 4) rfl i hl hh
private theorem checked6176_6178 (i : Nat) (hl : 6176 ≤ i) (hh : i < 6178) :
    checkRoot i = true :=
  checkBlock_sound (start := 6176) (count := 2) rfl i hl hh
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

theorem covered (i : Nat) (hl : 6144 ≤ i)
    (hh : i < 6178) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked6144_6178 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots6144
