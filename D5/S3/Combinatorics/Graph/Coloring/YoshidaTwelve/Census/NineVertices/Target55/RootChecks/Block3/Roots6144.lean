/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block3/Roots6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block3/Roots6144.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots6144

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 6006), (1, leaf 6007)],
  branch [(0, leaf 6006), (1, leaf 6007)],
  branch [(0, leaf 6008), (1, leaf 6009)],
  branch [(0, leaf 6006), (1, leaf 6007)],
  branch [(0, leaf 6006), (1, leaf 6007)],
  branch [(0, leaf 6010), (1, leaf 6009)],
  branch [(0, leaf 6011), (1, leaf 6012)],
  branch [(0, leaf 6013), (1, leaf 6014)],
  branch [(0, leaf 6015), (1, leaf 6016)],
  branch [(0, leaf 6017), (1, leaf 6018)],
  branch [(0, leaf 6019), (1, leaf 6020)],
  branch [(0, leaf 6019), (1, leaf 6020)],
  branch [(0, leaf 6021), (1, leaf 6022)],
  branch [(0, leaf 6023), (1, leaf 6024)],
  branch [(0, leaf 6017), (1, leaf 6018)],
  branch [(0, leaf 6019), (1, leaf 6020)],
  branch [(0, leaf 6023), (1, leaf 6024)],
  branch [(0, leaf 6025), (1, leaf 6026)],
  branch [(0, leaf 6027), (1, leaf 6028)],
  branch [(0, leaf 6029), (1, leaf 6030)],
  branch [(0, leaf 6019), (1, leaf 6031)],
  branch [(0, leaf 6032), (1, leaf 6033)],
  branch [(0, leaf 6034), (1, leaf 6035)],
  branch [(0, leaf 6034), (1, leaf 6035)],
  branch [(0, leaf 6036), (1, leaf 6037)],
  branch [(0, leaf 6038), (1, leaf 6037)],
  branch [(0, leaf 6039), (1, leaf 6040)],
  branch [(0, leaf 6041), (1, leaf 6042)],
  branch [(0, leaf 6043), (1, leaf 6044)],
  branch [(0, leaf 6045), (1, leaf 6046)],
  branch [(0, leaf 6047), (1, leaf 6048)],
  branch [(0, leaf 6049), (1, leaf 6050)],
  branch [(0, leaf 6051), (1, leaf 6052)],
  branch [(0, leaf 6053), (1, leaf 6054)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots6144
