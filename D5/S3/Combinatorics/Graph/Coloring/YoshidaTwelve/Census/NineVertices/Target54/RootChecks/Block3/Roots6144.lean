/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block3/Roots6144
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block3/Roots6144.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots6144

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7262), (1, leaf 7263)],
  branch [(0, leaf 7258), (1, leaf 7264)],
  branch [(0, leaf 7256), (1, leaf 7257)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7258), (1, leaf 7259)],
  branch [(0, leaf 7260), (1, leaf 7265)],
  branch [(0, leaf 7266), (1, leaf 7267)],
  branch [(0, leaf 7268), (1, leaf 7269)],
  branch [(0, leaf 7270), (1, leaf 7271)],
  branch [(0, leaf 7272), (1, leaf 7273)],
  branch [(0, leaf 7274), (1, leaf 7275)],
  branch [(0, leaf 7274), (1, leaf 7275)],
  branch [(0, leaf 7276), (1, leaf 7277)],
  branch [(0, leaf 7278), (1, leaf 7279)],
  branch [(0, leaf 7272), (1, leaf 7273)],
  branch [(0, leaf 7274), (1, leaf 7275)],
  branch [(0, leaf 7278), (1, leaf 7279)],
  branch [(0, leaf 7280), (1, leaf 7281)],
  branch [(0, leaf 7282), (1, leaf 7283)],
  branch [(0, leaf 7284), (1, leaf 7285)],
  branch [(0, leaf 7286), (1, leaf 7275)],
  branch [(0, leaf 7287), (1, leaf 7288)],
  branch [(0, leaf 7289), (1, leaf 7290)],
  branch [(0, leaf 7289), (1, leaf 7290)],
  branch [(0, leaf 7291), (1, leaf 7292)],
  branch [(0, leaf 7293), (1, leaf 7294)],
  branch [(0, leaf 7295), (1, leaf 7296)],
  branch [(0, leaf 7297), (1, leaf 7298)],
  branch [(0, leaf 7299), (1, leaf 7300)],
  branch [(0, leaf 7301), (1, leaf 7302)],
  branch [(0, leaf 7303), (1, leaf 7304)],
  branch [(0, leaf 7305), (1, leaf 7306)],
  branch [(0, leaf 7307), (1, leaf 7308)],
  branch [(0, leaf 7309), (1, leaf 7310)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 6144 ≤ i)
    (hh : i < 6178) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked6144_6178 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots6144
