/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3840
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block1/Roots3840.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3840

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5043), (1, leaf 5008)],
  branch [(0, leaf 5040), (1, leaf 5008)],
  branch [(0, leaf 5031), (1, leaf 5032)],
  branch [(0, leaf 5041), (1, leaf 5042)],
  branch [(0, leaf 5033), (1, leaf 5034)],
  branch [(0, leaf 5027), (1, leaf 5028)],
  branch [(0, leaf 5029), (1, leaf 5030)],
  branch [(0, leaf 5044), (128, leaf 5045)],
  branch [(0, leaf 5046), (1, leaf 5047)],
  branch [(0, leaf 5048), (1, leaf 5049)],
  branch [(0, leaf 5050), (1, leaf 5051)],
  branch [(0, leaf 5052), (1, leaf 5053)],
  branch [(0, leaf 5054), (1, leaf 5055)],
  branch [(0, leaf 5056), (1, leaf 5053)],
  branch [(0, leaf 5054), (1, leaf 5057)],
  branch [(0, leaf 5046), (1, leaf 5047)],
  branch [(0, leaf 5054), (1, leaf 5058)],
  branch [(0, leaf 5048), (1, leaf 5059)],
  branch [(0, leaf 5048), (1, leaf 5059)],
  branch [(0, leaf 5046), (1, leaf 5047)],
  branch [(0, leaf 5054), (1, leaf 5058)],
  branch [(0, leaf 5060), (1, leaf 5061)],
  branch [(0, leaf 5050), (1, leaf 5051)],
  branch [(0, leaf 5052), (1, leaf 5053)],
  branch [(0, leaf 5054), (1, leaf 5055)],
  branch [(0, leaf 5050), (1, leaf 5051)],
  branch [(0, leaf 5052), (1, leaf 5053)],
  branch [(0, leaf 5054), (1, leaf 5055)],
  branch [(0, leaf 5056), (1, leaf 5053)],
  branch [(0, leaf 5054), (1, leaf 5057)],
  branch [(0, leaf 5046), (1, leaf 5047)],
  branch [(0, leaf 5054), (1, leaf 5058)],
  branch [(0, leaf 5048), (1, leaf 5059)],
  branch [(0, leaf 5062), (1, leaf 5063)],
  branch [(0, leaf 5060), (1, leaf 5061)],
  branch [(0, leaf 5050), (1, leaf 5051)],
  branch [(0, leaf 5052), (1, leaf 5053)],
  branch [(0, leaf 5054), (1, leaf 5055)],
  branch [(0, leaf 5064), (128, leaf 5065)],
  branch [(0, leaf 5066), (1, leaf 5067)],
  branch [(0, leaf 5068), (1, leaf 5069)],
  branch [(0, leaf 5070), (1, leaf 5071)],
  branch [(0, leaf 5072), (1, leaf 5073)],
  branch [(0, leaf 5074), (1, leaf 5071)],
  branch [(0, leaf 5075), (1, leaf 5076)],
  branch [(0, leaf 5068), (1, leaf 5069)],
  branch [(0, leaf 5066), (1, leaf 5067)],
  branch [(0, leaf 5068), (1, leaf 5069)],
  branch [(0, leaf 5070), (1, leaf 5071)],
  branch [(0, leaf 5072), (1, leaf 5073)],
  branch [(0, leaf 5074), (1, leaf 5071)],
  branch [(0, leaf 5077), (1, leaf 5076)],
  branch [(0, leaf 5075), (1, leaf 5076)],
  branch [(0, leaf 5068), (1, leaf 5069)],
  branch [(0, leaf 5078), (128, leaf 5079)],
  branch [(0, leaf 5080), (1, leaf 5081)],
  branch [(0, leaf 5082), (1, leaf 5083)],
  branch [(0, leaf 5084), (1, leaf 5085)],
  branch [(0, leaf 5086), (1, leaf 5087)],
  branch [(0, leaf 5088), (1, leaf 5087)],
  branch [(0, leaf 5089), (1, leaf 5081)],
  branch [(0, leaf 5090), (1, leaf 5083)],
  branch [(0, leaf 5091), (1, leaf 5085)],
  branch [(0, leaf 5080), (1, leaf 5081)],
  branch [(0, leaf 5082), (1, leaf 5083)],
  branch [(0, leaf 5084), (1, leaf 5085)],
  branch [(0, leaf 5091), (1, leaf 5085)],
  branch [(0, leaf 5092), (1, leaf 5085)],
  branch [(0, leaf 5093), (1, leaf 5094)],
  branch [(0, leaf 5095), (1, leaf 5087)],
  branch [(0, leaf 5088), (1, leaf 5087)],
  branch [(0, leaf 5091), (1, leaf 5085)],
  branch [(0, leaf 5035), (1, leaf 5096)],
  branch [(0, leaf 5040), (1, leaf 5096)],
  branch [(0, leaf 5097), (1, leaf 5096)],
  branch [(0, leaf 5041), (1, leaf 5096)],
  branch [(0, leaf 5098), (1, leaf 5099)],
  branch [(0, leaf 5100), (1, leaf 5101)],
  branch [(0, leaf 5041), (1, leaf 5096)],
  branch [(0, leaf 5098), (1, leaf 5099)],
  branch [(0, leaf 5100), (1, leaf 5101)],
  branch [(0, leaf 5035), (1, leaf 5096)],
  branch [(0, leaf 5102), (1, leaf 5096)],
  branch [(0, leaf 5098), (1, leaf 5099)],
  branch [(0, leaf 5100), (1, leaf 5103)],
  branch [(0, leaf 5104), (1, leaf 5105)],
  branch [(0, leaf 5106), (1, leaf 5096)],
  branch [(0, leaf 5040), (1, leaf 5096)],
  branch [(0, leaf 5097), (1, leaf 5096)],
  branch [(0, leaf 5041), (1, leaf 5096)],
  branch [(0, leaf 5098), (1, leaf 5099)],
  branch [(0, leaf 5100), (1, leaf 5101)],
  branch [(0, leaf 5107), (128, leaf 5108)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5109), (1, leaf 5110)],
  branch [(0, leaf 5111), (1, leaf 5112)],
  branch [(0, leaf 5113), (1, leaf 5114)],
  branch [(0, leaf 5115), (1, leaf 5020)],
  branch [(0, leaf 5115), (1, leaf 5020)],
  branch [(0, leaf 5013), (1, leaf 5014)],
  branch [(0, leaf 5116), (1, leaf 5117)],
  branch [(0, leaf 5111), (1, leaf 5112)],
  branch [(0, leaf 5115), (1, leaf 5020)],
  branch [(0, leaf 5118), (1, leaf 5028)],
  branch [(0, leaf 5029), (1, leaf 5030)],
  branch [(0, leaf 5119), (1, leaf 5008)],
  branch [(0, leaf 5120), (1, leaf 5121)],
  branch [(0, leaf 5122), (1, leaf 5034)],
  branch [(0, leaf 5029), (1, leaf 5030)],
  branch [(0, leaf 5029), (1, leaf 5030)],
  branch [(0, leaf 5123), (1, leaf 5008)],
  branch [(0, leaf 5119), (1, leaf 5008)],
  branch [(0, leaf 5122), (1, leaf 5034)],
  branch [(0, leaf 5124), (1, leaf 5096)],
  branch [(0, leaf 5125), (1, leaf 5096)],
  branch [(0, leaf 5126), (1, leaf 5096)],
  branch [(0, leaf 5127), (1, leaf 5128)],
  branch [(0, leaf 5095), (1, leaf 5096)],
  branch [(0, leaf 5125), (1, leaf 5096)],
  branch [(0, leaf 5127), (1, leaf 5128)],
  branch [(0, leaf 5129), (128, leaf 5130)],
  branch [(0, leaf 5089), (1, leaf 5081)],
  branch [(0, leaf 5090), (1, leaf 5083)],
  branch [(0, leaf 5091), (1, leaf 5085)],
  branch [(0, leaf 5095), (1, leaf 5087)],
  branch [(0, leaf 5131), (1, leaf 5096)],
  branch [(0, leaf 5132), (1, leaf 5133)],
  branch [(0, leaf 5134), (1, leaf 5135), (3, leaf 5136), (7, leaf 5137), (15, leaf 5138)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 3840) (leaf 0))

private theorem checked3840_3844 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3844) :
    checkRoot i = true :=
  checkBlock_sound (start := 3840) (count := 4) rfl i hl hh
private theorem checked3844_3848 (i : Nat) (hl : 3844 ≤ i) (hh : i < 3848) :
    checkRoot i = true :=
  checkBlock_sound (start := 3844) (count := 4) rfl i hl hh
private theorem checked3840_3848 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3848) :
    checkRoot i = true :=
  replay_split checked3840_3844 checked3844_3848 i hl hh
private theorem checked3848_3852 (i : Nat) (hl : 3848 ≤ i) (hh : i < 3852) :
    checkRoot i = true :=
  checkBlock_sound (start := 3848) (count := 4) rfl i hl hh
private theorem checked3852_3856 (i : Nat) (hl : 3852 ≤ i) (hh : i < 3856) :
    checkRoot i = true :=
  checkBlock_sound (start := 3852) (count := 4) rfl i hl hh
private theorem checked3848_3856 (i : Nat) (hl : 3848 ≤ i) (hh : i < 3856) :
    checkRoot i = true :=
  replay_split checked3848_3852 checked3852_3856 i hl hh
private theorem checked3840_3856 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3856) :
    checkRoot i = true :=
  replay_split checked3840_3848 checked3848_3856 i hl hh
private theorem checked3856_3860 (i : Nat) (hl : 3856 ≤ i) (hh : i < 3860) :
    checkRoot i = true :=
  checkBlock_sound (start := 3856) (count := 4) rfl i hl hh
private theorem checked3860_3864 (i : Nat) (hl : 3860 ≤ i) (hh : i < 3864) :
    checkRoot i = true :=
  checkBlock_sound (start := 3860) (count := 4) rfl i hl hh
private theorem checked3856_3864 (i : Nat) (hl : 3856 ≤ i) (hh : i < 3864) :
    checkRoot i = true :=
  replay_split checked3856_3860 checked3860_3864 i hl hh
private theorem checked3864_3868 (i : Nat) (hl : 3864 ≤ i) (hh : i < 3868) :
    checkRoot i = true :=
  checkBlock_sound (start := 3864) (count := 4) rfl i hl hh
private theorem checked3868_3872 (i : Nat) (hl : 3868 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  checkBlock_sound (start := 3868) (count := 4) rfl i hl hh
private theorem checked3864_3872 (i : Nat) (hl : 3864 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  replay_split checked3864_3868 checked3868_3872 i hl hh
private theorem checked3856_3872 (i : Nat) (hl : 3856 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  replay_split checked3856_3864 checked3864_3872 i hl hh
private theorem checked3840_3872 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3872) :
    checkRoot i = true :=
  replay_split checked3840_3856 checked3856_3872 i hl hh
private theorem checked3872_3876 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3876) :
    checkRoot i = true :=
  checkBlock_sound (start := 3872) (count := 4) rfl i hl hh
private theorem checked3876_3880 (i : Nat) (hl : 3876 ≤ i) (hh : i < 3880) :
    checkRoot i = true :=
  checkBlock_sound (start := 3876) (count := 4) rfl i hl hh
private theorem checked3872_3880 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3880) :
    checkRoot i = true :=
  replay_split checked3872_3876 checked3876_3880 i hl hh
private theorem checked3880_3884 (i : Nat) (hl : 3880 ≤ i) (hh : i < 3884) :
    checkRoot i = true :=
  checkBlock_sound (start := 3880) (count := 4) rfl i hl hh
private theorem checked3884_3888 (i : Nat) (hl : 3884 ≤ i) (hh : i < 3888) :
    checkRoot i = true :=
  checkBlock_sound (start := 3884) (count := 4) rfl i hl hh
private theorem checked3880_3888 (i : Nat) (hl : 3880 ≤ i) (hh : i < 3888) :
    checkRoot i = true :=
  replay_split checked3880_3884 checked3884_3888 i hl hh
private theorem checked3872_3888 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3888) :
    checkRoot i = true :=
  replay_split checked3872_3880 checked3880_3888 i hl hh
private theorem checked3888_3892 (i : Nat) (hl : 3888 ≤ i) (hh : i < 3892) :
    checkRoot i = true :=
  checkBlock_sound (start := 3888) (count := 4) rfl i hl hh
private theorem checked3892_3896 (i : Nat) (hl : 3892 ≤ i) (hh : i < 3896) :
    checkRoot i = true :=
  checkBlock_sound (start := 3892) (count := 4) rfl i hl hh
private theorem checked3888_3896 (i : Nat) (hl : 3888 ≤ i) (hh : i < 3896) :
    checkRoot i = true :=
  replay_split checked3888_3892 checked3892_3896 i hl hh
private theorem checked3896_3900 (i : Nat) (hl : 3896 ≤ i) (hh : i < 3900) :
    checkRoot i = true :=
  checkBlock_sound (start := 3896) (count := 4) rfl i hl hh
private theorem checked3900_3904 (i : Nat) (hl : 3900 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  checkBlock_sound (start := 3900) (count := 4) rfl i hl hh
private theorem checked3896_3904 (i : Nat) (hl : 3896 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3896_3900 checked3900_3904 i hl hh
private theorem checked3888_3904 (i : Nat) (hl : 3888 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3888_3896 checked3896_3904 i hl hh
private theorem checked3872_3904 (i : Nat) (hl : 3872 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3872_3888 checked3888_3904 i hl hh
private theorem checked3840_3904 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3904) :
    checkRoot i = true :=
  replay_split checked3840_3872 checked3872_3904 i hl hh
private theorem checked3904_3908 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3908) :
    checkRoot i = true :=
  checkBlock_sound (start := 3904) (count := 4) rfl i hl hh
private theorem checked3908_3912 (i : Nat) (hl : 3908 ≤ i) (hh : i < 3912) :
    checkRoot i = true :=
  checkBlock_sound (start := 3908) (count := 4) rfl i hl hh
private theorem checked3904_3912 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3912) :
    checkRoot i = true :=
  replay_split checked3904_3908 checked3908_3912 i hl hh
private theorem checked3912_3916 (i : Nat) (hl : 3912 ≤ i) (hh : i < 3916) :
    checkRoot i = true :=
  checkBlock_sound (start := 3912) (count := 4) rfl i hl hh
private theorem checked3916_3920 (i : Nat) (hl : 3916 ≤ i) (hh : i < 3920) :
    checkRoot i = true :=
  checkBlock_sound (start := 3916) (count := 4) rfl i hl hh
private theorem checked3912_3920 (i : Nat) (hl : 3912 ≤ i) (hh : i < 3920) :
    checkRoot i = true :=
  replay_split checked3912_3916 checked3916_3920 i hl hh
private theorem checked3904_3920 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3920) :
    checkRoot i = true :=
  replay_split checked3904_3912 checked3912_3920 i hl hh
private theorem checked3920_3924 (i : Nat) (hl : 3920 ≤ i) (hh : i < 3924) :
    checkRoot i = true :=
  checkBlock_sound (start := 3920) (count := 4) rfl i hl hh
private theorem checked3924_3928 (i : Nat) (hl : 3924 ≤ i) (hh : i < 3928) :
    checkRoot i = true :=
  checkBlock_sound (start := 3924) (count := 4) rfl i hl hh
private theorem checked3920_3928 (i : Nat) (hl : 3920 ≤ i) (hh : i < 3928) :
    checkRoot i = true :=
  replay_split checked3920_3924 checked3924_3928 i hl hh
private theorem checked3928_3932 (i : Nat) (hl : 3928 ≤ i) (hh : i < 3932) :
    checkRoot i = true :=
  checkBlock_sound (start := 3928) (count := 4) rfl i hl hh
private theorem checked3932_3936 (i : Nat) (hl : 3932 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  checkBlock_sound (start := 3932) (count := 4) rfl i hl hh
private theorem checked3928_3936 (i : Nat) (hl : 3928 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  replay_split checked3928_3932 checked3932_3936 i hl hh
private theorem checked3920_3936 (i : Nat) (hl : 3920 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  replay_split checked3920_3928 checked3928_3936 i hl hh
private theorem checked3904_3936 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3936) :
    checkRoot i = true :=
  replay_split checked3904_3920 checked3920_3936 i hl hh
private theorem checked3936_3940 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3940) :
    checkRoot i = true :=
  checkBlock_sound (start := 3936) (count := 4) rfl i hl hh
private theorem checked3940_3944 (i : Nat) (hl : 3940 ≤ i) (hh : i < 3944) :
    checkRoot i = true :=
  checkBlock_sound (start := 3940) (count := 4) rfl i hl hh
private theorem checked3936_3944 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3944) :
    checkRoot i = true :=
  replay_split checked3936_3940 checked3940_3944 i hl hh
private theorem checked3944_3948 (i : Nat) (hl : 3944 ≤ i) (hh : i < 3948) :
    checkRoot i = true :=
  checkBlock_sound (start := 3944) (count := 4) rfl i hl hh
private theorem checked3948_3952 (i : Nat) (hl : 3948 ≤ i) (hh : i < 3952) :
    checkRoot i = true :=
  checkBlock_sound (start := 3948) (count := 4) rfl i hl hh
private theorem checked3944_3952 (i : Nat) (hl : 3944 ≤ i) (hh : i < 3952) :
    checkRoot i = true :=
  replay_split checked3944_3948 checked3948_3952 i hl hh
private theorem checked3936_3952 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3952) :
    checkRoot i = true :=
  replay_split checked3936_3944 checked3944_3952 i hl hh
private theorem checked3952_3956 (i : Nat) (hl : 3952 ≤ i) (hh : i < 3956) :
    checkRoot i = true :=
  checkBlock_sound (start := 3952) (count := 4) rfl i hl hh
private theorem checked3956_3960 (i : Nat) (hl : 3956 ≤ i) (hh : i < 3960) :
    checkRoot i = true :=
  checkBlock_sound (start := 3956) (count := 4) rfl i hl hh
private theorem checked3952_3960 (i : Nat) (hl : 3952 ≤ i) (hh : i < 3960) :
    checkRoot i = true :=
  replay_split checked3952_3956 checked3956_3960 i hl hh
private theorem checked3960_3964 (i : Nat) (hl : 3960 ≤ i) (hh : i < 3964) :
    checkRoot i = true :=
  checkBlock_sound (start := 3960) (count := 4) rfl i hl hh
private theorem checked3964_3968 (i : Nat) (hl : 3964 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  checkBlock_sound (start := 3964) (count := 4) rfl i hl hh
private theorem checked3960_3968 (i : Nat) (hl : 3960 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3960_3964 checked3964_3968 i hl hh
private theorem checked3952_3968 (i : Nat) (hl : 3952 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3952_3960 checked3960_3968 i hl hh
private theorem checked3936_3968 (i : Nat) (hl : 3936 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3936_3952 checked3952_3968 i hl hh
private theorem checked3904_3968 (i : Nat) (hl : 3904 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3904_3936 checked3936_3968 i hl hh
private theorem checked3840_3968 (i : Nat) (hl : 3840 ≤ i) (hh : i < 3968) :
    checkRoot i = true :=
  replay_split checked3840_3904 checked3904_3968 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3840 ≤ i)
    (hh : i < 3968) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3840_3968 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots3840
