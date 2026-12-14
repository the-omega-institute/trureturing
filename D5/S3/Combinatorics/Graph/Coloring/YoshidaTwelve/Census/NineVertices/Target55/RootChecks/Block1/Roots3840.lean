/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3840
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block1/Roots3840.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3840

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 4412), (1, leaf 4413)],
  branch [(0, leaf 4410), (1, leaf 4411)],
  branch [(0, leaf 4402), (1, leaf 4403)],
  branch [(0, leaf 4406), (1, leaf 4407)],
  branch [(0, leaf 4404), (1, leaf 4405)],
  branch [(0, leaf 4398), (1, leaf 4399)],
  branch [(0, leaf 4400), (1, leaf 4401)],
  branch [(0, leaf 4414), (128, leaf 4415), (129, leaf 4416), (131, leaf 4383)],
  branch [(0, leaf 4417), (1, leaf 4418)],
  branch [(0, leaf 4419), (1, leaf 4420)],
  branch [(0, leaf 4421), (1, leaf 4422)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4417), (1, leaf 4418)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4419), (1, leaf 4420)],
  branch [(0, leaf 4419), (1, leaf 4420)],
  branch [(0, leaf 4417), (1, leaf 4418)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4427), (1, leaf 4428)],
  branch [(0, leaf 4421), (1, leaf 4422)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4421), (1, leaf 4422)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4417), (1, leaf 4418)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4419), (1, leaf 4420)],
  branch [(0, leaf 4429), (1, leaf 4430)],
  branch [(0, leaf 4427), (1, leaf 4428)],
  branch [(0, leaf 4421), (1, leaf 4422)],
  branch [(0, leaf 4423), (1, leaf 4424)],
  branch [(0, leaf 4425), (1, leaf 4426)],
  branch [(0, leaf 4431), (128, leaf 4432), (129, leaf 4433), (131, leaf 4434)],
  branch [(0, leaf 4435), (1, leaf 4436)],
  branch [(0, leaf 4437), (1, leaf 4438)],
  branch [(0, leaf 4439), (1, leaf 4440)],
  branch [(0, leaf 4441), (1, leaf 4442)],
  branch [(0, leaf 4439), (1, leaf 4440)],
  branch [(0, leaf 4443), (1, leaf 4444)],
  branch [(0, leaf 4437), (1, leaf 4438)],
  branch [(0, leaf 4435), (1, leaf 4436)],
  branch [(0, leaf 4437), (1, leaf 4438)],
  branch [(0, leaf 4439), (1, leaf 4440)],
  branch [(0, leaf 4441), (1, leaf 4442)],
  branch [(0, leaf 4439), (1, leaf 4440)],
  branch [(0, leaf 4378), (1, leaf 4445)],
  branch [(0, leaf 4443), (1, leaf 4444)],
  branch [(0, leaf 4437), (1, leaf 4438)],
  branch [(0, leaf 4446), (128, leaf 4447), (129, leaf 4445)],
  branch [(0, leaf 4365), (1, leaf 4366)],
  branch [(0, leaf 4367), (1, leaf 4368)],
  branch [(0, leaf 4369), (1, leaf 4370)],
  branch [(0, leaf 4376), (1, leaf 4377)],
  branch [(0, leaf 4374), (1, leaf 4375)],
  branch [(0, leaf 4365), (1, leaf 4366)],
  branch [(0, leaf 4367), (1, leaf 4368)],
  branch [(0, leaf 4369), (1, leaf 4370)],
  branch [(0, leaf 4365), (1, leaf 4366)],
  branch [(0, leaf 4367), (1, leaf 4368)],
  branch [(0, leaf 4369), (1, leaf 4370)],
  branch [(0, leaf 4369), (1, leaf 4370)],
  branch [(0, leaf 4369), (1, leaf 4370)],
  branch [(0, leaf 4448), (1, leaf 4372)],
  branch [(0, leaf 4378), (1, leaf 4379)],
  branch [(0, leaf 4374), (1, leaf 4375)],
  branch [(0, leaf 4369), (1, leaf 4370)],
  branch [(0, leaf 4449), (1, leaf 4407)],
  branch [(0, leaf 4450), (1, leaf 4411)],
  branch [(0, leaf 4451), (1, leaf 4403)],
  branch [(0, leaf 4449), (1, leaf 4407)],
  branch [(0, leaf 4452), (1, leaf 4399)],
  branch [(0, leaf 4453), (1, leaf 4454)],
  branch [(0, leaf 4449), (1, leaf 4407)],
  branch [(0, leaf 4452), (1, leaf 4399)],
  branch [(0, leaf 4453), (1, leaf 4454)],
  branch [(0, leaf 4449), (1, leaf 4407)],
  branch [(0, leaf 4455), (1, leaf 4405)],
  branch [(0, leaf 4452), (1, leaf 4399)],
  branch [(0, leaf 4453), (1, leaf 4454)],
  branch [(0, leaf 4456), (1, leaf 4457)],
  branch [(0, leaf 4458), (1, leaf 4413)],
  branch [(0, leaf 4450), (1, leaf 4411)],
  branch [(0, leaf 4451), (1, leaf 4403)],
  branch [(0, leaf 4449), (1, leaf 4407)],
  branch [(0, leaf 4452), (1, leaf 4399)],
  branch [(0, leaf 4453), (1, leaf 4454)],
  branch [(0, leaf 4459), (128, leaf 4460), (129, leaf 4416), (131, leaf 4383)],
  branch [(0, leaf 4384), (1, leaf 4385)],
  branch [(0, leaf 4394), (1, leaf 4461)],
  branch [(0, leaf 4386), (1, leaf 4461)],
  branch [(0, leaf 4388), (1, leaf 4389)],
  branch [(0, leaf 4390), (1, leaf 4391)],
  branch [(0, leaf 4390), (1, leaf 4391)],
  branch [(0, leaf 4384), (1, leaf 4385)],
  branch [(0, leaf 4396), (1, leaf 4461)],
  branch [(0, leaf 4386), (1, leaf 4461)],
  branch [(0, leaf 4390), (1, leaf 4391)],
  branch [(0, leaf 4398), (1, leaf 4399)],
  branch [(0, leaf 4400), (1, leaf 4401)],
  branch [(0, leaf 4410), (1, leaf 4411)],
  branch [(0, leaf 4406), (1, leaf 4407)],
  branch [(0, leaf 4404), (1, leaf 4405)],
  branch [(0, leaf 4400), (1, leaf 4401)],
  branch [(0, leaf 4400), (1, leaf 4401)],
  branch [(0, leaf 4412), (1, leaf 4413)],
  branch [(0, leaf 4410), (1, leaf 4411)],
  branch [(0, leaf 4404), (1, leaf 4405)],
  branch [(0, leaf 4462), (1, leaf 4463)],
  branch [(0, leaf 4464), (1, leaf 4465)],
  branch [(0, leaf 4466), (1, leaf 4467)],
  branch [(0, leaf 4468), (1, leaf 4469)],
  branch [(0, leaf 4378), (1, leaf 4445)],
  branch [(0, leaf 4464), (1, leaf 4465)],
  branch [(0, leaf 4468), (1, leaf 4469)],
  branch [(0, leaf 4470), (128, leaf 4471), (129, leaf 4445)],
  branch [(0, leaf 4365), (1, leaf 4366)],
  branch [(0, leaf 4367), (1, leaf 4368)],
  branch [(0, leaf 4369), (1, leaf 4370)],
  branch [(0, leaf 4378), (1, leaf 4472)],
  branch [(0, leaf 4378), (1, leaf 4473)],
  branch [(0, leaf 4474), (1, leaf 4475)],
  branch [(0, leaf 4476), (1, leaf 4477), (3, leaf 4478), (7, leaf 4479), (15, leaf 4480)]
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

theorem covered (i : Nat) (hl : 3840 ≤ i)
    (hh : i < 3968) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked3840_3968 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots3840
