/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3840
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block1/Roots3840.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3840

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 7740), (1, leaf 7741)],
  branch [(0, leaf 7736), (1, leaf 7737)],
  branch [(0, leaf 7725), (1, leaf 7726)],
  branch [(0, leaf 7729), (1, leaf 7730)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7742), (2, leaf 7743)],
  branch [(0, leaf 7744), (128, leaf 7745), (129, leaf 7746), (131, leaf 7747)],
  branch [(0, leaf 7748), (1, leaf 7749)],
  branch [(0, leaf 7750), (1, leaf 7751)],
  branch [(0, leaf 7752), (1, leaf 7753)],
  branch [(0, leaf 7754), (1, leaf 7755)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7754), (1, leaf 7755)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7748), (1, leaf 7749)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7750), (1, leaf 7751)],
  branch [(0, leaf 7750), (1, leaf 7751)],
  branch [(0, leaf 7748), (1, leaf 7749)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7758), (1, leaf 7759)],
  branch [(0, leaf 7752), (1, leaf 7753)],
  branch [(0, leaf 7754), (1, leaf 7755)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7752), (1, leaf 7753)],
  branch [(0, leaf 7754), (1, leaf 7755)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7754), (1, leaf 7755)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7748), (1, leaf 7749)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7750), (1, leaf 7751)],
  branch [(0, leaf 7760), (1, leaf 7761)],
  branch [(0, leaf 7758), (1, leaf 7759)],
  branch [(0, leaf 7752), (1, leaf 7753)],
  branch [(0, leaf 7754), (1, leaf 7755)],
  branch [(0, leaf 7756), (1, leaf 7757)],
  branch [(0, leaf 7762), (128, leaf 7763), (129, leaf 7764), (131, leaf 7765)],
  branch [(0, leaf 7766), (1, leaf 7767)],
  branch [(0, leaf 7768), (1, leaf 7769)],
  branch [(0, leaf 7770), (1, leaf 7771)],
  branch [(0, leaf 7772), (1, leaf 7773)],
  branch [(0, leaf 7770), (1, leaf 7771)],
  branch [(0, leaf 7774), (1, leaf 7775)],
  branch [(0, leaf 7768), (1, leaf 7769)],
  branch [(0, leaf 7766), (1, leaf 7767)],
  branch [(0, leaf 7768), (1, leaf 7769)],
  branch [(0, leaf 7770), (1, leaf 7771)],
  branch [(0, leaf 7772), (1, leaf 7773)],
  branch [(0, leaf 7770), (1, leaf 7771)],
  branch [(0, leaf 7776), (1, leaf 7777)],
  branch [(0, leaf 7774), (1, leaf 7775)],
  branch [(0, leaf 7768), (1, leaf 7769)],
  branch [(0, leaf 7778), (128, leaf 7779), (129, leaf 7780), (131, leaf 7781)],
  branch [(0, leaf 7782), (1, leaf 7783)],
  branch [(0, leaf 7784), (1, leaf 7785)],
  branch [(0, leaf 7786), (1, leaf 7787)],
  branch [(0, leaf 7788), (1, leaf 7789)],
  branch [(0, leaf 7790), (1, leaf 7791)],
  branch [(0, leaf 7782), (1, leaf 7783)],
  branch [(0, leaf 7784), (1, leaf 7785)],
  branch [(0, leaf 7786), (1, leaf 7787)],
  branch [(0, leaf 7782), (1, leaf 7783)],
  branch [(0, leaf 7784), (1, leaf 7785)],
  branch [(0, leaf 7786), (1, leaf 7787)],
  branch [(0, leaf 7786), (1, leaf 7787)],
  branch [(0, leaf 7786), (1, leaf 7792)],
  branch [(0, leaf 7690), (1, leaf 7793)],
  branch [(0, leaf 7699), (1, leaf 7700)],
  branch [(0, leaf 7790), (1, leaf 7791)],
  branch [(0, leaf 7786), (1, leaf 7787)],
  branch [(0, leaf 7794), (1, leaf 7795)],
  branch [(0, leaf 7796), (1, leaf 7797)],
  branch [(0, leaf 7798), (1, leaf 7799)],
  branch [(0, leaf 7794), (1, leaf 7795)],
  branch [(0, leaf 7800), (1, leaf 7801)],
  branch [(0, leaf 7802), (1, leaf 7803)],
  branch [(0, leaf 7794), (1, leaf 7795)],
  branch [(0, leaf 7800), (1, leaf 7801)],
  branch [(0, leaf 7804), (1, leaf 7803)],
  branch [(0, leaf 7794), (1, leaf 7795)],
  branch [(0, leaf 7805), (1, leaf 7806)],
  branch [(0, leaf 7800), (1, leaf 7801)],
  branch [(0, leaf 7807), (1, leaf 7803)],
  branch [(0, leaf 7808), (1, leaf 7809)],
  branch [(0, leaf 7810), (1, leaf 7811)],
  branch [(0, leaf 7796), (1, leaf 7797)],
  branch [(0, leaf 7798), (1, leaf 7799)],
  branch [(0, leaf 7794), (1, leaf 7795)],
  branch [(0, leaf 7800), (1, leaf 7801)],
  branch [(0, leaf 7812), (2, leaf 7813)],
  branch [(0, leaf 7814), (128, leaf 7815), (129, leaf 7816), (131, leaf 7817)],
  branch [(0, leaf 7705), (1, leaf 7706)],
  branch [(0, leaf 7717), (1, leaf 7718)],
  branch [(0, leaf 7707), (1, leaf 7708)],
  branch [(0, leaf 7709), (1, leaf 7710)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7705), (1, leaf 7706)],
  branch [(0, leaf 7719), (1, leaf 7720)],
  branch [(0, leaf 7707), (1, leaf 7708)],
  branch [(0, leaf 7711), (1, leaf 7712)],
  branch [(0, leaf 7721), (1, leaf 7722)],
  branch [(0, leaf 7723), (1, leaf 7724)],
  branch [(0, leaf 7736), (1, leaf 7737)],
  branch [(0, leaf 7729), (1, leaf 7730)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7733), (1, leaf 7724)],
  branch [(0, leaf 7723), (1, leaf 7724)],
  branch [(0, leaf 7740), (1, leaf 7741)],
  branch [(0, leaf 7736), (1, leaf 7737)],
  branch [(0, leaf 7727), (1, leaf 7728)],
  branch [(0, leaf 7818), (1, leaf 7819)],
  branch [(0, leaf 7820), (1, leaf 7821)],
  branch [(0, leaf 7822), (1, leaf 7823)],
  branch [(0, leaf 7824), (1, leaf 7825)],
  branch [(0, leaf 7818), (1, leaf 7819)],
  branch [(0, leaf 7820), (1, leaf 7821)],
  branch [(0, leaf 7824), (1, leaf 7825)],
  branch [(0, leaf 7826), (128, leaf 7827), (129, leaf 7828), (131, leaf 7829)],
  branch [(0, leaf 7699), (1, leaf 7700)],
  branch [(0, leaf 7830), (1, leaf 7831)],
  branch [(0, leaf 7832), (1, leaf 7833)],
  branch [(0, leaf 7699), (1, leaf 7700)],
  branch [(0, leaf 7834), (1, leaf 7835)],
  branch [(0, leaf 7836), (1, leaf 7837)],
  branch [(0, leaf 7838), (1, leaf 7839), (3, leaf 7840), (7, leaf 7841), (15, leaf 7842)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots3840
