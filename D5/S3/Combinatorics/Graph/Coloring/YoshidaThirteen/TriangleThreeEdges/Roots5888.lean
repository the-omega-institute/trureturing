/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots5888
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 5888. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5888

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 23760), (1, leaf 24047), (2, leaf 23761), (3, leaf 24048)],
  branch [(0, leaf 23774), (1, leaf 23756), (2, leaf 23757), (3, leaf 23775)],
  branch [(0, leaf 23798), (1, leaf 24058), (3, leaf 24048), (128, leaf 23800)],
  branch [(0, leaf 24059), (1, leaf 24053), (3, leaf 24048), (128, leaf 24060)],
  branch [(0, leaf 23953), (1, leaf 24061), (2, leaf 23955), (3, leaf 24062)],
  branch [(0, leaf 24063), (1, leaf 24064), (2, leaf 24065), (3, leaf 24062)],
  branch [(0, leaf 23968), (1, leaf 24066), (2, leaf 23970), (3, leaf 24062)],
  branch [(0, leaf 24067), (1, leaf 24068), (2, leaf 24069), (3, leaf 24070)],
  branch [(0, leaf 24071), (1, leaf 24072), (2, leaf 24073), (3, leaf 24070)],
  branch [(0, leaf 24074), (1, leaf 24075), (2, leaf 24076), (3, leaf 24077)],
  branch [(0, leaf 24078), (1, leaf 24079), (2, leaf 24076), (3, leaf 24080), (7, leaf 24081)],
  branch [(0, leaf 24082), (1, leaf 24083), (2, leaf 24084), (3, leaf 24085)],
  branch [(0, leaf 24086), (1, leaf 24087), (2, leaf 24084), (3, leaf 24088), (7, leaf 24089)],
  branch [(0, leaf 24090), (1, leaf 24083), (2, leaf 24084), (3, leaf 24085)],
  branch [(0, leaf 24091), (1, leaf 24092), (2, leaf 24093), (3, leaf 24085)],
  branch [(0, leaf 24094), (1, leaf 24092), (2, leaf 24093), (3, leaf 24085)],
  branch [(0, leaf 24095), (1, leaf 24096), (2, leaf 24097), (3, leaf 24085)],
  branch [(0, leaf 24098), (1, leaf 24099), (2, leaf 24100), (3, leaf 24101), (7, leaf 24102)],
  branch [(0, leaf 24103), (1, leaf 24104), (2, leaf 24105), (3, leaf 24106), (7, leaf 24107), (15, leaf 24108)],
  branch [(0, leaf 24109), (1, leaf 24110), (2, leaf 24111), (3, leaf 24112), (7, leaf 24113), (15, leaf 24114), (31, leaf 24115)],
  branch [(0, leaf 23826), (1, leaf 24116), (2, leaf 24117), (3, leaf 23828), (7, leaf 23829), (15, leaf 24118)],
  branch [(0, leaf 23830), (1, leaf 24119), (2, leaf 24120), (3, leaf 24121)],
  branch [(0, leaf 24122), (1, leaf 24110), (2, leaf 24123), (3, leaf 24124)],
  branch [(0, leaf 24125), (1, leaf 23837), (2, leaf 24126), (3, leaf 24121)],
  branch [(0, leaf 24127), (1, leaf 24128), (2, leaf 24117), (3, leaf 23841), (7, leaf 23842), (15, leaf 24129)],
  branch [(0, leaf 24130), (1, leaf 23845), (2, leaf 24120), (3, leaf 24131), (7, leaf 24132)],
  branch [(0, leaf 24133), (1, leaf 23847), (2, leaf 24123), (3, leaf 24134)],
  branch [(0, leaf 24135), (1, leaf 23847), (2, leaf 24123), (3, leaf 24136)],
  branch [(0, leaf 24137), (1, leaf 23845), (2, leaf 24123), (3, leaf 24124)],
  branch [(0, leaf 24127), (1, leaf 24138), (2, leaf 24117), (3, leaf 24139), (7, leaf 24113), (15, leaf 24140)],
  branch [(0, leaf 24130), (1, leaf 24141), (2, leaf 24120), (3, leaf 24142), (7, leaf 24143), (15, leaf 24144)],
  branch [(0, leaf 24133), (1, leaf 24145), (2, leaf 24123), (3, leaf 24146), (7, leaf 24147), (15, leaf 24144)],
  branch [(0, leaf 24148), (1, leaf 24119), (2, leaf 24120), (3, leaf 24149), (7, leaf 24150)],
  branch [(0, leaf 24135), (1, leaf 24138), (2, leaf 24123), (3, leaf 24151), (7, leaf 24152)],
  branch [(0, leaf 24148), (1, leaf 23845), (2, leaf 24120), (3, leaf 24139), (7, leaf 24153)],
  branch [(0, leaf 24154), (1, leaf 24155), (2, leaf 24156), (3, leaf 24121)],
  branch [(0, leaf 24157), (1, leaf 24158), (2, leaf 24111), (3, leaf 24134)],
  branch [(0, leaf 24159), (1, leaf 23847), (2, leaf 24123), (3, leaf 24134)],
  branch [(0, leaf 24160), (1, leaf 23837), (2, leaf 24161), (3, leaf 24121)],
  branch [(0, leaf 24109), (1, leaf 24162), (2, leaf 24111), (3, leaf 24163), (7, leaf 24164), (15, leaf 24144)],
  branch [(0, leaf 23826), (1, leaf 24116), (2, leaf 24117), (3, leaf 23828), (7, leaf 24150)],
  branch [(0, leaf 24122), (1, leaf 24145), (2, leaf 24123), (3, leaf 24165)],
  branch [(0, leaf 24166), (1, leaf 24167), (3, leaf 24121), (128, leaf 24168)],
  branch [(0, leaf 24169), (1, leaf 24155), (3, leaf 24121), (128, leaf 24170)],
  branch [(0, leaf 24109), (1, leaf 24171), (2, leaf 24172), (3, leaf 24173), (7, leaf 24174), (15, leaf 24175)],
  branch [(0, leaf 24176), (1, leaf 24177), (2, leaf 24172), (3, leaf 24178), (7, leaf 24179), (15, leaf 24180)],
  branch [(0, leaf 24135), (1, leaf 24181), (2, leaf 24182), (3, leaf 24183), (7, leaf 24184), (15, leaf 24180)],
  branch [(0, leaf 24137), (1, leaf 23917), (2, leaf 24182), (3, leaf 24185)],
  branch [(0, leaf 24186), (1, leaf 23928), (2, leaf 24187), (3, leaf 24185)],
  branch [(0, leaf 24176), (1, leaf 24177), (2, leaf 24172), (3, leaf 24188), (7, leaf 24189), (15, leaf 24190)],
  branch [(0, leaf 24191), (1, leaf 24192), (2, leaf 24172), (3, leaf 24193), (7, leaf 24194)],
  branch [(0, leaf 24133), (1, leaf 23917), (2, leaf 24182), (3, leaf 24195), (7, leaf 24194)],
  branch [(0, leaf 24135), (1, leaf 24196), (2, leaf 24182), (3, leaf 24197), (7, leaf 24198), (15, leaf 24199)],
  branch [(0, leaf 24135), (1, leaf 24200), (2, leaf 24182), (3, leaf 24183), (7, leaf 24184), (15, leaf 24180)],
  branch [(0, leaf 24137), (1, leaf 23917), (2, leaf 24182), (3, leaf 24201)],
  branch [(0, leaf 24186), (1, leaf 23928), (2, leaf 24187), (3, leaf 24201)],
  branch [(0, leaf 24186), (1, leaf 23928), (2, leaf 24202), (3, leaf 24185)],
  branch [(0, leaf 24203), (1, leaf 24204), (2, leaf 24205), (3, leaf 24185)],
  branch [(0, leaf 24157), (1, leaf 24171), (2, leaf 24172), (3, leaf 24201)],
  branch [(0, leaf 24159), (1, leaf 23917), (2, leaf 24182), (3, leaf 24185)],
  branch [(0, leaf 24109), (1, leaf 24171), (2, leaf 24172), (3, leaf 24173), (7, leaf 24194)],
  branch [(0, leaf 24206), (1, leaf 23917), (2, leaf 24182), (3, leaf 24185)],
  branch [(0, leaf 24133), (1, leaf 23917), (2, leaf 24182), (3, leaf 24201)],
  branch [(0, leaf 24207), (1, leaf 23954), (2, leaf 24208), (3, leaf 24209)],
  branch [(0, leaf 24210), (1, leaf 24211), (2, leaf 24212), (3, leaf 24213)],
  branch [(0, leaf 24214), (1, leaf 24215), (2, leaf 24216), (3, leaf 24213)],
  branch [(0, leaf 24217), (1, leaf 24218), (2, leaf 24219), (3, leaf 24209)],
  branch [(0, leaf 24220), (1, leaf 24221), (2, leaf 24216), (3, leaf 24222)],
  branch [(0, leaf 24210), (1, leaf 24223), (2, leaf 24224), (3, leaf 24225)],
  branch [(0, leaf 24226), (1, leaf 24227), (2, leaf 24228), (3, leaf 24229)],
  branch [(0, leaf 24210), (1, leaf 24230), (2, leaf 24231), (3, leaf 24232)],
  branch [(0, leaf 24233), (1, leaf 23727), (2, leaf 24234), (3, leaf 24229)],
  branch [(0, leaf 24235), (1, leaf 23727), (3, leaf 24229), (4, leaf 24236)],
  branch [(0, leaf 24237), (1, leaf 23772), (2, leaf 24238), (3, leaf 24232)],
  branch [(0, leaf 24109), (1, leaf 24171), (2, leaf 24111), (3, leaf 24239)],
  branch [(0, leaf 24240), (1, leaf 24204), (2, leaf 24241), (3, leaf 24239)],
  branch [(0, leaf 24157), (1, leaf 24171), (2, leaf 24111), (3, leaf 24239)],
  branch [(0, leaf 24242), (1, leaf 24243), (2, leaf 24244), (3, leaf 24245)],
  branch [(0, leaf 24246), (1, leaf 24247), (2, leaf 24248), (3, leaf 24245)],
  branch [(0, leaf 24249), (1, leaf 24250), (2, leaf 24244), (3, leaf 24251)],
  branch [(0, leaf 24249), (1, leaf 24250), (2, leaf 24244), (3, leaf 24252), (7, leaf 24253)],
  branch [(0, leaf 24254), (1, leaf 24255), (2, leaf 24244), (3, leaf 24256), (7, leaf 24257)],
  branch [(0, leaf 24258), (1, leaf 24259), (2, leaf 24260), (3, leaf 24245)],
  branch [(0, leaf 24261), (1, leaf 24247), (2, leaf 24262), (3, leaf 24245)],
  branch [(0, leaf 24263), (1, leaf 24259), (2, leaf 24260), (3, leaf 24251)],
  branch [(0, leaf 24242), (1, leaf 24243), (2, leaf 24244), (3, leaf 24245)],
  branch [(0, leaf 24264), (1, leaf 24265), (2, leaf 24266), (3, leaf 24267), (7, leaf 24268)],
  branch [(0, leaf 24242), (1, leaf 24243), (2, leaf 24244), (3, leaf 24245)],
  branch [(0, leaf 24269), (1, leaf 24270), (2, leaf 24271), (3, leaf 24272)],
  branch [(0, leaf 24273), (1, leaf 24274), (2, leaf 24275), (3, leaf 24276)],
  branch [(0, leaf 24277), (1, leaf 23966), (2, leaf 24278), (3, leaf 24279)],
  branch [(0, leaf 24273), (1, leaf 24270), (2, leaf 24280), (3, leaf 24281)],
  branch [(0, leaf 24282), (1, leaf 24283), (2, leaf 24284), (3, leaf 24276)],
  branch [(0, leaf 24285), (1, leaf 23958), (2, leaf 24286), (3, leaf 24279)],
  branch [(0, leaf 24287), (1, leaf 24288), (2, leaf 24289), (3, leaf 24276)],
  branch [(0, leaf 24290), (1, leaf 23966), (2, leaf 24278), (3, leaf 24279)],
  branch [(0, leaf 24291), (1, leaf 24270), (2, leaf 24292), (3, leaf 24272)],
  branch [(0, leaf 24293), (1, leaf 24288), (3, leaf 24276), (64, leaf 24294)],
  branch [(0, leaf 24295), (1, leaf 24083), (2, leaf 24286), (3, leaf 24296)],
  branch [(0, leaf 24297), (1, leaf 24298), (2, leaf 24286), (3, leaf 24299)],
  branch [(0, leaf 24300), (1, leaf 24301), (2, leaf 24286), (3, leaf 24302)],
  branch [(0, leaf 24303), (1, leaf 24092), (2, leaf 24278), (3, leaf 24304)],
  branch [(0, leaf 24305), (1, leaf 24096), (2, leaf 24306), (3, leaf 24296)],
  branch [(0, leaf 24285), (1, leaf 24083), (2, leaf 24286), (3, leaf 24296)],
  branch [(0, leaf 24307), (1, leaf 24308), (2, leaf 24309), (3, leaf 24310)],
  branch [(0, leaf 24311), (1, leaf 24312), (2, leaf 24313), (3, leaf 24310)],
  branch [(0, leaf 24314), (1, leaf 24315), (2, leaf 24316), (3, leaf 24317)],
  branch [(0, leaf 24318), (1, leaf 24319), (2, leaf 24320), (3, leaf 24321)],
  branch [(0, leaf 24322), (1, leaf 24323), (2, leaf 24320), (3, leaf 24324), (7, leaf 24325), (15, leaf 24326)],
  branch [(0, leaf 24327), (1, leaf 24328), (2, leaf 24320), (3, leaf 24329), (7, leaf 24330)],
  branch [(0, leaf 24331), (1, leaf 24332), (2, leaf 24333), (3, leaf 24321)],
  branch [(0, leaf 24334), (1, leaf 24335), (2, leaf 24336), (3, leaf 24321)],
  branch [(0, leaf 24334), (1, leaf 24335), (2, leaf 24336), (3, leaf 24337)],
  branch [(0, leaf 24334), (1, leaf 24338), (2, leaf 24339), (3, leaf 24340), (7, leaf 24341)],
  branch [(0, leaf 24318), (1, leaf 24319), (2, leaf 24320), (3, leaf 24321)],
  branch [(0, leaf 24334), (1, leaf 24335), (2, leaf 24336), (3, leaf 24321)],
  branch [(0, leaf 24342), (1, leaf 24343), (2, leaf 24344), (3, leaf 24345)],
  branch [(0, leaf 24346), (1, leaf 24347), (2, leaf 24348), (3, leaf 24349)],
  branch [(0, leaf 24350), (1, leaf 24351), (2, leaf 24352), (3, leaf 24353)],
  branch [(0, leaf 24354), (1, leaf 24355), (2, leaf 24356), (3, leaf 24357)],
  branch [(0, leaf 24358), (1, leaf 24359), (2, leaf 24348), (3, leaf 24360)],
  branch [(0, leaf 24361), (1, leaf 24362), (2, leaf 24363), (3, leaf 24364)],
  branch [(0, leaf 24365), (1, leaf 24366), (2, leaf 24367), (3, leaf 24368)],
  branch [(0, leaf 24369), (1, leaf 24370), (2, leaf 24371), (3, leaf 24372)],
  branch [(0, leaf 24373), (1, leaf 24374), (2, leaf 24375), (3, leaf 24376)],
  branch [(0, leaf 24377), (1, leaf 24378), (2, leaf 24379), (3, leaf 24380), (7, leaf 24381), (15, leaf 24382), (31, leaf 24383)],
  branch [(0, leaf 24384), (1, leaf 24378), (2, leaf 24379), (3, leaf 24385)],
  branch [(0, leaf 24384), (1, leaf 24386), (2, leaf 24379), (3, leaf 24387), (7, leaf 24388), (15, leaf 24389)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 5888) (leaf 0))

private theorem checked5888_5892 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5892) :
    checkRoot i = true :=
  checkBlock_sound (start := 5888) (count := 4) (by decide +kernel) i hl hh
private theorem checked5892_5896 (i : Nat) (hl : 5892 ≤ i) (hh : i < 5896) :
    checkRoot i = true :=
  checkBlock_sound (start := 5892) (count := 4) (by decide +kernel) i hl hh
private theorem checked5888_5896 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5896) :
    checkRoot i = true :=
  replay_split checked5888_5892 checked5892_5896 i hl hh
private theorem checked5896_5900 (i : Nat) (hl : 5896 ≤ i) (hh : i < 5900) :
    checkRoot i = true :=
  checkBlock_sound (start := 5896) (count := 4) (by decide +kernel) i hl hh
private theorem checked5900_5904 (i : Nat) (hl : 5900 ≤ i) (hh : i < 5904) :
    checkRoot i = true :=
  checkBlock_sound (start := 5900) (count := 4) (by decide +kernel) i hl hh
private theorem checked5896_5904 (i : Nat) (hl : 5896 ≤ i) (hh : i < 5904) :
    checkRoot i = true :=
  replay_split checked5896_5900 checked5900_5904 i hl hh
private theorem checked5888_5904 (i : Nat) (hl : 5888 ≤ i) (hh : i < 5904) :
    checkRoot i = true :=
  replay_split checked5888_5896 checked5896_5904 i hl hh
private theorem checked5904_5908 (i : Nat) (hl : 5904 ≤ i) (hh : i < 5908) :
    checkRoot i = true :=
  checkBlock_sound (start := 5904) (count := 4) (by decide +kernel) i hl hh
private theorem checked5908_5912 (i : Nat) (hl : 5908 ≤ i) (hh : i < 5912) :
    checkRoot i = true :=
  checkBlock_sound (start := 5908) (count := 4) (by decide +kernel) i hl hh
private theorem checked5904_5912 (i : Nat) (hl : 5904 ≤ i) (hh : i < 5912) :
    checkRoot i = true :=
  replay_split checked5904_5908 checked5908_5912 i hl hh
private theorem checked5912_5916 (i : Nat) (hl : 5912 ≤ i) (hh : i < 5916) :
    checkRoot i = true :=
  checkBlock_sound (start := 5912) (count := 4) (by decide +kernel) i hl hh
private theorem checked5916_5920 (i : Nat) (hl : 5916 ≤ i) (hh : i < 5920) :
    checkRoot i = true :=
  checkBlock_sound (start := 5916) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 5920) (count := 4) (by decide +kernel) i hl hh
private theorem checked5924_5928 (i : Nat) (hl : 5924 ≤ i) (hh : i < 5928) :
    checkRoot i = true :=
  checkBlock_sound (start := 5924) (count := 4) (by decide +kernel) i hl hh
private theorem checked5920_5928 (i : Nat) (hl : 5920 ≤ i) (hh : i < 5928) :
    checkRoot i = true :=
  replay_split checked5920_5924 checked5924_5928 i hl hh
private theorem checked5928_5932 (i : Nat) (hl : 5928 ≤ i) (hh : i < 5932) :
    checkRoot i = true :=
  checkBlock_sound (start := 5928) (count := 4) (by decide +kernel) i hl hh
private theorem checked5932_5936 (i : Nat) (hl : 5932 ≤ i) (hh : i < 5936) :
    checkRoot i = true :=
  checkBlock_sound (start := 5932) (count := 4) (by decide +kernel) i hl hh
private theorem checked5928_5936 (i : Nat) (hl : 5928 ≤ i) (hh : i < 5936) :
    checkRoot i = true :=
  replay_split checked5928_5932 checked5932_5936 i hl hh
private theorem checked5920_5936 (i : Nat) (hl : 5920 ≤ i) (hh : i < 5936) :
    checkRoot i = true :=
  replay_split checked5920_5928 checked5928_5936 i hl hh
private theorem checked5936_5940 (i : Nat) (hl : 5936 ≤ i) (hh : i < 5940) :
    checkRoot i = true :=
  checkBlock_sound (start := 5936) (count := 4) (by decide +kernel) i hl hh
private theorem checked5940_5944 (i : Nat) (hl : 5940 ≤ i) (hh : i < 5944) :
    checkRoot i = true :=
  checkBlock_sound (start := 5940) (count := 4) (by decide +kernel) i hl hh
private theorem checked5936_5944 (i : Nat) (hl : 5936 ≤ i) (hh : i < 5944) :
    checkRoot i = true :=
  replay_split checked5936_5940 checked5940_5944 i hl hh
private theorem checked5944_5948 (i : Nat) (hl : 5944 ≤ i) (hh : i < 5948) :
    checkRoot i = true :=
  checkBlock_sound (start := 5944) (count := 4) (by decide +kernel) i hl hh
private theorem checked5948_5952 (i : Nat) (hl : 5948 ≤ i) (hh : i < 5952) :
    checkRoot i = true :=
  checkBlock_sound (start := 5948) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 5952) (count := 4) (by decide +kernel) i hl hh
private theorem checked5956_5960 (i : Nat) (hl : 5956 ≤ i) (hh : i < 5960) :
    checkRoot i = true :=
  checkBlock_sound (start := 5956) (count := 4) (by decide +kernel) i hl hh
private theorem checked5952_5960 (i : Nat) (hl : 5952 ≤ i) (hh : i < 5960) :
    checkRoot i = true :=
  replay_split checked5952_5956 checked5956_5960 i hl hh
private theorem checked5960_5964 (i : Nat) (hl : 5960 ≤ i) (hh : i < 5964) :
    checkRoot i = true :=
  checkBlock_sound (start := 5960) (count := 4) (by decide +kernel) i hl hh
private theorem checked5964_5968 (i : Nat) (hl : 5964 ≤ i) (hh : i < 5968) :
    checkRoot i = true :=
  checkBlock_sound (start := 5964) (count := 4) (by decide +kernel) i hl hh
private theorem checked5960_5968 (i : Nat) (hl : 5960 ≤ i) (hh : i < 5968) :
    checkRoot i = true :=
  replay_split checked5960_5964 checked5964_5968 i hl hh
private theorem checked5952_5968 (i : Nat) (hl : 5952 ≤ i) (hh : i < 5968) :
    checkRoot i = true :=
  replay_split checked5952_5960 checked5960_5968 i hl hh
private theorem checked5968_5972 (i : Nat) (hl : 5968 ≤ i) (hh : i < 5972) :
    checkRoot i = true :=
  checkBlock_sound (start := 5968) (count := 4) (by decide +kernel) i hl hh
private theorem checked5972_5976 (i : Nat) (hl : 5972 ≤ i) (hh : i < 5976) :
    checkRoot i = true :=
  checkBlock_sound (start := 5972) (count := 4) (by decide +kernel) i hl hh
private theorem checked5968_5976 (i : Nat) (hl : 5968 ≤ i) (hh : i < 5976) :
    checkRoot i = true :=
  replay_split checked5968_5972 checked5972_5976 i hl hh
private theorem checked5976_5980 (i : Nat) (hl : 5976 ≤ i) (hh : i < 5980) :
    checkRoot i = true :=
  checkBlock_sound (start := 5976) (count := 4) (by decide +kernel) i hl hh
private theorem checked5980_5984 (i : Nat) (hl : 5980 ≤ i) (hh : i < 5984) :
    checkRoot i = true :=
  checkBlock_sound (start := 5980) (count := 4) (by decide +kernel) i hl hh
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
  checkBlock_sound (start := 5984) (count := 4) (by decide +kernel) i hl hh
private theorem checked5988_5992 (i : Nat) (hl : 5988 ≤ i) (hh : i < 5992) :
    checkRoot i = true :=
  checkBlock_sound (start := 5988) (count := 4) (by decide +kernel) i hl hh
private theorem checked5984_5992 (i : Nat) (hl : 5984 ≤ i) (hh : i < 5992) :
    checkRoot i = true :=
  replay_split checked5984_5988 checked5988_5992 i hl hh
private theorem checked5992_5996 (i : Nat) (hl : 5992 ≤ i) (hh : i < 5996) :
    checkRoot i = true :=
  checkBlock_sound (start := 5992) (count := 4) (by decide +kernel) i hl hh
private theorem checked5996_6000 (i : Nat) (hl : 5996 ≤ i) (hh : i < 6000) :
    checkRoot i = true :=
  checkBlock_sound (start := 5996) (count := 4) (by decide +kernel) i hl hh
private theorem checked5992_6000 (i : Nat) (hl : 5992 ≤ i) (hh : i < 6000) :
    checkRoot i = true :=
  replay_split checked5992_5996 checked5996_6000 i hl hh
private theorem checked5984_6000 (i : Nat) (hl : 5984 ≤ i) (hh : i < 6000) :
    checkRoot i = true :=
  replay_split checked5984_5992 checked5992_6000 i hl hh
private theorem checked6000_6004 (i : Nat) (hl : 6000 ≤ i) (hh : i < 6004) :
    checkRoot i = true :=
  checkBlock_sound (start := 6000) (count := 4) (by decide +kernel) i hl hh
private theorem checked6004_6008 (i : Nat) (hl : 6004 ≤ i) (hh : i < 6008) :
    checkRoot i = true :=
  checkBlock_sound (start := 6004) (count := 4) (by decide +kernel) i hl hh
private theorem checked6000_6008 (i : Nat) (hl : 6000 ≤ i) (hh : i < 6008) :
    checkRoot i = true :=
  replay_split checked6000_6004 checked6004_6008 i hl hh
private theorem checked6008_6012 (i : Nat) (hl : 6008 ≤ i) (hh : i < 6012) :
    checkRoot i = true :=
  checkBlock_sound (start := 6008) (count := 4) (by decide +kernel) i hl hh
private theorem checked6012_6016 (i : Nat) (hl : 6012 ≤ i) (hh : i < 6016) :
    checkRoot i = true :=
  checkBlock_sound (start := 6012) (count := 4) (by decide +kernel) i hl hh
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
    (hh : i < 6016) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked5888_6016 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots5888
