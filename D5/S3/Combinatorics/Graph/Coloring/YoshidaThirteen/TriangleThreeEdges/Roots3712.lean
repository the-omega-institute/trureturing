/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots3712
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 3712. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3712

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 17612), (1, leaf 17613), (3, leaf 17614), (7, leaf 17615), (15, leaf 17548), (128, leaf 17009)],
  branch [(0, leaf 17625), (1, leaf 18016), (2, leaf 17627), (3, leaf 17624)],
  branch [(0, leaf 17628), (1, leaf 18017), (2, leaf 18018), (3, leaf 17624)],
  branch [(0, leaf 17631), (1, leaf 18019), (2, leaf 17627), (3, leaf 18020), (7, leaf 18021), (15, leaf 17635)],
  branch [(0, leaf 17636), (1, leaf 18022), (2, leaf 17627), (3, leaf 17874), (7, leaf 17639)],
  branch [(0, leaf 17640), (1, leaf 18023), (2, leaf 18024), (3, leaf 17624)],
  branch [(0, leaf 16871), (1, leaf 18025), (2, leaf 17643), (3, leaf 17624)],
  branch [(0, leaf 17667), (1, leaf 17668), (3, leaf 17624), (128, leaf 17669)],
  branch [(0, leaf 17777), (1, leaf 18026), (3, leaf 17762), (4, leaf 17778)],
  branch [(0, leaf 17096), (1, leaf 17406), (3, leaf 17762), (128, leaf 17097)],
  branch [(0, leaf 18027), (1, leaf 18028), (3, leaf 18029), (64, leaf 18030), (128, leaf 18031)],
  branch [(0, leaf 18032), (1, leaf 18033), (2, leaf 18034), (3, leaf 18035), (7, leaf 18036), (15, leaf 18037), (31, leaf 18038)],
  branch [(0, leaf 18039), (1, leaf 18040), (2, leaf 18041), (3, leaf 18042), (7, leaf 18043), (15, leaf 18044), (31, leaf 18045)],
  branch [(0, leaf 18046), (1, leaf 18047), (2, leaf 18048), (3, leaf 18049), (7, leaf 18050), (15, leaf 18051), (31, leaf 18052)],
  branch [(0, leaf 18053), (1, leaf 18054), (2, leaf 18041), (3, leaf 18055), (7, leaf 18056), (15, leaf 18057)],
  branch [(0, leaf 18058), (1, leaf 18059), (2, leaf 18060), (3, leaf 18061), (7, leaf 18062), (15, leaf 18063), (31, leaf 18052)],
  branch [(0, leaf 18053), (1, leaf 18040), (2, leaf 18041), (3, leaf 18035), (7, leaf 18043), (15, leaf 18044), (31, leaf 18038)],
  branch [(0, leaf 18064), (1, leaf 18033), (2, leaf 18048), (3, leaf 18049), (7, leaf 18050), (15, leaf 18065)],
  branch [(0, leaf 18066), (1, leaf 18040), (2, leaf 18048), (3, leaf 18067), (7, leaf 18068), (15, leaf 18069)],
  branch [(0, leaf 18058), (1, leaf 18059), (2, leaf 18060), (3, leaf 18061), (7, leaf 18062), (15, leaf 18070)],
  branch [(0, leaf 18058), (1, leaf 18071), (2, leaf 18072), (3, leaf 18073), (7, leaf 18074), (15, leaf 18075)],
  branch [(0, leaf 18076), (1, leaf 18047), (2, leaf 18077), (3, leaf 18042), (7, leaf 18036), (15, leaf 18078), (31, leaf 18045)],
  branch [(0, leaf 18079), (1, leaf 18080), (2, leaf 18034), (3, leaf 18081), (7, leaf 18082), (15, leaf 18057)],
  branch [(0, leaf 18083), (1, leaf 18054), (2, leaf 18041), (3, leaf 18084)],
  branch [(0, leaf 18085), (1, leaf 18086), (2, leaf 18048), (3, leaf 18087)],
  branch [(0, leaf 18032), (1, leaf 18033), (2, leaf 18034), (3, leaf 18035), (7, leaf 18036), (15, leaf 18088)],
  branch [(0, leaf 18039), (1, leaf 18089), (2, leaf 18041), (3, leaf 18090), (7, leaf 18091), (15, leaf 18092)],
  branch [(0, leaf 18046), (1, leaf 18093), (2, leaf 18048), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18053), (1, leaf 18054), (2, leaf 18041), (3, leaf 18055), (7, leaf 18056), (15, leaf 18057)],
  branch [(0, leaf 18064), (1, leaf 18033), (2, leaf 18048), (3, leaf 18067), (7, leaf 18068), (15, leaf 18096)],
  branch [(0, leaf 18066), (1, leaf 18093), (2, leaf 18048), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18058), (1, leaf 18071), (2, leaf 18060), (3, leaf 18073), (7, leaf 18074), (15, leaf 18097)],
  branch [(0, leaf 18032), (1, leaf 18098), (2, leaf 18034), (3, leaf 18099), (7, leaf 18100), (15, leaf 18101)],
  branch [(0, leaf 18039), (1, leaf 18040), (2, leaf 18041), (3, leaf 18042), (7, leaf 18102)],
  branch [(0, leaf 18046), (1, leaf 18103), (2, leaf 18048), (3, leaf 18104)],
  branch [(0, leaf 18053), (1, leaf 18054), (2, leaf 18041), (3, leaf 18055), (7, leaf 18056), (15, leaf 18057)],
  branch [(0, leaf 18064), (1, leaf 18103), (2, leaf 18048), (3, leaf 18105), (7, leaf 18106), (15, leaf 18101)],
  branch [(0, leaf 18066), (1, leaf 18040), (2, leaf 18048), (3, leaf 18087)],
  branch [(0, leaf 18058), (1, leaf 18107), (2, leaf 18060), (3, leaf 18104)],
  branch [(0, leaf 18053), (1, leaf 18040), (2, leaf 18041), (3, leaf 18035), (7, leaf 18108), (15, leaf 18109)],
  branch [(0, leaf 18064), (1, leaf 18103), (2, leaf 18048), (3, leaf 18105), (7, leaf 18106), (15, leaf 18101)],
  branch [(0, leaf 18066), (1, leaf 18093), (2, leaf 18048), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18058), (1, leaf 18071), (2, leaf 18060), (3, leaf 18073), (7, leaf 18074), (15, leaf 18097)],
  branch [(0, leaf 18066), (1, leaf 18040), (2, leaf 18048), (3, leaf 18067), (7, leaf 18068), (15, leaf 18069)],
  branch [(0, leaf 18058), (1, leaf 18107), (2, leaf 18060), (3, leaf 18110), (7, leaf 18111), (15, leaf 18112)],
  branch [(0, leaf 18058), (1, leaf 18071), (2, leaf 18072), (3, leaf 18073), (7, leaf 18074), (15, leaf 18075)],
  branch [(0, leaf 18113), (1, leaf 18114), (2, leaf 18115), (3, leaf 18084)],
  branch [(0, leaf 18116), (1, leaf 18117), (2, leaf 18077), (3, leaf 18118), (7, leaf 18119), (15, leaf 18092)],
  branch [(0, leaf 18120), (1, leaf 18080), (2, leaf 18034), (3, leaf 18081), (7, leaf 18082), (15, leaf 18057)],
  branch [(0, leaf 18121), (1, leaf 18054), (2, leaf 18041), (3, leaf 18084)],
  branch [(0, leaf 18122), (1, leaf 18093), (2, leaf 18048), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18076), (1, leaf 18123), (2, leaf 18077), (3, leaf 18104)],
  branch [(0, leaf 18079), (1, leaf 18080), (2, leaf 18034), (3, leaf 18081), (7, leaf 18082), (15, leaf 18057)],
  branch [(0, leaf 18083), (1, leaf 18054), (2, leaf 18041), (3, leaf 18084)],
  branch [(0, leaf 18085), (1, leaf 18103), (2, leaf 18048), (3, leaf 18104)],
  branch [(0, leaf 18032), (1, leaf 18098), (2, leaf 18034), (3, leaf 18099), (7, leaf 18100), (15, leaf 18101)],
  branch [(0, leaf 18039), (1, leaf 18089), (2, leaf 18041), (3, leaf 18090), (7, leaf 18091), (15, leaf 18092)],
  branch [(0, leaf 18046), (1, leaf 18093), (2, leaf 18048), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18053), (1, leaf 18054), (2, leaf 18041), (3, leaf 18055), (7, leaf 18056), (15, leaf 18057)],
  branch [(0, leaf 18064), (1, leaf 18103), (2, leaf 18048), (3, leaf 18105), (7, leaf 18106), (15, leaf 18101)],
  branch [(0, leaf 18066), (1, leaf 18093), (2, leaf 18048), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092)],
  branch [(0, leaf 18058), (1, leaf 18071), (2, leaf 18060), (3, leaf 18073), (7, leaf 18074), (15, leaf 18097)],
  branch [(0, leaf 18124), (1, leaf 18125), (3, leaf 18084), (128, leaf 18126)],
  branch [(0, leaf 18127), (1, leaf 18114), (3, leaf 18084), (128, leaf 18128)],
  branch [(0, leaf 18129), (1, leaf 18117), (3, leaf 18118), (7, leaf 18119), (15, leaf 18092), (128, leaf 18130)],
  branch [(0, leaf 18131), (1, leaf 18080), (3, leaf 18081), (7, leaf 18082), (15, leaf 18057), (128, leaf 18132)],
  branch [(0, leaf 18133), (1, leaf 18054), (3, leaf 18084), (128, leaf 18134)],
  branch [(0, leaf 18135), (1, leaf 18093), (3, leaf 18094), (7, leaf 18095), (15, leaf 18092), (128, leaf 18136)],
  branch [(0, leaf 18137), (128, branch [(0, leaf 16499), (1, leaf 16500)]), (129, leaf 18138), (130, leaf 18139), (132, leaf 18140), (136, leaf 18141), (144, branch [(0, leaf 16501), (1, leaf 16502)]), (160, branch [(0, leaf 16503), (1, leaf 16504)]), (176, branch [(0, leaf 16501), (1, leaf 16502)]), (192, branch [(0, leaf 16505), (1, leaf 16506)]), (208, branch [(0, leaf 16501), (1, leaf 16502)]), (224, branch [(0, leaf 16503), (1, leaf 16504)]), (240, branch [(0, leaf 16501), (1, leaf 16502)])],
  branch [(0, leaf 18142), (1, leaf 18143), (2, leaf 18144), (3, leaf 18145)],
  branch [(0, leaf 18146), (1, leaf 18147), (2, leaf 18148), (3, leaf 18145)],
  branch [(0, leaf 18149), (1, leaf 18150), (2, leaf 18148), (3, leaf 18151), (7, leaf 18152), (15, leaf 18153)],
  branch [(0, leaf 18154), (1, leaf 18155), (2, leaf 18156), (3, leaf 18145)],
  branch [(0, leaf 18157), (1, leaf 18158), (2, leaf 18159), (3, leaf 18160), (7, leaf 18161), (15, leaf 18162)],
  branch [(0, leaf 18142), (1, leaf 18143), (2, leaf 18144), (3, leaf 18145)],
  branch [(0, leaf 18163), (1, leaf 18155), (2, leaf 18156), (3, leaf 18164), (7, leaf 18165), (15, leaf 18166)],
  branch [(0, leaf 18142), (1, leaf 18143), (2, leaf 18144), (3, leaf 18145)],
  branch [(0, leaf 18142), (1, leaf 18143), (2, leaf 18144), (3, leaf 18167), (7, leaf 18168), (15, leaf 18166)],
  branch [(0, leaf 18169), (1, leaf 18170), (2, leaf 18159), (3, leaf 18145)],
  branch [(0, leaf 18171), (1, leaf 18147), (2, leaf 18148), (3, leaf 18145)],
  branch [(0, leaf 18172), (1, leaf 18150), (2, leaf 18159), (3, leaf 18151), (7, leaf 18152), (15, leaf 18153)],
  branch [(0, leaf 18173), (1, leaf 18155), (2, leaf 18156), (3, leaf 18145)],
  branch [(0, leaf 18174), (1, leaf 18155), (2, leaf 18156), (3, leaf 18145)],
  branch [(0, leaf 18163), (1, leaf 18155), (2, leaf 18156), (3, leaf 18164), (7, leaf 18165), (15, leaf 18166)],
  branch [(0, leaf 18142), (1, leaf 18143), (2, leaf 18144), (3, leaf 18145)],
  branch [(0, leaf 18175), (1, leaf 18176), (3, leaf 18145), (128, leaf 18177)],
  branch [(0, leaf 18178), (1, leaf 18155), (3, leaf 18145), (128, leaf 18179)],
  branch [(0, leaf 18180), (1, leaf 18181), (2, leaf 18182), (3, leaf 18183), (7, leaf 18184), (15, leaf 18185)],
  branch [(0, leaf 18186), (1, leaf 18187), (2, leaf 18188), (3, leaf 18189), (7, leaf 18190), (15, leaf 18191)],
  branch [(0, leaf 18192), (1, leaf 18181), (2, leaf 18193), (3, leaf 18194)],
  branch [(0, leaf 18195), (1, leaf 18196), (2, leaf 18197), (3, leaf 18198)],
  branch [(0, leaf 18085), (1, leaf 18199), (2, leaf 18182), (3, leaf 18194)],
  branch [(0, leaf 18200), (1, leaf 18181), (2, leaf 18201), (3, leaf 18202), (7, leaf 18203), (15, leaf 18185)],
  branch [(0, leaf 18204), (1, leaf 18205), (2, leaf 18197), (3, leaf 18206), (7, leaf 18207), (15, leaf 18191)],
  branch [(0, leaf 18046), (1, leaf 18208), (2, leaf 18182), (3, leaf 18209), (7, leaf 18210), (15, leaf 18211)],
  branch [(0, leaf 18212), (1, leaf 18187), (2, leaf 18213), (3, leaf 18189), (7, leaf 18190), (15, leaf 18191)],
  branch [(0, leaf 18214), (1, leaf 18208), (2, leaf 18182), (3, leaf 18209), (7, leaf 18210), (15, leaf 18211)],
  branch [(0, leaf 18186), (1, leaf 18215), (2, leaf 18188), (3, leaf 18198)],
  branch [(0, leaf 18180), (1, leaf 18216), (2, leaf 18182), (3, leaf 18217), (7, leaf 18218), (15, leaf 18219)],
  branch [(0, leaf 18220), (1, leaf 18215), (2, leaf 18221), (3, leaf 18222), (7, leaf 18223), (15, leaf 18224)],
  branch [(0, leaf 18214), (1, leaf 18225), (2, leaf 18182), (17, leaf 18226), (81, leaf 18227), (83, leaf 18228)],
  branch [(0, leaf 18186), (1, leaf 18215), (2, leaf 18188), (3, leaf 18198)],
  branch [(0, leaf 18058), (1, leaf 18229), (2, leaf 18230), (3, leaf 18231)],
  branch [(0, leaf 18180), (1, leaf 18216), (2, leaf 18182), (3, leaf 18217), (7, leaf 18218), (15, leaf 18219)],
  branch [(0, leaf 18220), (1, leaf 18229), (2, leaf 18221), (3, leaf 18232), (7, leaf 18233), (15, leaf 18234)],
  branch [(0, leaf 18186), (1, leaf 18187), (2, leaf 18188), (3, leaf 18189), (7, leaf 18190), (15, leaf 18191)],
  branch [(0, leaf 18058), (1, leaf 18187), (2, leaf 18230), (3, leaf 18189), (7, leaf 18190), (15, leaf 18235)],
  branch [(0, leaf 18236), (1, leaf 18237), (2, leaf 18238), (3, leaf 18198)],
  branch [(0, leaf 18116), (1, leaf 18239), (2, leaf 18193), (3, leaf 18240), (7, leaf 18241), (15, leaf 18191)],
  branch [(0, leaf 18242), (1, leaf 18243), (2, leaf 18201), (3, leaf 18244), (7, leaf 18245), (15, leaf 18246)],
  branch [(0, leaf 18247), (1, leaf 18196), (2, leaf 18197), (3, leaf 18198)],
  branch [(0, leaf 18122), (1, leaf 18208), (2, leaf 18182), (3, leaf 18209), (7, leaf 18210), (15, leaf 18211)],
  branch [(0, leaf 18248), (1, leaf 18215), (2, leaf 18249), (3, leaf 18198)],
  branch [(0, leaf 18192), (1, leaf 18250), (2, leaf 18193), (3, leaf 18231)],
  branch [(0, leaf 18251), (1, leaf 18243), (2, leaf 18201), (3, leaf 18244), (7, leaf 18245), (15, leaf 18246)],
  branch [(0, leaf 18195), (1, leaf 18196), (2, leaf 18197), (3, leaf 18198)],
  branch [(0, leaf 18085), (1, leaf 18216), (2, leaf 18182), (3, leaf 18231)],
  branch [(0, leaf 18252), (1, leaf 18215), (2, leaf 18253), (3, leaf 18198)],
  branch [(0, leaf 18200), (1, leaf 18254), (2, leaf 18201), (3, leaf 18255), (7, leaf 18256), (15, leaf 18234)],
  branch [(0, leaf 18204), (1, leaf 18205), (2, leaf 18197), (3, leaf 18206), (7, leaf 18207), (15, leaf 18191)],
  branch [(0, leaf 18046), (1, leaf 18208), (2, leaf 18182), (3, leaf 18209), (7, leaf 18210), (15, leaf 18211)],
  branch [(0, leaf 18212), (1, leaf 18187), (2, leaf 18213), (3, leaf 18189), (7, leaf 18190), (15, leaf 18191)],
  branch [(0, leaf 18257), (1, leaf 18196), (2, leaf 18197), (3, leaf 18258), (7, leaf 18259), (15, leaf 18246)],
  branch [(0, leaf 18180), (1, leaf 18216), (2, leaf 18182), (3, leaf 18217), (7, leaf 18218), (15, leaf 18219)],
  branch [(0, leaf 18220), (1, leaf 18215), (2, leaf 18221), (3, leaf 18222), (7, leaf 18223), (15, leaf 18224)],
  branch [(0, leaf 18214), (1, leaf 18208), (2, leaf 18182), (3, leaf 18209), (7, leaf 18210), (15, leaf 18211)],
  branch [(0, leaf 18186), (1, leaf 18215), (2, leaf 18188), (3, leaf 18198)],
  branch [(0, leaf 18058), (1, leaf 18187), (2, leaf 18230), (3, leaf 18189), (7, leaf 18190), (15, leaf 18260)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 3712) (leaf 0))

private theorem checked3712_3716 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3716) :
    checkRoot i = true :=
  checkBlock_sound (start := 3712) (count := 4) (by decide +kernel) i hl hh
private theorem checked3716_3720 (i : Nat) (hl : 3716 ≤ i) (hh : i < 3720) :
    checkRoot i = true :=
  checkBlock_sound (start := 3716) (count := 4) (by decide +kernel) i hl hh
private theorem checked3712_3720 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3720) :
    checkRoot i = true :=
  replay_split checked3712_3716 checked3716_3720 i hl hh
private theorem checked3720_3724 (i : Nat) (hl : 3720 ≤ i) (hh : i < 3724) :
    checkRoot i = true :=
  checkBlock_sound (start := 3720) (count := 4) (by decide +kernel) i hl hh
private theorem checked3724_3728 (i : Nat) (hl : 3724 ≤ i) (hh : i < 3728) :
    checkRoot i = true :=
  checkBlock_sound (start := 3724) (count := 4) (by decide +kernel) i hl hh
private theorem checked3720_3728 (i : Nat) (hl : 3720 ≤ i) (hh : i < 3728) :
    checkRoot i = true :=
  replay_split checked3720_3724 checked3724_3728 i hl hh
private theorem checked3712_3728 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3728) :
    checkRoot i = true :=
  replay_split checked3712_3720 checked3720_3728 i hl hh
private theorem checked3728_3732 (i : Nat) (hl : 3728 ≤ i) (hh : i < 3732) :
    checkRoot i = true :=
  checkBlock_sound (start := 3728) (count := 4) (by decide +kernel) i hl hh
private theorem checked3732_3736 (i : Nat) (hl : 3732 ≤ i) (hh : i < 3736) :
    checkRoot i = true :=
  checkBlock_sound (start := 3732) (count := 4) (by decide +kernel) i hl hh
private theorem checked3728_3736 (i : Nat) (hl : 3728 ≤ i) (hh : i < 3736) :
    checkRoot i = true :=
  replay_split checked3728_3732 checked3732_3736 i hl hh
private theorem checked3736_3740 (i : Nat) (hl : 3736 ≤ i) (hh : i < 3740) :
    checkRoot i = true :=
  checkBlock_sound (start := 3736) (count := 4) (by decide +kernel) i hl hh
private theorem checked3740_3744 (i : Nat) (hl : 3740 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  checkBlock_sound (start := 3740) (count := 4) (by decide +kernel) i hl hh
private theorem checked3736_3744 (i : Nat) (hl : 3736 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  replay_split checked3736_3740 checked3740_3744 i hl hh
private theorem checked3728_3744 (i : Nat) (hl : 3728 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  replay_split checked3728_3736 checked3736_3744 i hl hh
private theorem checked3712_3744 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3744) :
    checkRoot i = true :=
  replay_split checked3712_3728 checked3728_3744 i hl hh
private theorem checked3744_3748 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3748) :
    checkRoot i = true :=
  checkBlock_sound (start := 3744) (count := 4) (by decide +kernel) i hl hh
private theorem checked3748_3752 (i : Nat) (hl : 3748 ≤ i) (hh : i < 3752) :
    checkRoot i = true :=
  checkBlock_sound (start := 3748) (count := 4) (by decide +kernel) i hl hh
private theorem checked3744_3752 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3752) :
    checkRoot i = true :=
  replay_split checked3744_3748 checked3748_3752 i hl hh
private theorem checked3752_3756 (i : Nat) (hl : 3752 ≤ i) (hh : i < 3756) :
    checkRoot i = true :=
  checkBlock_sound (start := 3752) (count := 4) (by decide +kernel) i hl hh
private theorem checked3756_3760 (i : Nat) (hl : 3756 ≤ i) (hh : i < 3760) :
    checkRoot i = true :=
  checkBlock_sound (start := 3756) (count := 4) (by decide +kernel) i hl hh
private theorem checked3752_3760 (i : Nat) (hl : 3752 ≤ i) (hh : i < 3760) :
    checkRoot i = true :=
  replay_split checked3752_3756 checked3756_3760 i hl hh
private theorem checked3744_3760 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3760) :
    checkRoot i = true :=
  replay_split checked3744_3752 checked3752_3760 i hl hh
private theorem checked3760_3764 (i : Nat) (hl : 3760 ≤ i) (hh : i < 3764) :
    checkRoot i = true :=
  checkBlock_sound (start := 3760) (count := 4) (by decide +kernel) i hl hh
private theorem checked3764_3768 (i : Nat) (hl : 3764 ≤ i) (hh : i < 3768) :
    checkRoot i = true :=
  checkBlock_sound (start := 3764) (count := 4) (by decide +kernel) i hl hh
private theorem checked3760_3768 (i : Nat) (hl : 3760 ≤ i) (hh : i < 3768) :
    checkRoot i = true :=
  replay_split checked3760_3764 checked3764_3768 i hl hh
private theorem checked3768_3772 (i : Nat) (hl : 3768 ≤ i) (hh : i < 3772) :
    checkRoot i = true :=
  checkBlock_sound (start := 3768) (count := 4) (by decide +kernel) i hl hh
private theorem checked3772_3776 (i : Nat) (hl : 3772 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  checkBlock_sound (start := 3772) (count := 4) (by decide +kernel) i hl hh
private theorem checked3768_3776 (i : Nat) (hl : 3768 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3768_3772 checked3772_3776 i hl hh
private theorem checked3760_3776 (i : Nat) (hl : 3760 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3760_3768 checked3768_3776 i hl hh
private theorem checked3744_3776 (i : Nat) (hl : 3744 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3744_3760 checked3760_3776 i hl hh
private theorem checked3712_3776 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3776) :
    checkRoot i = true :=
  replay_split checked3712_3744 checked3744_3776 i hl hh
private theorem checked3776_3780 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3780) :
    checkRoot i = true :=
  checkBlock_sound (start := 3776) (count := 4) (by decide +kernel) i hl hh
private theorem checked3780_3784 (i : Nat) (hl : 3780 ≤ i) (hh : i < 3784) :
    checkRoot i = true :=
  checkBlock_sound (start := 3780) (count := 4) (by decide +kernel) i hl hh
private theorem checked3776_3784 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3784) :
    checkRoot i = true :=
  replay_split checked3776_3780 checked3780_3784 i hl hh
private theorem checked3784_3788 (i : Nat) (hl : 3784 ≤ i) (hh : i < 3788) :
    checkRoot i = true :=
  checkBlock_sound (start := 3784) (count := 4) (by decide +kernel) i hl hh
private theorem checked3788_3792 (i : Nat) (hl : 3788 ≤ i) (hh : i < 3792) :
    checkRoot i = true :=
  checkBlock_sound (start := 3788) (count := 4) (by decide +kernel) i hl hh
private theorem checked3784_3792 (i : Nat) (hl : 3784 ≤ i) (hh : i < 3792) :
    checkRoot i = true :=
  replay_split checked3784_3788 checked3788_3792 i hl hh
private theorem checked3776_3792 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3792) :
    checkRoot i = true :=
  replay_split checked3776_3784 checked3784_3792 i hl hh
private theorem checked3792_3796 (i : Nat) (hl : 3792 ≤ i) (hh : i < 3796) :
    checkRoot i = true :=
  checkBlock_sound (start := 3792) (count := 4) (by decide +kernel) i hl hh
private theorem checked3796_3800 (i : Nat) (hl : 3796 ≤ i) (hh : i < 3800) :
    checkRoot i = true :=
  checkBlock_sound (start := 3796) (count := 4) (by decide +kernel) i hl hh
private theorem checked3792_3800 (i : Nat) (hl : 3792 ≤ i) (hh : i < 3800) :
    checkRoot i = true :=
  replay_split checked3792_3796 checked3796_3800 i hl hh
private theorem checked3800_3804 (i : Nat) (hl : 3800 ≤ i) (hh : i < 3804) :
    checkRoot i = true :=
  checkBlock_sound (start := 3800) (count := 4) (by decide +kernel) i hl hh
private theorem checked3804_3808 (i : Nat) (hl : 3804 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  checkBlock_sound (start := 3804) (count := 4) (by decide +kernel) i hl hh
private theorem checked3800_3808 (i : Nat) (hl : 3800 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  replay_split checked3800_3804 checked3804_3808 i hl hh
private theorem checked3792_3808 (i : Nat) (hl : 3792 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  replay_split checked3792_3800 checked3800_3808 i hl hh
private theorem checked3776_3808 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3808) :
    checkRoot i = true :=
  replay_split checked3776_3792 checked3792_3808 i hl hh
private theorem checked3808_3812 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3812) :
    checkRoot i = true :=
  checkBlock_sound (start := 3808) (count := 4) (by decide +kernel) i hl hh
private theorem checked3812_3816 (i : Nat) (hl : 3812 ≤ i) (hh : i < 3816) :
    checkRoot i = true :=
  checkBlock_sound (start := 3812) (count := 4) (by decide +kernel) i hl hh
private theorem checked3808_3816 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3816) :
    checkRoot i = true :=
  replay_split checked3808_3812 checked3812_3816 i hl hh
private theorem checked3816_3820 (i : Nat) (hl : 3816 ≤ i) (hh : i < 3820) :
    checkRoot i = true :=
  checkBlock_sound (start := 3816) (count := 4) (by decide +kernel) i hl hh
private theorem checked3820_3824 (i : Nat) (hl : 3820 ≤ i) (hh : i < 3824) :
    checkRoot i = true :=
  checkBlock_sound (start := 3820) (count := 4) (by decide +kernel) i hl hh
private theorem checked3816_3824 (i : Nat) (hl : 3816 ≤ i) (hh : i < 3824) :
    checkRoot i = true :=
  replay_split checked3816_3820 checked3820_3824 i hl hh
private theorem checked3808_3824 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3824) :
    checkRoot i = true :=
  replay_split checked3808_3816 checked3816_3824 i hl hh
private theorem checked3824_3828 (i : Nat) (hl : 3824 ≤ i) (hh : i < 3828) :
    checkRoot i = true :=
  checkBlock_sound (start := 3824) (count := 4) (by decide +kernel) i hl hh
private theorem checked3828_3832 (i : Nat) (hl : 3828 ≤ i) (hh : i < 3832) :
    checkRoot i = true :=
  checkBlock_sound (start := 3828) (count := 4) (by decide +kernel) i hl hh
private theorem checked3824_3832 (i : Nat) (hl : 3824 ≤ i) (hh : i < 3832) :
    checkRoot i = true :=
  replay_split checked3824_3828 checked3828_3832 i hl hh
private theorem checked3832_3836 (i : Nat) (hl : 3832 ≤ i) (hh : i < 3836) :
    checkRoot i = true :=
  checkBlock_sound (start := 3832) (count := 4) (by decide +kernel) i hl hh
private theorem checked3836_3840 (i : Nat) (hl : 3836 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  checkBlock_sound (start := 3836) (count := 4) (by decide +kernel) i hl hh
private theorem checked3832_3840 (i : Nat) (hl : 3832 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3832_3836 checked3836_3840 i hl hh
private theorem checked3824_3840 (i : Nat) (hl : 3824 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3824_3832 checked3832_3840 i hl hh
private theorem checked3808_3840 (i : Nat) (hl : 3808 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3808_3824 checked3824_3840 i hl hh
private theorem checked3776_3840 (i : Nat) (hl : 3776 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3776_3808 checked3808_3840 i hl hh
private theorem checked3712_3840 (i : Nat) (hl : 3712 ≤ i) (hh : i < 3840) :
    checkRoot i = true :=
  replay_split checked3712_3776 checked3776_3840 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 3712 ≤ i)
    (hh : i < 3840) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked3712_3840 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots3712
