/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots1792
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 1792. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1792

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 10894), (1, leaf 10853), (2, leaf 10860), (3, leaf 10854), (7, leaf 10855), (15, leaf 10818), (31, leaf 10893)],
  branch [(0, leaf 10895), (1, leaf 10896), (2, leaf 10897), (3, leaf 10898), (5, leaf 10899), (6, leaf 10900), (7, leaf 10901), (11, leaf 10789), (13, leaf 10841), (14, leaf 10902), (15, leaf 10883), (23, leaf 10903), (31, leaf 10904), (55, leaf 10905), (63, leaf 10906), (119, leaf 10907), (127, leaf 10849), (247, leaf 10908), (255, leaf 10851)],
  branch [(0, leaf 10800), (1, leaf 10801), (2, leaf 10802), (3, leaf 10803), (5, leaf 10804), (6, leaf 10532), (7, leaf 10817), (11, leaf 10807), (13, leaf 10808), (14, leaf 10809), (15, leaf 10818), (23, leaf 10811), (31, leaf 10819), (55, leaf 10540), (63, leaf 10820), (119, leaf 10814), (127, leaf 10821), (247, leaf 10822), (255, leaf 10823)],
  branch [(0, leaf 10824), (1, leaf 10825), (2, leaf 10826), (3, leaf 10827), (7, leaf 10828), (15, leaf 10843), (31, leaf 10884)],
  branch [(0, leaf 10909), (1, leaf 10853), (2, leaf 10880), (3, leaf 10854), (7, leaf 10855), (15, leaf 10910)],
  branch [(0, leaf 10782), (1, leaf 10783), (2, leaf 10784), (3, leaf 10785), (5, leaf 10786), (6, leaf 10787), (7, leaf 10795), (11, leaf 10789), (13, leaf 10790), (14, leaf 10791), (15, leaf 10911), (31, leaf 10912), (63, leaf 10913), (71, leaf 10797), (127, leaf 10914), (199, leaf 10915), (255, leaf 10916)],
  branch [(0, leaf 10895), (1, leaf 10896), (2, leaf 10897), (3, leaf 10898), (5, leaf 10899), (6, leaf 10900), (7, leaf 10901), (11, leaf 10789), (13, leaf 10841), (14, leaf 10902), (15, leaf 10883), (23, leaf 10903), (31, leaf 10904), (55, leaf 10905), (63, leaf 10906), (119, leaf 10907), (127, leaf 10849), (247, leaf 10908), (255, leaf 10851)],
  branch [(0, leaf 10800), (1, leaf 10801), (2, leaf 10802), (3, leaf 10803), (5, leaf 10804), (6, leaf 10805), (7, leaf 10806), (11, leaf 10807), (13, leaf 10808), (14, leaf 10809), (15, leaf 10917), (23, leaf 10811), (31, leaf 10918), (55, leaf 10540), (63, leaf 10919), (119, leaf 10814), (127, leaf 10914), (247, leaf 10816), (255, leaf 10916)],
  branch [(0, leaf 10920), (1, leaf 10921), (2, leaf 10886), (3, leaf 10881), (7, leaf 10922), (15, leaf 10923), (31, leaf 10884)],
  branch [(0, leaf 10924), (1, leaf 10859), (2, leaf 10860), (3, leaf 10861), (7, leaf 10862), (15, leaf 10925), (31, leaf 10893)],
  branch [(0, leaf 10926), (1, leaf 10927), (2, leaf 10928), (3, leaf 10929), (5, leaf 10930), (6, leaf 10532), (7, leaf 10931), (11, leaf 10789), (13, leaf 10790), (14, leaf 10791), (15, leaf 10872), (23, leaf 10932), (31, leaf 10874), (55, leaf 10933), (63, leaf 10876), (119, leaf 10934), (127, leaf 10849), (247, leaf 10598), (255, leaf 10851)],
  branch [(0, leaf 10935), (1, leaf 10825), (2, leaf 10880), (3, leaf 10936), (7, leaf 10882), (15, leaf 10883), (31, leaf 10884)],
  branch [(0, leaf 10937), (1, leaf 10853), (2, leaf 10938), (3, leaf 10854), (7, leaf 10855), (15, leaf 10910)],
  branch [(0, leaf 10858), (1, leaf 10859), (2, leaf 10860), (3, leaf 10861), (7, leaf 10862), (15, leaf 10939), (31, leaf 10940)],
  branch [(0, leaf 10866), (1, leaf 10867), (2, leaf 10868), (3, leaf 10869), (5, leaf 10870), (6, leaf 10787), (7, leaf 10875), (11, leaf 10789), (13, leaf 10790), (14, leaf 10791), (15, leaf 10872), (31, leaf 10874), (63, leaf 10876), (71, leaf 10877), (127, leaf 10849), (199, leaf 10878), (255, leaf 10851)],
  branch [(0, leaf 10879), (1, leaf 10825), (2, leaf 10880), (3, leaf 10881), (7, leaf 10882), (15, leaf 10883), (31, leaf 10884)],
  branch [(0, leaf 10885), (1, leaf 10853), (2, leaf 10886), (3, leaf 10854), (7, leaf 10855), (15, leaf 10941)],
  branch [(0, leaf 10782), (1, leaf 10783), (2, leaf 10784), (3, leaf 10785), (5, leaf 10786), (6, leaf 10942), (7, leaf 10795), (11, leaf 10789), (13, leaf 10790), (15, leaf 10887), (31, leaf 10888), (62, leaf 10791), (63, leaf 10889), (71, leaf 10797), (127, leaf 10821), (199, leaf 10890), (255, leaf 10823)],
  branch [(0, leaf 10891), (1, leaf 10825), (2, leaf 10880), (3, leaf 10861), (7, leaf 10882), (15, leaf 10892), (31, leaf 10893)],
  branch [(0, leaf 10894), (1, leaf 10853), (2, leaf 10860), (3, leaf 10854), (7, leaf 10855), (15, leaf 10818), (31, leaf 10893)],
  branch [(0, leaf 10895), (1, leaf 10896), (2, leaf 10897), (3, leaf 10898), (5, leaf 10899), (6, leaf 10900), (7, leaf 10901), (11, leaf 10789), (13, leaf 10841), (14, leaf 10902), (15, leaf 10883), (23, leaf 10903), (31, leaf 10904), (55, leaf 10905), (63, leaf 10906), (119, leaf 10907), (127, leaf 10849), (247, leaf 10908), (255, leaf 10851)],
  branch [(0, leaf 10800), (1, leaf 10801), (2, leaf 10802), (3, leaf 10803), (5, leaf 10804), (6, leaf 10943), (7, leaf 10811), (11, leaf 10807), (13, leaf 10808), (15, leaf 10818), (31, leaf 10819), (38, leaf 10581), (39, leaf 10540), (63, leaf 10820), (102, leaf 10944), (103, leaf 10814), (127, leaf 10821), (230, leaf 10945), (231, leaf 10822), (255, leaf 10823)],
  branch [(0, leaf 10824), (1, leaf 10825), (2, leaf 10826), (3, leaf 10827), (7, leaf 10828), (15, leaf 10843), (31, leaf 10884)],
  branch [(0, leaf 10909), (1, leaf 10853), (2, leaf 10880), (3, leaf 10854), (7, leaf 10855), (15, leaf 10910)],
  branch [(0, leaf 10946), (1, leaf 10947), (3, leaf 10936), (7, leaf 10948), (15, leaf 10949), (31, leaf 10884), (128, leaf 10950)],
  branch [(0, leaf 10951), (1, leaf 10921), (3, leaf 10881), (7, leaf 10922), (15, leaf 10923), (31, leaf 10884), (128, leaf 10952)],
  branch [(0, leaf 10953), (1, leaf 10859), (3, leaf 10861), (7, leaf 10862), (15, leaf 10925), (31, leaf 10893), (128, leaf 10954)],
  branch [(0, leaf 10944), (1, leaf 10955), (3, leaf 10956), (7, leaf 10957), (23, leaf 10958), (55, leaf 10959), (119, leaf 10960), (128, leaf 10961), (129, leaf 10962), (131, leaf 10963), (135, leaf 10964), (151, leaf 10965), (183, leaf 10625), (247, branch [(0, leaf 14325), (1, leaf 14326), (2, leaf 14327)]), (255, leaf 10851)],
  branch [(0, leaf 10966), (1, leaf 10825), (3, leaf 10882), (11, leaf 10967), (15, leaf 10883), (31, leaf 10884), (128, leaf 10968)],
  branch [(0, leaf 10969), (2, leaf 10970), (6, leaf 10971), (14, leaf 10972), (15, leaf 10910), (128, leaf 10973)],
  branch [(0, leaf 10960), (128, branch [(0, leaf 14328), (1, leaf 14329), (3, leaf 14330), (7, leaf 14331), (15, leaf 14332)]), (129, branch [(0, leaf 14333), (1, leaf 14334), (3, leaf 14335), (7, leaf 14336), (15, leaf 14337)]), (130, branch [(0, leaf 14338), (1, leaf 14339), (3, leaf 14340), (7, leaf 14341), (15, leaf 14342)]), (131, branch [(0, leaf 14343), (1, leaf 14334), (3, leaf 14344), (7, leaf 14345), (15, leaf 14337)]), (132, branch [(0, leaf 14346), (1, leaf 14347), (3, leaf 14348), (7, leaf 14349), (15, leaf 14350)]), (133, branch [(0, leaf 14333), (1, leaf 14351), (3, leaf 14335), (7, leaf 14336), (15, leaf 14337)]), (134, branch [(0, leaf 14352), (1, leaf 14339), (3, leaf 14340), (7, leaf 14341), (15, leaf 14342)]), (135, branch [(0, leaf 14353), (1, leaf 14351), (3, leaf 14344), (7, leaf 14354), (15, leaf 14337)]), (136, leaf 10851), (144, branch [(0, leaf 14355), (1, leaf 14356)]), (145, leaf 10833), (146, branch [(0, leaf 14338), (1, leaf 14357)]), (148, branch [(0, leaf 14346), (1, leaf 14358)]), (150, branch [(0, leaf 14352), (1, leaf 14357)]), (160, branch [(0, leaf 14359), (1, leaf 14360), (3, leaf 14361)]), (161, branch [(0, leaf 14333), (1, leaf 14334), (3, leaf 14362)]), (162, leaf 10974), (164, leaf 10975), (176, branch [(0, leaf 14355), (1, leaf 14363)]), (192, branch [(0, leaf 14364), (1, leaf 14365), (3, leaf 14366)]), (193, branch [(0, leaf 14333), (1, leaf 14334), (3, leaf 14367)]), (194, leaf 10976), (196, leaf 10977), (208, branch [(0, leaf 14355), (1, leaf 14368)]), (224, branch [(0, leaf 14359), (1, leaf 14360), (3, leaf 14369)]), (225, branch [(0, leaf 14333), (1, leaf 14334), (3, leaf 14362)]), (240, branch [(0, leaf 14355), (1, leaf 14363)])],
  branch [(0, leaf 10978), (1, leaf 10979), (2, leaf 10980), (3, leaf 10981), (7, leaf 10982), (15, leaf 10983), (31, leaf 10984), (63, leaf 10985), (127, leaf 10986), (255, leaf 10987)],
  branch [(0, leaf 10640), (1, leaf 10988), (2, leaf 10989), (3, leaf 10990), (7, leaf 10991), (15, leaf 10992), (31, leaf 10993)],
  branch [(0, leaf 10994), (1, leaf 10995), (2, leaf 10996), (3, leaf 10981), (7, leaf 10997), (15, leaf 10998), (31, leaf 10999)],
  branch [(0, leaf 11000), (1, leaf 11001), (2, leaf 11002), (3, leaf 11003), (7, leaf 11004), (15, leaf 11005), (31, leaf 11006), (63, leaf 11007), (127, leaf 11008), (255, leaf 11009)],
  branch [(0, leaf 10693), (1, leaf 11010), (2, leaf 11002), (3, leaf 11011), (7, leaf 11012), (15, leaf 11013), (31, leaf 11014), (63, leaf 11015), (127, leaf 11016), (255, leaf 11017)],
  branch [(0, leaf 10640), (1, leaf 10988), (2, leaf 10989), (3, leaf 11018), (7, leaf 11019), (15, leaf 11020), (31, leaf 11021)],
  branch [(0, leaf 10693), (1, leaf 11022), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11026), (63, leaf 11027), (127, leaf 11028), (255, leaf 11029)],
  branch [(0, leaf 10640), (1, leaf 10988), (2, leaf 10989), (3, leaf 11018), (7, leaf 11019), (15, leaf 11030)],
  branch [(0, leaf 10640), (1, leaf 11031), (2, leaf 11032), (3, leaf 11033), (7, leaf 11034), (15, leaf 11035), (31, leaf 11036)],
  branch [(0, leaf 11037), (1, leaf 11038), (2, leaf 11039), (3, leaf 11040), (7, leaf 10982), (15, leaf 11041), (31, leaf 11042), (63, leaf 11043), (127, leaf 10986), (255, leaf 10987)],
  branch [(0, leaf 11044), (1, leaf 10979), (2, leaf 10980), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048)],
  branch [(0, leaf 11049), (1, leaf 10995), (2, leaf 10996), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053)],
  branch [(0, leaf 11054), (1, leaf 11055), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056)],
  branch [(0, leaf 11057), (1, leaf 11058), (2, leaf 11059), (3, leaf 11060), (7, leaf 11061), (15, leaf 11062), (31, leaf 11063)],
  branch [(0, leaf 10978), (1, leaf 10979), (2, leaf 10980), (3, leaf 11064), (7, leaf 11065), (15, leaf 11066), (31, leaf 11067), (63, leaf 11068), (127, leaf 11008), (255, leaf 11009)],
  branch [(0, leaf 11069), (1, leaf 10995), (2, leaf 10996), (3, leaf 11040), (7, leaf 10997), (15, leaf 10998), (31, leaf 11070)],
  branch [(0, leaf 11071), (1, leaf 11072), (2, leaf 11002), (3, leaf 11003), (7, leaf 11004), (15, leaf 11005), (31, leaf 11021)],
  branch [(0, leaf 11073), (1, leaf 11058), (2, leaf 11074), (3, leaf 11018), (7, leaf 11019), (15, leaf 11020), (31, leaf 11021)],
  branch [(0, leaf 10994), (1, leaf 10995), (2, leaf 10996), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11075), (63, leaf 11076), (127, leaf 11028), (255, leaf 11029)],
  branch [(0, leaf 11000), (1, leaf 11001), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11048)],
  branch [(0, leaf 11077), (1, leaf 11058), (2, leaf 11078), (3, leaf 11018), (7, leaf 11019), (15, leaf 11030)],
  branch [(0, leaf 10693), (1, leaf 11010), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11053)],
  branch [(0, leaf 11079), (1, leaf 11058), (2, leaf 11080), (3, leaf 11060), (7, leaf 11081)],
  branch [(0, leaf 10640), (1, leaf 10988), (2, leaf 10989), (3, leaf 11018), (7, leaf 11082)],
  branch [(0, leaf 10978), (1, leaf 10979), (2, leaf 10980), (3, leaf 10981), (7, leaf 10982), (15, leaf 11083), (31, leaf 11084)],
  branch [(0, leaf 11069), (1, leaf 10995), (2, leaf 10996), (3, leaf 11085), (7, leaf 11086), (15, leaf 11087), (31, leaf 11088), (63, leaf 11089), (127, leaf 11090), (255, leaf 11091)],
  branch [(0, leaf 11071), (1, leaf 11072), (2, leaf 11002), (3, leaf 11092), (7, leaf 11093), (15, leaf 11094), (31, leaf 11095)],
  branch [(0, leaf 10994), (1, leaf 10995), (2, leaf 10996), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11075), (63, leaf 11076), (127, leaf 11028), (255, leaf 11029)],
  branch [(0, leaf 11000), (1, leaf 11001), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11048)],
  branch [(0, leaf 11077), (1, leaf 11058), (2, leaf 11078), (3, leaf 11060), (7, leaf 11061), (15, leaf 11096)],
  branch [(0, leaf 10693), (1, leaf 11010), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11053)],
  branch [(0, leaf 11079), (1, leaf 11058), (2, leaf 11080), (3, leaf 11097), (7, leaf 11098), (15, leaf 11099)],
  branch [(0, leaf 10640), (1, leaf 10988), (2, leaf 10989), (3, leaf 11097), (7, leaf 11098), (15, leaf 11100)],
  branch [(0, leaf 10693), (1, leaf 11022), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11026), (63, leaf 11027), (127, leaf 11028), (255, leaf 11029)],
  branch [(0, leaf 11101), (1, leaf 11102), (2, leaf 11103), (3, leaf 11104), (7, leaf 11105), (15, leaf 11106), (31, leaf 11056)],
  branch [(0, leaf 11107), (1, leaf 11038), (2, leaf 11039), (3, leaf 11108), (7, leaf 11109), (15, leaf 11110), (31, leaf 11021)],
  branch [(0, leaf 11111), (1, leaf 10979), (2, leaf 10980), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048)],
  branch [(0, leaf 11112), (1, leaf 10995), (2, leaf 10996), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053)],
  branch [(0, leaf 10762), (1, leaf 11113), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056)],
  branch [(0, leaf 11114), (1, leaf 11058), (2, leaf 11115), (3, leaf 11018), (7, leaf 11082)],
  branch [(0, leaf 11037), (1, leaf 11038), (2, leaf 11039), (3, leaf 11116), (7, leaf 11117), (15, leaf 11118), (31, leaf 11095)],
  branch [(0, leaf 11044), (1, leaf 10979), (2, leaf 10980), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048)],
  branch [(0, leaf 11049), (1, leaf 10995), (2, leaf 10996), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053)],
  branch [(0, leaf 11054), (1, leaf 11055), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056)],
  branch [(0, leaf 11057), (1, leaf 11058), (2, leaf 11059), (3, leaf 11097), (7, leaf 11098), (15, leaf 11100)],
  branch [(0, leaf 10978), (1, leaf 10979), (2, leaf 10980), (3, leaf 11064), (7, leaf 11065), (15, leaf 11066), (31, leaf 11067), (63, leaf 11068), (127, leaf 11008), (255, leaf 11009)],
  branch [(0, leaf 11069), (1, leaf 10995), (2, leaf 10996), (3, leaf 11085), (7, leaf 11086), (15, leaf 11087), (31, leaf 11088), (63, leaf 11089), (127, leaf 11090), (255, leaf 11091)],
  branch [(0, leaf 11071), (1, leaf 11072), (2, leaf 11002), (3, leaf 11003), (7, leaf 11004), (15, leaf 11005), (31, leaf 11021)],
  branch [(0, leaf 11073), (1, leaf 11058), (2, leaf 11074), (3, leaf 11018), (7, leaf 11019), (15, leaf 11020), (31, leaf 11021)],
  branch [(0, leaf 10994), (1, leaf 10995), (2, leaf 10996), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11075), (63, leaf 11076), (127, leaf 11028), (255, leaf 11029)],
  branch [(0, leaf 11000), (1, leaf 11001), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11048)],
  branch [(0, leaf 11077), (1, leaf 11058), (2, leaf 11078), (3, leaf 11018), (7, leaf 11019), (15, leaf 11030)],
  branch [(0, leaf 10693), (1, leaf 11010), (2, leaf 11002), (3, leaf 11023), (7, leaf 11024), (15, leaf 11025), (31, leaf 11053)],
  branch [(0, leaf 11079), (1, leaf 11058), (2, leaf 11080), (3, leaf 11097), (7, leaf 11098), (15, leaf 11099)],
  branch [(0, leaf 10640), (1, leaf 10988), (2, leaf 10989), (3, leaf 11018), (7, leaf 11082)],
  branch [(0, leaf 11119), (1, leaf 11120), (3, leaf 11121), (7, leaf 11122), (15, leaf 11123), (31, leaf 11056), (128, leaf 11124)],
  branch [(0, leaf 11125), (1, leaf 11102), (3, leaf 11104), (7, leaf 11105), (15, leaf 11106), (31, leaf 11056), (128, leaf 11126)],
  branch [(0, leaf 11127), (1, leaf 11038), (3, leaf 11108), (7, leaf 11109), (15, leaf 11110), (31, leaf 11021), (128, leaf 11128)],
  branch [(0, leaf 11129), (1, leaf 10979), (3, leaf 11045), (7, leaf 11046), (15, leaf 11047), (31, leaf 11048), (128, leaf 11130)],
  branch [(0, leaf 11131), (1, leaf 10995), (3, leaf 11050), (7, leaf 11051), (15, leaf 11052), (31, leaf 11053), (128, leaf 11132)],
  branch [(0, leaf 11133), (1, leaf 11134), (5, leaf 11135), (7, leaf 11024), (15, leaf 11025), (31, leaf 11056), (128, leaf 11136)],
  branch [(0, leaf 11137), (2, leaf 11138), (3, leaf 11018), (7, leaf 11082), (128, leaf 11139)],
  branch [(0, leaf 11140), (128, branch [(0, leaf 14370), (1, leaf 14371), (3, leaf 14372), (7, leaf 14373)]), (129, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14376), (7, leaf 14377)]), (130, leaf 11029), (132, leaf 11141), (136, leaf 11142), (144, branch [(0, leaf 14378), (1, leaf 14379)]), (145, leaf 10987), (160, branch [(0, leaf 14380), (1, leaf 14381), (3, leaf 14382)]), (161, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14382)]), (176, branch [(0, leaf 14378), (1, leaf 14383)]), (192, branch [(0, leaf 14384), (1, leaf 14385), (3, leaf 14386)]), (193, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14386)]), (208, branch [(0, leaf 14378), (1, leaf 14387)]), (224, branch [(0, leaf 14380), (1, leaf 14381), (3, leaf 14382)]), (225, branch [(0, leaf 14374), (1, leaf 14375), (3, leaf 14382)]), (240, branch [(0, leaf 14378), (1, leaf 14383)])],
  branch [(0, leaf 11143), (1, leaf 11144), (2, leaf 10650), (3, leaf 11145), (7, leaf 10652), (15, leaf 10653), (31, leaf 11146), (63, leaf 10655), (127, leaf 11147), (255, leaf 11148)],
  branch [(0, leaf 11149), (1, leaf 11150), (2, leaf 10662), (3, leaf 10663), (7, leaf 10664), (15, leaf 10665), (31, leaf 11151), (63, leaf 10667), (127, leaf 11147), (255, leaf 11148)],
  branch [(0, leaf 11152), (1, leaf 11153), (2, leaf 11154), (3, leaf 11155), (7, leaf 11156), (15, leaf 11157), (31, leaf 11158)],
  branch [(0, leaf 11159), (1, leaf 11150), (2, leaf 10748), (3, leaf 11160), (7, leaf 11161), (15, leaf 11162), (31, leaf 11163), (63, leaf 10711), (127, leaf 11164), (255, leaf 11165)],
  branch [(0, leaf 11152), (1, leaf 11153), (2, leaf 11154), (3, leaf 11166), (7, leaf 11167), (15, leaf 11168), (31, leaf 11169), (63, leaf 10699), (127, leaf 11170), (255, leaf 11171)],
  branch [(0, leaf 11152), (1, leaf 11172), (2, leaf 11154), (3, leaf 11155), (7, leaf 11156), (15, leaf 11157), (31, leaf 11173), (63, leaf 10682), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 11176), (1, leaf 11177), (2, leaf 10727), (3, leaf 10728), (7, leaf 10652), (15, leaf 11178), (31, leaf 11179), (63, leaf 10731), (127, leaf 11147), (255, leaf 11148)],
  branch [(0, leaf 11180), (1, leaf 11144), (2, leaf 10650), (3, leaf 11181), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 11185), (1, leaf 11186), (2, leaf 10670), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11158)],
  branch [(0, leaf 11143), (1, leaf 11144), (2, leaf 10650), (3, leaf 11190), (7, leaf 11191), (15, leaf 11192), (31, leaf 11193)],
  branch [(0, leaf 11194), (1, leaf 11186), (2, leaf 10670), (3, leaf 10728), (7, leaf 11195), (15, leaf 11196), (31, leaf 10746)],
  branch [(0, leaf 11149), (1, leaf 11150), (2, leaf 10662), (3, leaf 11160), (7, leaf 11161), (15, leaf 11162), (31, leaf 11197)],
  branch [(0, leaf 11198), (1, leaf 11186), (2, leaf 10670), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11199), (63, leaf 10675), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 11152), (1, leaf 11153), (2, leaf 11154), (3, leaf 11155), (7, leaf 11156), (15, leaf 11157), (31, leaf 11158)],
  branch [(0, leaf 11143), (1, leaf 11144), (2, leaf 10650), (3, leaf 11145), (7, leaf 10652), (15, leaf 11200), (31, leaf 11201)],
  branch [(0, leaf 11194), (1, leaf 11186), (2, leaf 10670), (3, leaf 11202), (7, leaf 11203), (15, leaf 11204), (31, leaf 11205)],
  branch [(0, leaf 11149), (1, leaf 11150), (2, leaf 10662), (3, leaf 11206), (7, leaf 11207), (15, leaf 11208), (31, leaf 11209), (63, leaf 11210), (127, leaf 11211), (255, leaf 11212)],
  branch [(0, leaf 11198), (1, leaf 11186), (2, leaf 10670), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11199), (63, leaf 10675), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 11152), (1, leaf 11153), (2, leaf 11154), (3, leaf 11155), (7, leaf 11156), (15, leaf 11157), (31, leaf 11158)],
  branch [(0, leaf 11198), (1, leaf 11186), (2, leaf 10670), (3, leaf 11145), (7, leaf 11195), (15, leaf 11196), (31, leaf 10685)],
  branch [(0, leaf 11152), (1, leaf 11172), (2, leaf 11154), (3, leaf 11155), (7, leaf 11156), (15, leaf 11157), (31, leaf 11173), (63, leaf 10682), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 11213), (1, leaf 11214), (2, leaf 11215), (3, leaf 11216), (7, leaf 11217), (15, leaf 11218), (31, leaf 11158)],
  branch [(0, leaf 10589), (1, leaf 11177), (2, leaf 10727), (3, leaf 11219), (7, leaf 11220), (15, leaf 11221), (31, leaf 11222)],
  branch [(0, leaf 10591), (1, leaf 11144), (2, leaf 10650), (3, leaf 11181), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 10599), (1, leaf 11186), (2, leaf 10670), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11158)],
  branch [(0, leaf 11176), (1, leaf 11177), (2, leaf 10727), (3, leaf 11223), (7, leaf 11224), (15, leaf 11225), (31, leaf 11205)],
  branch [(0, leaf 11180), (1, leaf 11144), (2, leaf 10650), (3, leaf 11181), (7, leaf 11182), (15, leaf 11183), (31, leaf 11184), (63, leaf 10737), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 11185), (1, leaf 11186), (2, leaf 10670), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11158)],
  branch [(0, leaf 11143), (1, leaf 11144), (2, leaf 10650), (3, leaf 11190), (7, leaf 11191), (15, leaf 11192), (31, leaf 11193)],
  branch [(0, leaf 11194), (1, leaf 11186), (2, leaf 10670), (3, leaf 11202), (7, leaf 11203), (15, leaf 11204), (31, leaf 11205)],
  branch [(0, leaf 11149), (1, leaf 11150), (2, leaf 10662), (3, leaf 11160), (7, leaf 11161), (15, leaf 11162), (31, leaf 11197)],
  branch [(0, leaf 11198), (1, leaf 11186), (2, leaf 10670), (3, leaf 11187), (7, leaf 11188), (15, leaf 11189), (31, leaf 11199), (63, leaf 10675), (127, leaf 11174), (255, leaf 11175)],
  branch [(0, leaf 11152), (1, leaf 11153), (2, leaf 11154), (3, leaf 11155), (7, leaf 11156), (15, leaf 11157), (31, leaf 11158)],
  branch [(0, leaf 11226), (1, leaf 10765), (3, leaf 10766), (7, leaf 10767), (15, leaf 10768), (31, leaf 11158), (128, leaf 10771)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 1792) (leaf 0))

private theorem checked1792_1796 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1796) :
    checkRoot i = true :=
  checkBlock_sound (start := 1792) (count := 4) (by decide +kernel) i hl hh
private theorem checked1796_1800 (i : Nat) (hl : 1796 ≤ i) (hh : i < 1800) :
    checkRoot i = true :=
  checkBlock_sound (start := 1796) (count := 4) (by decide +kernel) i hl hh
private theorem checked1792_1800 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1800) :
    checkRoot i = true :=
  replay_split checked1792_1796 checked1796_1800 i hl hh
private theorem checked1800_1804 (i : Nat) (hl : 1800 ≤ i) (hh : i < 1804) :
    checkRoot i = true :=
  checkBlock_sound (start := 1800) (count := 4) (by decide +kernel) i hl hh
private theorem checked1804_1808 (i : Nat) (hl : 1804 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  checkBlock_sound (start := 1804) (count := 4) (by decide +kernel) i hl hh
private theorem checked1800_1808 (i : Nat) (hl : 1800 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  replay_split checked1800_1804 checked1804_1808 i hl hh
private theorem checked1792_1808 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  replay_split checked1792_1800 checked1800_1808 i hl hh
private theorem checked1808_1812 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1812) :
    checkRoot i = true :=
  checkBlock_sound (start := 1808) (count := 4) (by decide +kernel) i hl hh
private theorem checked1812_1816 (i : Nat) (hl : 1812 ≤ i) (hh : i < 1816) :
    checkRoot i = true :=
  checkBlock_sound (start := 1812) (count := 4) (by decide +kernel) i hl hh
private theorem checked1808_1816 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1816) :
    checkRoot i = true :=
  replay_split checked1808_1812 checked1812_1816 i hl hh
private theorem checked1816_1820 (i : Nat) (hl : 1816 ≤ i) (hh : i < 1820) :
    checkRoot i = true :=
  checkBlock_sound (start := 1816) (count := 4) (by decide +kernel) i hl hh
private theorem checked1820_1824 (i : Nat) (hl : 1820 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  checkBlock_sound (start := 1820) (count := 4) (by decide +kernel) i hl hh
private theorem checked1816_1824 (i : Nat) (hl : 1816 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1816_1820 checked1820_1824 i hl hh
private theorem checked1808_1824 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1808_1816 checked1816_1824 i hl hh
private theorem checked1792_1824 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1792_1808 checked1808_1824 i hl hh
private theorem checked1824_1828 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1828) :
    checkRoot i = true :=
  checkBlock_sound (start := 1824) (count := 4) (by decide +kernel) i hl hh
private theorem checked1828_1832 (i : Nat) (hl : 1828 ≤ i) (hh : i < 1832) :
    checkRoot i = true :=
  checkBlock_sound (start := 1828) (count := 4) (by decide +kernel) i hl hh
private theorem checked1824_1832 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1832) :
    checkRoot i = true :=
  replay_split checked1824_1828 checked1828_1832 i hl hh
private theorem checked1832_1836 (i : Nat) (hl : 1832 ≤ i) (hh : i < 1836) :
    checkRoot i = true :=
  checkBlock_sound (start := 1832) (count := 4) (by decide +kernel) i hl hh
private theorem checked1836_1840 (i : Nat) (hl : 1836 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  checkBlock_sound (start := 1836) (count := 4) (by decide +kernel) i hl hh
private theorem checked1832_1840 (i : Nat) (hl : 1832 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  replay_split checked1832_1836 checked1836_1840 i hl hh
private theorem checked1824_1840 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  replay_split checked1824_1832 checked1832_1840 i hl hh
private theorem checked1840_1844 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1844) :
    checkRoot i = true :=
  checkBlock_sound (start := 1840) (count := 4) (by decide +kernel) i hl hh
private theorem checked1844_1848 (i : Nat) (hl : 1844 ≤ i) (hh : i < 1848) :
    checkRoot i = true :=
  checkBlock_sound (start := 1844) (count := 4) (by decide +kernel) i hl hh
private theorem checked1840_1848 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1848) :
    checkRoot i = true :=
  replay_split checked1840_1844 checked1844_1848 i hl hh
private theorem checked1848_1852 (i : Nat) (hl : 1848 ≤ i) (hh : i < 1852) :
    checkRoot i = true :=
  checkBlock_sound (start := 1848) (count := 4) (by decide +kernel) i hl hh
private theorem checked1852_1856 (i : Nat) (hl : 1852 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  checkBlock_sound (start := 1852) (count := 4) (by decide +kernel) i hl hh
private theorem checked1848_1856 (i : Nat) (hl : 1848 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1848_1852 checked1852_1856 i hl hh
private theorem checked1840_1856 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1840_1848 checked1848_1856 i hl hh
private theorem checked1824_1856 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1824_1840 checked1840_1856 i hl hh
private theorem checked1792_1856 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1792_1824 checked1824_1856 i hl hh
private theorem checked1856_1860 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1860) :
    checkRoot i = true :=
  checkBlock_sound (start := 1856) (count := 4) (by decide +kernel) i hl hh
private theorem checked1860_1864 (i : Nat) (hl : 1860 ≤ i) (hh : i < 1864) :
    checkRoot i = true :=
  checkBlock_sound (start := 1860) (count := 4) (by decide +kernel) i hl hh
private theorem checked1856_1864 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1864) :
    checkRoot i = true :=
  replay_split checked1856_1860 checked1860_1864 i hl hh
private theorem checked1864_1868 (i : Nat) (hl : 1864 ≤ i) (hh : i < 1868) :
    checkRoot i = true :=
  checkBlock_sound (start := 1864) (count := 4) (by decide +kernel) i hl hh
private theorem checked1868_1872 (i : Nat) (hl : 1868 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  checkBlock_sound (start := 1868) (count := 4) (by decide +kernel) i hl hh
private theorem checked1864_1872 (i : Nat) (hl : 1864 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  replay_split checked1864_1868 checked1868_1872 i hl hh
private theorem checked1856_1872 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  replay_split checked1856_1864 checked1864_1872 i hl hh
private theorem checked1872_1876 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1876) :
    checkRoot i = true :=
  checkBlock_sound (start := 1872) (count := 4) (by decide +kernel) i hl hh
private theorem checked1876_1880 (i : Nat) (hl : 1876 ≤ i) (hh : i < 1880) :
    checkRoot i = true :=
  checkBlock_sound (start := 1876) (count := 4) (by decide +kernel) i hl hh
private theorem checked1872_1880 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1880) :
    checkRoot i = true :=
  replay_split checked1872_1876 checked1876_1880 i hl hh
private theorem checked1880_1884 (i : Nat) (hl : 1880 ≤ i) (hh : i < 1884) :
    checkRoot i = true :=
  checkBlock_sound (start := 1880) (count := 4) (by decide +kernel) i hl hh
private theorem checked1884_1888 (i : Nat) (hl : 1884 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  checkBlock_sound (start := 1884) (count := 4) (by decide +kernel) i hl hh
private theorem checked1880_1888 (i : Nat) (hl : 1880 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1880_1884 checked1884_1888 i hl hh
private theorem checked1872_1888 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1872_1880 checked1880_1888 i hl hh
private theorem checked1856_1888 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1856_1872 checked1872_1888 i hl hh
private theorem checked1888_1892 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1892) :
    checkRoot i = true :=
  checkBlock_sound (start := 1888) (count := 4) (by decide +kernel) i hl hh
private theorem checked1892_1896 (i : Nat) (hl : 1892 ≤ i) (hh : i < 1896) :
    checkRoot i = true :=
  checkBlock_sound (start := 1892) (count := 4) (by decide +kernel) i hl hh
private theorem checked1888_1896 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1896) :
    checkRoot i = true :=
  replay_split checked1888_1892 checked1892_1896 i hl hh
private theorem checked1896_1900 (i : Nat) (hl : 1896 ≤ i) (hh : i < 1900) :
    checkRoot i = true :=
  checkBlock_sound (start := 1896) (count := 4) (by decide +kernel) i hl hh
private theorem checked1900_1904 (i : Nat) (hl : 1900 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  checkBlock_sound (start := 1900) (count := 4) (by decide +kernel) i hl hh
private theorem checked1896_1904 (i : Nat) (hl : 1896 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  replay_split checked1896_1900 checked1900_1904 i hl hh
private theorem checked1888_1904 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  replay_split checked1888_1896 checked1896_1904 i hl hh
private theorem checked1904_1908 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1908) :
    checkRoot i = true :=
  checkBlock_sound (start := 1904) (count := 4) (by decide +kernel) i hl hh
private theorem checked1908_1912 (i : Nat) (hl : 1908 ≤ i) (hh : i < 1912) :
    checkRoot i = true :=
  checkBlock_sound (start := 1908) (count := 4) (by decide +kernel) i hl hh
private theorem checked1904_1912 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1912) :
    checkRoot i = true :=
  replay_split checked1904_1908 checked1908_1912 i hl hh
private theorem checked1912_1916 (i : Nat) (hl : 1912 ≤ i) (hh : i < 1916) :
    checkRoot i = true :=
  checkBlock_sound (start := 1912) (count := 4) (by decide +kernel) i hl hh
private theorem checked1916_1920 (i : Nat) (hl : 1916 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  checkBlock_sound (start := 1916) (count := 4) (by decide +kernel) i hl hh
private theorem checked1912_1920 (i : Nat) (hl : 1912 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1912_1916 checked1916_1920 i hl hh
private theorem checked1904_1920 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1904_1912 checked1912_1920 i hl hh
private theorem checked1888_1920 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1888_1904 checked1904_1920 i hl hh
private theorem checked1856_1920 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1856_1888 checked1888_1920 i hl hh
private theorem checked1792_1920 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1792_1856 checked1856_1920 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1792 ≤ i)
    (hh : i < 1920) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1792_1920 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1792
