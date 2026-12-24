/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots1408
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 1408. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1408

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 9089), (7, leaf 9090), (15, leaf 9091), (31, leaf 8724)],
  branch [(0, leaf 8672), (1, leaf 9081), (2, leaf 8630), (3, leaf 9092), (7, leaf 9093), (15, leaf 9094), (31, leaf 9095), (63, leaf 8661), (127, leaf 9087), (255, leaf 9088)],
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 9089), (7, leaf 9090), (15, leaf 9091), (31, leaf 9096)],
  branch [(0, leaf 9097), (1, leaf 9098), (2, leaf 9099), (3, leaf 9100), (7, leaf 9084), (15, leaf 9101), (31, leaf 9102), (63, leaf 8716), (127, leaf 9087), (255, leaf 9088)],
  branch [(0, leaf 9103), (1, leaf 9081), (2, leaf 9082), (3, leaf 9083), (7, leaf 9104), (15, leaf 9105), (31, leaf 8669)],
  branch [(0, leaf 9106), (1, leaf 9107), (2, leaf 8630), (3, leaf 9092), (7, leaf 9108), (15, leaf 9109), (31, leaf 9110)],
  branch [(0, leaf 9111), (1, leaf 8629), (2, leaf 9112), (3, leaf 9089), (7, leaf 9090), (15, leaf 9091), (31, leaf 8724)],
  branch [(0, leaf 9080), (1, leaf 9081), (2, leaf 9082), (3, leaf 9083), (7, leaf 9113), (15, leaf 9114), (31, leaf 9115)],
  branch [(0, leaf 8655), (1, leaf 9098), (2, leaf 8630), (3, leaf 9092), (7, leaf 9093), (15, leaf 9094), (31, leaf 9095), (63, leaf 8661), (127, leaf 9087), (255, leaf 9088)],
  branch [(0, leaf 9116), (1, leaf 8629), (2, leaf 9099), (3, leaf 9089), (7, leaf 9117), (15, leaf 9118), (31, leaf 9119)],
  branch [(0, leaf 9120), (1, leaf 9121), (2, leaf 9122), (3, leaf 9123), (7, leaf 9124), (15, leaf 9125), (31, leaf 8669)],
  branch [(0, leaf 8672), (1, leaf 9081), (2, leaf 8630), (3, leaf 9092), (7, leaf 9108), (15, leaf 9109), (31, leaf 9126)],
  branch [(0, leaf 9127), (1, leaf 8629), (2, leaf 9082), (3, leaf 9089), (7, leaf 9117), (15, leaf 9128)],
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 9089), (7, leaf 9090), (15, leaf 9091), (31, leaf 8724)],
  branch [(0, leaf 9080), (1, leaf 9081), (2, leaf 9082), (3, leaf 9083), (7, leaf 9084), (15, leaf 9129), (31, leaf 8689)],
  branch [(0, leaf 9116), (1, leaf 8629), (2, leaf 9099), (3, leaf 9089), (7, leaf 9130), (15, leaf 9131), (31, leaf 8736)],
  branch [(0, leaf 9120), (1, leaf 9121), (2, leaf 9122), (3, leaf 9123), (7, leaf 9124), (15, leaf 9125), (31, leaf 8669)],
  branch [(0, leaf 8672), (1, leaf 9081), (2, leaf 8630), (3, leaf 9092), (7, leaf 9108), (15, leaf 9109), (31, leaf 9126)],
  branch [(0, leaf 9127), (1, leaf 8629), (2, leaf 9082), (3, leaf 9089), (7, leaf 9090), (15, leaf 9132)],
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 9089), (7, leaf 9130), (15, leaf 9133)],
  branch [(0, leaf 9120), (1, leaf 8673), (2, leaf 9134), (3, leaf 9135), (5, leaf 9136), (7, leaf 9137), (15, leaf 9138), (31, leaf 9139), (63, leaf 8743), (127, leaf 9140), (255, leaf 9141)],
  branch [(0, leaf 9127), (1, leaf 8629), (2, leaf 9082), (3, leaf 9089), (7, leaf 9117), (15, leaf 9118), (31, leaf 9115)],
  branch [(0, leaf 8696), (1, leaf 9121), (2, leaf 8697), (3, leaf 9142), (7, leaf 9108), (15, leaf 9109), (31, leaf 9143), (63, leaf 8702), (127, leaf 9144), (255, leaf 9145)],
  branch [(0, leaf 9146), (1, leaf 8639), (2, leaf 9122), (3, leaf 9147), (7, leaf 9117), (15, leaf 9128)],
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 9089), (7, leaf 9090), (15, leaf 9132)],
  branch [(0, leaf 9148), (1, leaf 9107), (2, leaf 9112), (3, leaf 9149), (7, leaf 9150), (15, leaf 9151), (31, leaf 9110)],
  branch [(0, leaf 8583), (1, leaf 9098), (2, leaf 9099), (3, leaf 9100), (7, leaf 9152), (15, leaf 9153), (31, leaf 9119)],
  branch [(0, leaf 8585), (1, leaf 9081), (2, leaf 9082), (3, leaf 9083), (7, leaf 9104), (15, leaf 9105), (31, leaf 8669)],
  branch [(0, leaf 9154), (1, leaf 9155), (2, leaf 8630), (3, leaf 9092), (7, leaf 9108), (15, leaf 9109), (31, leaf 9110)],
  branch [(0, leaf 9156), (1, leaf 8629), (2, leaf 9157), (3, leaf 9089), (7, leaf 9158)],
  branch [(0, leaf 9097), (1, leaf 9098), (2, leaf 9099), (3, leaf 9100), (7, leaf 9159), (15, leaf 9160), (31, leaf 8736)],
  branch [(0, leaf 9103), (1, leaf 9081), (2, leaf 9082), (3, leaf 9083), (7, leaf 9104), (15, leaf 9105), (31, leaf 8669)],
  branch [(0, leaf 9106), (1, leaf 9107), (2, leaf 8630), (3, leaf 9092), (7, leaf 9108), (15, leaf 9109), (31, leaf 9110)],
  branch [(0, leaf 9111), (1, leaf 8629), (2, leaf 9112), (3, leaf 9089), (7, leaf 9130), (15, leaf 9133)],
  branch [(0, leaf 9080), (1, leaf 9081), (2, leaf 9082), (3, leaf 9083), (7, leaf 9113), (15, leaf 9114), (31, leaf 9115)],
  branch [(0, leaf 8655), (1, leaf 9098), (2, leaf 8630), (3, leaf 9092), (7, leaf 9161), (15, leaf 9162), (31, leaf 9163)],
  branch [(0, leaf 9116), (1, leaf 8629), (2, leaf 9099), (3, leaf 9089), (7, leaf 9117), (15, leaf 9118), (31, leaf 9119)],
  branch [(0, leaf 9120), (1, leaf 9121), (2, leaf 9122), (3, leaf 9123), (7, leaf 9124), (15, leaf 9125), (31, leaf 8669)],
  branch [(0, leaf 8672), (1, leaf 9081), (2, leaf 8630), (3, leaf 9092), (7, leaf 9108), (15, leaf 9109), (31, leaf 9126)],
  branch [(0, leaf 9127), (1, leaf 8629), (2, leaf 9082), (3, leaf 9089), (7, leaf 9117), (15, leaf 9128)],
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 9089), (7, leaf 9130), (15, leaf 9133)],
  branch [(0, leaf 9164), (1, leaf 9155), (3, leaf 9165), (7, leaf 8760), (15, leaf 8761), (31, leaf 9110), (128, leaf 8762)],
  branch [(0, leaf 9166), (1, leaf 9107), (3, leaf 9149), (7, leaf 9150), (15, leaf 9151), (31, leaf 9110), (128, leaf 9167)],
  branch [(0, leaf 9168), (1, leaf 9098), (3, leaf 9100), (7, leaf 9152), (15, leaf 9153), (31, leaf 9119), (128, leaf 9169)],
  branch [(0, leaf 9170), (1, leaf 9081), (3, leaf 9083), (7, leaf 9104), (15, leaf 9105), (31, leaf 8669), (128, leaf 9171)],
  branch [(0, leaf 9172), (1, leaf 9092), (5, leaf 9173), (7, leaf 9108), (15, leaf 9109), (31, leaf 9110), (128, leaf 9174)],
  branch [(0, leaf 9175), (2, leaf 9176), (6, leaf 9177), (7, leaf 9158), (128, leaf 9178)],
  branch [(0, leaf 9179), (128, branch [(0, leaf 13040), (1, leaf 13041), (3, leaf 13252), (7, leaf 13043)]), (129, branch [(0, leaf 13044), (1, leaf 13253), (3, leaf 13254), (7, leaf 13047)]), (130, branch [(0, leaf 13255), (1, leaf 13049), (3, leaf 13256), (7, leaf 13051)]), (131, branch [(0, leaf 13257), (1, leaf 13253), (3, leaf 13258), (7, leaf 13051)]), (132, leaf 9145), (136, leaf 9180), (144, branch [(0, leaf 13054), (1, leaf 13259), (3, leaf 13056)]), (145, leaf 9088), (146, branch [(0, leaf 13255), (1, leaf 13057)]), (160, branch [(0, leaf 13058), (1, leaf 13059), (3, leaf 13060)]), (161, branch [(0, leaf 13044), (1, leaf 13253), (3, leaf 13061)]), (162, leaf 9181), (176, branch [(0, leaf 13054), (1, leaf 13260)]), (192, branch [(0, leaf 13062), (1, leaf 13063), (3, leaf 13261), (7, leaf 13065)]), (193, branch [(0, leaf 13044), (1, leaf 13253), (3, leaf 13254), (7, leaf 13047)]), (194, branch [(0, leaf 13255), (1, leaf 13049), (3, leaf 13256), (7, leaf 13051)]), (195, branch [(0, leaf 13257), (1, leaf 13253), (3, leaf 13258), (7, leaf 13051)]), (208, branch [(0, leaf 13054), (1, leaf 13259), (3, leaf 13056)]), (210, branch [(0, leaf 13255), (1, leaf 13057)]), (224, branch [(0, leaf 13058), (1, leaf 13059), (3, leaf 13066)]), (225, branch [(0, leaf 13044), (1, leaf 13253), (3, leaf 13061)]), (240, branch [(0, leaf 13054), (1, leaf 13260)])],
  branch [(0, leaf 9182), (1, leaf 9183), (2, leaf 9184), (3, leaf 9185), (5, leaf 9186), (6, leaf 9187), (7, leaf 9188), (11, leaf 9189), (13, leaf 9190), (14, leaf 9191), (15, leaf 9192), (23, leaf 9193), (27, leaf 9194), (31, leaf 9195), (55, leaf 9196), (59, leaf 9197), (63, leaf 9198), (119, leaf 9199), (123, leaf 9200), (127, leaf 9201), (247, leaf 9202), (251, leaf 9203), (255, branch [(0, leaf 13262), (1, leaf 13263), (3, leaf 13264)])],
  branch [(0, leaf 9203), (4, leaf 9204), (5, leaf 9205), (6, leaf 9206), (7, leaf 9207), (15, leaf 9208)],
  branch [(0, leaf 9209), (1, leaf 9205), (2, leaf 9210), (3, leaf 9211), (7, leaf 9207), (15, leaf 9212), (31, leaf 9213)],
  branch [(0, leaf 9214), (1, leaf 9215), (2, leaf 9216), (3, leaf 9217), (5, leaf 9218), (6, leaf 9219), (7, leaf 9220), (11, leaf 9221), (13, leaf 9222), (14, leaf 9223), (15, leaf 9224), (23, leaf 9225), (27, leaf 9226), (31, leaf 9227), (55, leaf 9228), (59, leaf 9229), (63, leaf 9230), (119, leaf 9231), (123, leaf 9232), (127, leaf 9233), (247, leaf 9234), (251, leaf 9235), (255, branch [(0, leaf 13265), (1, leaf 13266), (3, leaf 13264)])],
  branch [(0, leaf 9236), (1, leaf 9237), (2, leaf 9238), (3, leaf 9239), (5, leaf 9240), (6, leaf 9241), (7, leaf 9242), (11, leaf 9243), (13, leaf 9244), (14, leaf 9245), (15, leaf 9246), (23, leaf 9247), (31, leaf 9248), (55, leaf 9249), (63, leaf 9250), (119, leaf 9199), (127, leaf 9251), (247, leaf 9252), (255, leaf 9253)],
  branch [(0, leaf 9254), (1, leaf 9255), (2, leaf 9256), (3, leaf 9257), (5, leaf 9258), (6, leaf 9259), (7, leaf 9260), (13, leaf 9261), (14, leaf 9223), (15, leaf 9224), (31, leaf 9262), (35, leaf 9263), (39, leaf 9264), (63, leaf 9230), (99, leaf 9265), (103, leaf 9266), (127, leaf 9233), (227, leaf 9267), (231, leaf 9268), (255, branch [(0, leaf 13265), (1, leaf 13266), (3, leaf 13267)])],
  branch [(0, leaf 9269), (1, leaf 9270), (2, leaf 9206), (3, leaf 9271), (7, leaf 9272), (15, leaf 9208)],
  branch [(0, leaf 9273), (1, leaf 9274), (2, leaf 9210), (3, leaf 9275), (7, leaf 9276), (15, leaf 9277), (31, leaf 9213)],
  branch [(0, leaf 9278), (1, leaf 9279), (2, leaf 9280), (3, leaf 9281), (5, leaf 9282), (6, leaf 9283), (7, leaf 9284), (11, leaf 9285), (13, leaf 9286), (14, leaf 9245), (15, leaf 9287), (31, leaf 9288), (39, leaf 9289), (63, leaf 9290), (103, leaf 9291), (127, leaf 9251), (231, leaf 9292), (255, leaf 9253)],
  branch [(0, leaf 9293), (1, leaf 9270), (2, leaf 9294), (3, leaf 9271), (7, leaf 9295), (15, leaf 9208)],
  branch [(0, leaf 9296), (1, leaf 9205), (2, leaf 9297), (3, leaf 9211), (7, leaf 9207), (15, leaf 9208)],
  branch [(0, leaf 9298), (1, leaf 9274), (2, leaf 9210), (3, leaf 9275), (7, leaf 9276), (15, leaf 9277), (31, leaf 9213)],
  branch [(0, leaf 9299), (1, leaf 9300), (2, leaf 9301), (3, leaf 9302), (6, leaf 9303), (7, leaf 9304), (14, leaf 9245), (15, leaf 9287), (17, leaf 9305), (19, leaf 9306), (23, leaf 9307), (31, leaf 9288), (63, leaf 9290), (81, leaf 9308), (83, leaf 9309), (87, leaf 9310), (127, leaf 9251), (209, branch [(0, leaf 13268), (1, leaf 13269)]), (211, branch [(0, leaf 13270), (1, leaf 13271)]), (213, branch [(0, leaf 13268), (1, leaf 13272)]), (215, branch [(0, leaf 13273), (1, leaf 13274)]), (241, branch [(0, leaf 13268), (1, leaf 13269)]), (243, branch [(0, leaf 13270), (1, leaf 13275)]), (245, branch [(0, leaf 13268), (1, leaf 13272)]), (247, branch [(0, leaf 13273), (1, leaf 13274)]), (249, leaf 9311), (251, leaf 9312), (255, leaf 9253)],
  branch [(0, leaf 9313), (1, leaf 9314), (2, leaf 9294), (17, leaf 9315), (81, leaf 9316), (209, branch [(0, leaf 13276), (1, leaf 13277)]), (211, branch [(0, leaf 13276), (1, leaf 13278)]), (213, leaf 9317), (215, leaf 9295), (217, leaf 9318), (219, leaf 9319), (223, leaf 9208), (241, branch [(0, leaf 13276), (1, leaf 13277)]), (243, branch [(0, leaf 13276), (1, leaf 13279)])],
  branch [(0, leaf 9320), (1, leaf 9321), (2, leaf 9322), (3, leaf 9323), (5, leaf 9324), (6, leaf 9325), (7, leaf 9326), (13, leaf 9327), (14, leaf 9245), (15, leaf 9287), (31, leaf 9288), (35, leaf 9328), (39, leaf 9329), (63, leaf 9290), (99, leaf 9330), (103, leaf 9331), (127, leaf 9251), (227, leaf 9332), (231, leaf 9333), (255, leaf 9253)],
  branch [(0, leaf 9334), (1, leaf 9335), (2, leaf 9336), (3, leaf 9337), (6, leaf 9338), (14, leaf 9223), (16, leaf 9339), (17, leaf 9340), (19, leaf 9341), (23, leaf 9342), (31, leaf 9230), (81, leaf 9343), (83, leaf 9344), (87, leaf 9345), (95, leaf 9233), (209, branch [(0, leaf 13280), (1, leaf 13281), (17, leaf 13282), (81, leaf 13283), (209, leaf 13284), (465, branch [(0, leaf 7397), (1, leaf 7398)]), (467, branch [(0, leaf 7397), (1, leaf 7399)]), (469, leaf 13285), (473, leaf 13286), (497, branch [(0, leaf 7397), (1, leaf 7398)]), (499, branch [(0, leaf 7397), (1, leaf 7399)])]), (211, branch [(0, leaf 13287), (1, leaf 13288), (17, leaf 13289), (81, leaf 13290), (209, leaf 13291), (465, branch [(0, leaf 7400), (1, leaf 7401)]), (467, branch [(0, leaf 7400), (1, leaf 7402)]), (469, leaf 13292), (473, leaf 13293), (497, branch [(0, leaf 7400), (1, leaf 7401)]), (499, branch [(0, leaf 7400), (1, leaf 7402)])]), (213, branch [(0, leaf 13280), (1, leaf 13294)]), (215, branch [(0, leaf 13295), (1, leaf 13296)]), (217, branch [(0, leaf 13280), (1, leaf 13297)]), (219, branch [(0, leaf 13287), (1, leaf 13298)]), (221, branch [(0, leaf 13280), (1, leaf 13294)]), (223, branch [(0, leaf 13265), (1, leaf 13299)]), (227, leaf 9346), (241, branch [(0, leaf 13280), (1, leaf 13281), (17, leaf 13282), (81, leaf 13283), (209, leaf 13284), (465, branch [(0, leaf 7397), (1, leaf 7403)]), (467, branch [(0, leaf 7397), (1, leaf 7404)]), (469, leaf 13285), (473, leaf 13286), (497, branch [(0, leaf 7397), (1, leaf 7403)]), (499, branch [(0, leaf 7397), (1, leaf 7404)])]), (243, branch [(0, leaf 13287), (1, leaf 13300), (3, leaf 13301), (17, leaf 13289), (81, leaf 13290), (209, leaf 13291), (465, branch [(0, leaf 7400), (1, leaf 7405)]), (467, branch [(0, leaf 7400), (1, leaf 7406)]), (469, leaf 13292), (473, leaf 13293), (483, leaf 13302), (497, branch [(0, leaf 7400), (1, leaf 7405)]), (499, branch [(0, leaf 7400), (1, leaf 7406)])]), (245, branch [(0, leaf 13302), (16, leaf 13280), (17, leaf 13294)]), (247, branch [(0, leaf 13295), (1, leaf 13296)]), (249, branch [(0, leaf 13280), (1, leaf 13297)]), (251, branch [(0, leaf 13287), (1, leaf 13298)]), (253, branch [(0, leaf 13280), (1, leaf 13294)]), (255, branch [(0, leaf 13265), (1, leaf 13266), (3, leaf 13264)])],
  branch [(0, leaf 9347), (1, leaf 9270), (3, leaf 9271), (7, leaf 9348), (15, leaf 9208), (128, leaf 9349)],
  branch [(0, leaf 9350), (1, leaf 9351), (17, leaf 9352), (81, leaf 9316), (128, leaf 9353), (209, branch [(0, leaf 13303), (1, leaf 13304)]), (211, branch [(0, leaf 13303), (1, leaf 13305)]), (213, leaf 9354), (215, leaf 9272), (217, leaf 9355), (219, leaf 9356), (223, leaf 9208), (241, branch [(0, leaf 13303), (1, leaf 13304)]), (243, branch [(0, leaf 13303), (1, leaf 13306)])],
  branch [(0, leaf 9357), (1, leaf 9274), (3, leaf 9275), (7, leaf 9276), (15, leaf 9277), (31, leaf 9213), (128, leaf 9358)],
  branch [(0, leaf 9359), (1, leaf 9360), (17, leaf 9361), (81, leaf 9308), (83, leaf 9309), (87, leaf 9310), (95, leaf 9288), (127, leaf 9251), (128, leaf 9362), (129, leaf 9363), (145, leaf 9364), (209, branch [(0, leaf 13307), (1, leaf 13269), (2, leaf 13308)]), (211, branch [(0, leaf 13309), (1, leaf 13271), (2, leaf 13308)]), (213, branch [(0, leaf 13307), (1, leaf 13310), (2, leaf 13308)]), (215, branch [(0, leaf 13311), (1, leaf 13312), (2, leaf 13308)]), (241, branch [(0, leaf 13307), (1, leaf 13269), (2, leaf 13308)]), (243, branch [(0, leaf 13309), (1, leaf 13275), (2, leaf 13308)]), (245, branch [(0, leaf 13307), (1, leaf 13310), (2, leaf 13308)]), (247, branch [(0, leaf 13311), (1, leaf 13312), (2, leaf 13308)]), (249, leaf 9311), (251, leaf 9312), (255, leaf 9253)],
  branch [(0, leaf 9365), (128, branch [(0, leaf 13313), (1, leaf 13314), (2, leaf 13315), (3, leaf 13316), (7, leaf 13317), (15, leaf 13318)]), (129, branch [(0, leaf 13319), (1, leaf 13320), (3, leaf 13321), (7, leaf 13322), (15, leaf 13318)]), (130, branch [(0, leaf 13323), (1, leaf 13324), (3, leaf 13325), (7, leaf 13317), (15, leaf 13318)]), (131, branch [(0, leaf 13326), (1, leaf 13320), (3, leaf 13321), (7, leaf 13327), (15, leaf 13318)]), (132, leaf 9366), (136, leaf 9253), (144, branch [(0, leaf 13328), (1, leaf 13329), (3, leaf 13330), (7, leaf 13331)]), (145, branch [(0, leaf 13319), (1, leaf 13332), (3, leaf 13333), (7, leaf 13331)]), (146, branch [(0, leaf 13323), (1, leaf 13324), (3, leaf 13325), (7, leaf 13331)]), (147, branch [(0, leaf 13326), (1, leaf 13332), (3, leaf 13333), (7, leaf 13331)]), (160, branch [(0, leaf 13334), (1, leaf 13335), (3, leaf 13336), (7, leaf 13337)]), (161, branch [(0, leaf 13319), (1, leaf 13320), (3, leaf 13338), (7, leaf 13337)]), (162, branch [(0, leaf 13323), (1, leaf 13339), (3, leaf 13340), (7, leaf 13341)]), (163, branch [(0, leaf 13326), (1, leaf 13342), (3, leaf 13343), (7, leaf 13341)]), (176, branch [(0, leaf 13328), (1, leaf 13329), (3, leaf 13344)]), (177, branch [(0, leaf 13319), (1, leaf 13332), (3, leaf 13344)]), (178, branch [(0, leaf 13323), (1, leaf 13339), (3, leaf 13345)]), (179, branch [(0, leaf 13326), (1, leaf 13342), (3, leaf 13345)]), (192, branch [(0, leaf 13346), (1, leaf 13347), (3, leaf 13348), (7, leaf 13349)]), (193, branch [(0, leaf 13319), (1, leaf 13320), (3, leaf 13321), (7, leaf 13349)]), (194, branch [(0, leaf 13323), (1, leaf 13324), (3, leaf 13325), (7, leaf 13349)]), (195, branch [(0, leaf 13326), (1, leaf 13320), (3, leaf 13321), (7, leaf 13349)]), (208, branch [(0, leaf 13328), (1, leaf 13350), (3, leaf 13351), (7, leaf 13352)]), (209, branch [(0, leaf 13319), (1, leaf 13353), (3, leaf 13354), (7, leaf 13352)]), (210, branch [(0, leaf 13323), (1, leaf 13350), (3, leaf 13351), (7, leaf 13352)]), (211, branch [(0, leaf 13326), (1, leaf 13355), (3, leaf 13356), (7, leaf 13352)]), (224, branch [(0, leaf 13334), (1, leaf 13335), (3, leaf 13357)]), (225, branch [(0, leaf 13319), (1, leaf 13320), (3, leaf 13357)]), (226, branch [(0, leaf 13323), (1, leaf 13339), (3, leaf 13358)]), (227, branch [(0, leaf 13326), (1, leaf 13342), (3, leaf 13358)]), (240, branch [(0, leaf 13328), (1, leaf 13350), (3, leaf 13359)]), (241, branch [(0, leaf 13319), (1, leaf 13353), (3, leaf 13359)]), (242, branch [(0, leaf 13323), (1, leaf 13339), (3, leaf 13345)]), (243, branch [(0, leaf 13326), (1, leaf 13342), (3, leaf 13345)])],
  branch [(0, leaf 8430), (1, leaf 8431), (2, leaf 8432), (3, leaf 8775), (5, leaf 9367), (6, leaf 8435), (7, leaf 8436), (11, leaf 9368), (13, leaf 8438), (14, leaf 8439), (15, leaf 8440), (23, leaf 9369), (31, leaf 8442), (55, leaf 8443), (63, leaf 8444), (119, leaf 8445), (127, leaf 8446), (247, leaf 8447), (255, branch [(0, leaf 12969), (1, leaf 13360)])],
  branch [(0, leaf 8465), (1, leaf 9370), (2, leaf 9371), (3, leaf 9372), (5, leaf 8793), (6, leaf 8470), (7, leaf 9373), (11, leaf 9374), (13, leaf 8472), (14, leaf 8473), (15, leaf 8474), (23, leaf 9375), (31, leaf 8476), (55, leaf 9376), (63, leaf 8478), (119, leaf 9377), (127, leaf 8480), (247, leaf 9378), (255, leaf 8482)],
  branch [(0, leaf 9379), (1, leaf 9380), (2, leaf 8485), (3, leaf 9381), (5, leaf 9382), (6, leaf 8488), (7, leaf 9383), (11, leaf 8490), (13, leaf 8438), (14, leaf 8491), (15, leaf 8526), (23, leaf 9384), (31, leaf 8527), (55, leaf 8495), (63, leaf 8528), (119, leaf 8497), (127, leaf 8446), (247, leaf 9385), (255, branch [(0, leaf 12975), (1, leaf 13361)])],
  branch [(0, leaf 8541), (1, leaf 8458), (2, leaf 8542), (3, leaf 8451), (7, leaf 8543), (15, leaf 8544), (31, leaf 9386)],
  branch [(0, leaf 8547), (1, leaf 9387), (2, leaf 8549), (3, leaf 9388), (5, leaf 9389), (6, leaf 8590), (7, leaf 9390), (11, leaf 9374), (13, leaf 8438), (14, leaf 8439), (15, leaf 8554), (23, leaf 9391), (31, leaf 8556), (55, leaf 8557), (63, leaf 8558), (119, leaf 9377), (127, leaf 8480), (247, leaf 9392), (255, leaf 8482)],
  branch [(0, leaf 8561), (1, leaf 8449), (2, leaf 8450), (3, leaf 8562), (7, leaf 8581), (15, leaf 9393)],
  branch [(0, leaf 9394), (1, leaf 8566), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 9395)],
  branch [(0, leaf 9396), (1, leaf 8516), (2, leaf 8569), (3, leaf 8517), (7, leaf 8518), (15, leaf 8519), (31, leaf 9386)],
  branch [(0, leaf 8430), (1, leaf 8431), (2, leaf 8432), (3, leaf 8775), (5, leaf 9367), (6, leaf 8435), (7, leaf 8436), (11, leaf 9368), (13, leaf 8438), (14, leaf 8439), (15, leaf 8570), (23, leaf 9369), (31, leaf 8571), (55, leaf 8443), (63, leaf 8572), (119, leaf 8445), (127, leaf 8524), (247, leaf 8447), (255, leaf 8525)],
  branch [(0, leaf 8448), (1, leaf 8449), (2, leaf 8450), (3, leaf 8451), (7, leaf 8543), (15, leaf 9397)],
  branch [(0, leaf 8457), (1, leaf 8458), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8462), (31, leaf 9386)],
  branch [(0, leaf 8465), (1, leaf 9370), (2, leaf 9371), (3, leaf 8853), (5, leaf 8793), (6, leaf 8470), (7, leaf 9398), (11, leaf 9399), (13, leaf 8472), (14, leaf 8473), (15, leaf 8474), (23, leaf 9400), (31, leaf 8476), (55, leaf 8858), (63, leaf 8478), (119, leaf 8594), (127, leaf 8480), (247, leaf 8595), (255, leaf 8482)],
  branch [(0, leaf 8465), (1, leaf 9370), (2, leaf 9371), (3, leaf 9372), (5, leaf 8793), (6, leaf 8470), (7, leaf 9373), (11, leaf 9374), (13, leaf 8472), (14, leaf 8473), (15, leaf 8474), (23, leaf 9375), (31, leaf 8476), (55, leaf 9376), (63, leaf 8478), (119, leaf 9377), (127, leaf 8480), (247, leaf 9378), (255, leaf 8482)],
  branch [(0, leaf 8499), (1, leaf 8500), (2, leaf 8501), (3, leaf 8502), (5, leaf 8503), (6, leaf 9401), (7, leaf 8505), (11, leaf 8506), (13, leaf 8507), (15, leaf 9402), (22, leaf 9403), (23, leaf 8512), (31, leaf 9404), (63, leaf 9405), (86, leaf 8612), (87, leaf 8427), (127, leaf 8538), (214, leaf 9406), (215, leaf 9407), (255, leaf 8539)],
  branch [(0, leaf 9408), (1, leaf 8516), (2, leaf 8450), (3, leaf 8517), (7, leaf 8518), (15, leaf 8519), (31, leaf 9409)],
  branch [(0, leaf 8580), (1, leaf 8566), (2, leaf 8569), (3, leaf 8562), (7, leaf 8581), (15, leaf 9395)],
  branch [(0, leaf 8583), (1, leaf 8458), (2, leaf 8542), (3, leaf 8451), (7, leaf 8543), (15, leaf 9410)],
  branch [(0, leaf 8585), (1, leaf 8586), (2, leaf 8587), (3, leaf 8871), (5, leaf 8589), (6, leaf 8590), (7, leaf 8591), (11, leaf 9399), (13, leaf 8438), (14, leaf 8439), (15, leaf 8554), (23, leaf 8874), (31, leaf 8556), (55, leaf 8593), (63, leaf 8558), (119, leaf 8594), (127, leaf 8480), (247, leaf 8595), (255, leaf 8482)],
  branch [(0, leaf 8596), (1, leaf 8449), (2, leaf 8450), (3, leaf 8597), (7, leaf 8605), (15, leaf 9393)],
  branch [(0, leaf 8541), (1, leaf 8458), (2, leaf 8542), (3, leaf 8451), (7, leaf 8543), (15, leaf 9411)],
  branch [(0, leaf 8547), (1, leaf 9387), (2, leaf 8549), (3, leaf 9388), (5, leaf 9389), (6, leaf 9412), (7, leaf 9390), (11, leaf 9374), (13, leaf 8438), (15, leaf 8554), (22, leaf 9413), (23, leaf 8557), (31, leaf 8556), (63, leaf 8558), (86, leaf 8612), (87, leaf 9377), (127, leaf 8480), (214, leaf 9414), (215, leaf 9392), (255, leaf 8482)],
  branch [(0, leaf 8561), (1, leaf 8449), (2, leaf 8450), (3, leaf 8562), (7, leaf 8581), (15, leaf 9393)],
  branch [(0, leaf 9394), (1, leaf 8566), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 9395)],
  branch [(0, leaf 9396), (1, leaf 8516), (2, leaf 8569), (3, leaf 8517), (7, leaf 8518), (15, leaf 9411)],
  branch [(0, leaf 8430), (1, leaf 8431), (2, leaf 8432), (3, leaf 8775), (5, leaf 9367), (6, leaf 8435), (7, leaf 8436), (11, leaf 9368), (13, leaf 8438), (14, leaf 8439), (15, leaf 8570), (23, leaf 9369), (31, leaf 8571), (55, leaf 8443), (63, leaf 8572), (119, leaf 8445), (127, leaf 8524), (247, leaf 8447), (255, leaf 8525)],
  branch [(0, leaf 8448), (1, leaf 8449), (2, leaf 8450), (3, leaf 8451), (7, leaf 8543), (15, leaf 9397)],
  branch [(0, leaf 8457), (1, leaf 8458), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 9411)],
  branch [(0, leaf 8465), (1, leaf 9370), (2, leaf 9371), (3, leaf 8879), (5, leaf 8793), (6, leaf 8470), (7, leaf 8880), (13, leaf 8472), (14, leaf 8473), (15, leaf 8474), (19, leaf 9415), (23, leaf 9416), (31, leaf 8476), (51, leaf 8883), (55, leaf 8884), (63, leaf 8478), (115, leaf 8885), (119, leaf 9417), (127, leaf 8480), (243, branch [(0, leaf 13362), (1, leaf 13363)]), (247, branch [(0, leaf 13364), (1, leaf 13365)]), (251, leaf 9418), (255, leaf 8482)],
  branch [(0, leaf 8604), (1, leaf 8599), (3, leaf 8597), (7, leaf 8605), (15, leaf 9395), (128, leaf 8607)],
  branch [(0, leaf 9419), (1, leaf 8566), (3, leaf 8562), (7, leaf 8581), (15, leaf 9395), (128, leaf 8609)],
  branch [(0, leaf 8610), (1, leaf 8458), (3, leaf 8451), (7, leaf 8543), (15, leaf 9410), (128, leaf 8611)],
  branch [(0, leaf 8612), (1, leaf 8613), (3, leaf 8615), (19, leaf 9420), (51, leaf 8617), (115, leaf 9421), (119, leaf 8618), (127, leaf 8480), (128, leaf 9414), (129, leaf 9422), (131, leaf 8622), (147, leaf 9423), (179, leaf 8624), (243, branch [(0, leaf 13366), (1, leaf 13367), (2, leaf 13100)]), (247, branch [(0, leaf 12980), (1, leaf 13368), (2, leaf 13100)]), (251, leaf 9424), (255, leaf 8482)],
  branch [(0, leaf 9425), (1, leaf 8449), (3, leaf 8452), (19, leaf 9426), (23, leaf 9427), (31, leaf 9393), (128, leaf 9428)],
  branch [(0, leaf 9429), (128, branch [(0, leaf 12983), (1, leaf 12984), (3, leaf 12985), (7, leaf 12986), (15, leaf 13369)]), (129, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 12990), (7, leaf 13370)]), (130, branch [(0, leaf 12993), (1, leaf 12994), (3, leaf 12995), (7, leaf 13371)]), (131, branch [(0, leaf 12998), (1, leaf 12989), (3, leaf 13372), (7, leaf 13373)]), (132, branch [(0, leaf 13001), (1, leaf 13374), (3, leaf 13375)]), (133, branch [(0, leaf 12988), (1, leaf 13376), (3, leaf 13375)]), (134, branch [(0, leaf 13007), (1, leaf 13377)]), (135, branch [(0, leaf 13008), (1, leaf 13377)]), (136, leaf 8482), (144, branch [(0, leaf 13010), (1, leaf 13011), (3, leaf 13378)]), (145, leaf 8456), (146, branch [(0, leaf 12993), (1, leaf 13379)]), (148, branch [(0, leaf 13001), (1, leaf 13380)]), (150, branch [(0, leaf 13007), (1, leaf 13377)]), (160, branch [(0, leaf 13015), (1, leaf 13016), (3, leaf 13381)]), (161, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 13382)]), (162, leaf 8626), (164, branch [(0, leaf 13001), (1, leaf 13383)]), (165, branch [(0, leaf 12988), (1, leaf 13383)]), (176, branch [(0, leaf 13010), (1, leaf 13022)]), (180, branch [(0, leaf 13001), (1, leaf 13380)]), (192, branch [(0, leaf 13023), (1, leaf 13024), (3, leaf 13025), (7, leaf 13384)]), (193, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 12990), (7, leaf 13370)]), (194, branch [(0, leaf 12993), (1, leaf 12994), (3, leaf 12995), (7, leaf 13385)]), (195, branch [(0, leaf 12998), (1, leaf 12989), (3, leaf 13372), (7, leaf 13373)]), (196, leaf 8627), (208, branch [(0, leaf 13010), (1, leaf 13011), (3, leaf 13378)]), (210, branch [(0, leaf 12993), (1, leaf 13379)]), (224, branch [(0, leaf 13015), (1, leaf 13016), (3, leaf 13381)]), (225, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 13382)]), (240, branch [(0, leaf 13010), (1, leaf 13022)])],
  branch [(0, leaf 9430), (1, leaf 9431), (2, leaf 9432), (3, leaf 9433), (5, leaf 9434), (7, leaf 9435), (15, leaf 9436), (31, leaf 9437), (63, leaf 9438), (127, leaf 9439), (255, leaf 9440)],
  branch [(0, leaf 9296), (1, leaf 9441), (2, leaf 9442), (3, leaf 9443), (5, leaf 9444), (6, leaf 9445), (7, leaf 9446), (11, leaf 9285), (13, leaf 9244), (14, leaf 9447), (15, leaf 9448), (23, leaf 9449), (31, leaf 9450), (55, leaf 9451), (63, leaf 9452), (119, leaf 9453), (127, leaf 9454), (247, leaf 9455), (255, leaf 9456)],
  branch [(0, leaf 9457), (1, leaf 9458), (2, leaf 9459), (3, leaf 9460), (32, leaf 9461), (33, leaf 9462), (34, leaf 9463), (35, leaf 9464), (67, leaf 9465), (96, leaf 9466), (97, leaf 9467), (98, leaf 9468), (99, leaf 9469), (163, leaf 9470), (195, leaf 9471), (224, leaf 9472), (225, branch [(0, leaf 13386), (1, leaf 13387), (33, leaf 13388), (97, leaf 13389), (225, leaf 13390), (481, branch [(0, leaf 7407), (1, leaf 7408), (33, leaf 7409)]), (483, branch [(0, leaf 7407), (1, leaf 7408), (33, leaf 7410)]), (485, leaf 13391), (489, leaf 13392), (497, branch [(0, leaf 7407), (1, leaf 7403)]), (499, branch [(0, leaf 7407), (1, leaf 7403)])]), (226, branch [(0, leaf 13393), (2, leaf 13394), (34, leaf 13395), (98, leaf 13396), (226, leaf 13397), (482, branch [(0, leaf 7411), (2, leaf 7412)]), (483, branch [(0, leaf 7411), (2, leaf 7412)]), (486, leaf 13398), (490, leaf 13399), (498, branch [(0, leaf 7411), (2, leaf 7413)]), (499, branch [(0, leaf 7411), (2, leaf 7413)])]), (227, branch [(0, leaf 13400), (1, leaf 13401), (2, leaf 13402), (3, leaf 13403), (32, leaf 13404), (33, leaf 13405), (34, leaf 13406), (35, leaf 13407), (67, leaf 13408), (96, leaf 13409), (97, leaf 13410), (98, leaf 13411), (99, leaf 13412), (163, leaf 13413), (195, leaf 13414), (224, leaf 13415), (225, leaf 13416), (226, leaf 13417), (227, leaf 13418), (355, leaf 13419), (419, leaf 13420), (451, leaf 13421), (480, leaf 13422), (481, branch [(0, leaf 7414), (1, leaf 7415), (33, leaf 7416)]), (482, branch [(0, leaf 7417), (2, leaf 7418)]), (483, branch [(0, leaf 7419), (1, leaf 7420), (2, leaf 7418), (32, leaf 7421), (33, leaf 7422)]), (485, leaf 13423), (489, leaf 13424), (497, branch [(0, leaf 7414), (1, leaf 7423)]), (498, branch [(0, leaf 7417), (2, leaf 7424)]), (499, branch [(0, leaf 7419), (1, leaf 7423), (2, leaf 7424), (32, leaf 7421)])]), (229, branch [(0, leaf 13425), (1, leaf 13387), (33, leaf 13426)]), (230, branch [(0, leaf 13427), (2, leaf 13428)]), (231, branch [(0, leaf 13400), (1, leaf 13429), (2, leaf 13430), (32, leaf 13431), (33, leaf 13432)]), (233, branch [(0, leaf 13386), (1, leaf 13387), (33, leaf 13433)]), (234, branch [(0, leaf 13393), (2, leaf 13434)]), (235, branch [(0, leaf 13400), (1, leaf 13435), (2, leaf 13436), (32, leaf 13437), (33, leaf 13438)]), (237, branch [(0, leaf 13439), (1, leaf 13387), (33, leaf 13426)]), (238, branch [(0, leaf 13440), (2, leaf 13428)]), (239, branch [(0, leaf 13441), (1, leaf 13442), (33, leaf 13443)]), (241, branch [(0, leaf 13386), (1, leaf 13387), (33, leaf 13388), (97, leaf 13389), (225, leaf 13390), (481, branch [(0, leaf 7407), (1, leaf 7425)]), (483, branch [(0, leaf 7407), (1, leaf 7426)]), (485, leaf 13444), (489, leaf 13445), (497, branch [(0, leaf 7407), (1, leaf 7403)]), (499, branch [(0, leaf 7407), (1, leaf 7426)])]), (242, branch [(0, leaf 13393), (2, leaf 13394), (34, leaf 13395), (98, leaf 13396), (226, leaf 13397), (482, branch [(0, leaf 7411), (2, leaf 7427)]), (483, branch [(0, leaf 7411), (2, leaf 7428)]), (486, leaf 13398), (490, leaf 13399), (498, branch [(0, leaf 7411), (2, leaf 7413)]), (499, branch [(0, leaf 7411), (2, leaf 7428)])]), (243, branch [(0, leaf 13400), (1, leaf 13401), (2, leaf 13402), (3, leaf 13403), (32, leaf 13404), (33, leaf 13405), (34, leaf 13406), (35, leaf 13407), (67, leaf 13408), (96, leaf 13409), (97, leaf 13410), (98, leaf 13411), (99, leaf 13412), (163, leaf 13413), (195, leaf 13414), (224, leaf 13415), (225, leaf 13416), (226, leaf 13417), (227, leaf 13418), (355, leaf 13419), (419, leaf 13420), (451, leaf 13421), (480, leaf 13422), (481, branch [(0, leaf 7414), (1, leaf 7429)]), (482, branch [(0, leaf 7417), (2, leaf 7430)]), (483, branch [(0, leaf 7419), (1, leaf 7431), (2, leaf 7432), (32, leaf 7421)]), (485, leaf 13423), (489, leaf 13424), (497, branch [(0, leaf 7414), (1, leaf 7423)]), (498, branch [(0, leaf 7417), (2, leaf 7424)]), (499, branch [(0, leaf 7419), (1, leaf 7431), (2, leaf 7432), (32, leaf 7421)])]), (245, branch [(0, leaf 13425), (1, leaf 13387), (33, leaf 13426)]), (246, branch [(0, leaf 13427), (2, leaf 13428)]), (247, branch [(0, leaf 13400), (1, leaf 13429), (2, leaf 13430), (32, leaf 13431), (33, leaf 13432)]), (249, branch [(0, leaf 13386), (1, leaf 13387), (33, leaf 13433)]), (250, branch [(0, leaf 13393), (2, leaf 13434)]), (251, branch [(0, leaf 13400), (1, leaf 13435), (2, leaf 13436), (32, leaf 13437), (33, leaf 13438)]), (253, branch [(0, leaf 13439), (1, leaf 13387), (33, leaf 13426)]), (254, branch [(0, leaf 13440), (2, leaf 13428)]), (255, branch [(0, leaf 13441), (1, leaf 13442), (33, leaf 13446), (34, leaf 13447), (35, leaf 13448), (39, leaf 13449)])],
  branch [(0, leaf 9473), (1, leaf 9474), (2, leaf 9475), (3, leaf 9476), (6, leaf 9477), (7, leaf 9478), (14, leaf 9479), (15, leaf 9480), (31, leaf 9481), (33, leaf 9482), (35, leaf 9483), (39, leaf 9484), (63, leaf 9485), (97, leaf 9486), (99, leaf 9487), (103, leaf 9488), (127, leaf 9454), (225, branch [(0, leaf 13450), (1, leaf 13451), (33, leaf 13452), (97, leaf 13453), (225, leaf 13454), (481, leaf 13455)]), (227, branch [(0, leaf 13456), (1, leaf 13457), (33, leaf 13458)]), (229, branch [(0, leaf 13450), (1, leaf 13451), (33, leaf 13459)]), (231, branch [(0, leaf 13460), (1, leaf 13461), (33, leaf 13462)]), (241, branch [(0, leaf 13450), (1, leaf 13463)]), (243, branch [(0, leaf 13456), (1, leaf 13464)]), (245, branch [(0, leaf 13450), (1, leaf 13463)]), (247, branch [(0, leaf 13460), (1, leaf 13465)]), (249, leaf 9489), (251, leaf 9490), (255, leaf 9456)],
  branch [(0, leaf 9491), (1, leaf 9492), (2, leaf 9493), (3, leaf 9494), (6, leaf 9495), (7, leaf 9496), (14, leaf 9497), (15, leaf 9498), (33, leaf 9499), (35, leaf 9500), (39, leaf 9501), (47, leaf 9502), (97, leaf 9503), (99, leaf 9504), (103, leaf 9505), (111, leaf 9506), (225, branch [(0, leaf 13466), (1, leaf 13467), (33, leaf 13468), (97, leaf 13469), (225, leaf 13470), (481, branch [(0, leaf 7433), (1, leaf 7434)]), (483, branch [(0, leaf 7433), (1, leaf 7435)]), (485, leaf 13471), (489, leaf 13472), (497, branch [(0, leaf 7433), (1, leaf 7436)]), (499, branch [(0, leaf 7433), (1, leaf 7435)])]), (227, branch [(0, leaf 13473), (1, leaf 13474), (33, leaf 13475), (97, leaf 13476), (225, leaf 13477), (481, branch [(0, leaf 7437), (1, leaf 7438)]), (483, branch [(0, leaf 7437), (1, leaf 7439)]), (485, leaf 13478), (489, leaf 13479), (497, branch [(0, leaf 7437), (1, leaf 7440)]), (499, branch [(0, leaf 7437), (1, leaf 7439)])]), (229, branch [(0, leaf 13466), (1, leaf 13480)]), (231, branch [(0, leaf 13481), (1, leaf 13482)]), (233, branch [(0, leaf 13466), (1, leaf 13483)]), (235, branch [(0, leaf 13473), (1, leaf 13484)]), (237, branch [(0, leaf 13466), (1, leaf 13480)]), (239, branch [(0, leaf 13485), (1, leaf 13486)]), (241, branch [(0, leaf 13466), (1, leaf 13467), (33, leaf 13468), (97, leaf 13469), (225, leaf 13470), (481, branch [(0, leaf 7433), (1, leaf 7441)]), (483, branch [(0, leaf 7433), (1, leaf 7442)]), (485, leaf 13471), (489, leaf 13472), (497, branch [(0, leaf 7433), (1, leaf 7436)]), (499, branch [(0, leaf 7433), (1, leaf 7442)])]), (243, branch [(0, leaf 13473), (1, leaf 13474), (33, leaf 13475), (97, leaf 13476), (225, leaf 13477), (481, branch [(0, leaf 7437), (1, leaf 7438)]), (483, branch [(0, leaf 7437), (1, leaf 7443)]), (485, leaf 13478), (489, leaf 13479), (497, branch [(0, leaf 7437), (1, leaf 7440)]), (499, branch [(0, leaf 7437), (1, leaf 7443)])]), (245, branch [(0, leaf 13466), (1, leaf 13480)]), (247, branch [(0, leaf 13481), (1, leaf 13482)]), (249, branch [(0, leaf 13466), (1, leaf 13483)]), (251, branch [(0, leaf 13473), (1, leaf 13484)]), (253, branch [(0, leaf 13466), (1, leaf 13480)]), (255, branch [(0, leaf 13485), (1, leaf 13487), (3, leaf 13488)])],
  branch [(0, leaf 9507), (1, leaf 9508), (2, leaf 9509), (3, leaf 9510), (5, leaf 9511), (7, leaf 9512), (13, leaf 9513), (15, leaf 9514), (34, leaf 9515), (35, leaf 9516), (39, leaf 9517), (47, leaf 9518), (98, leaf 9519), (99, leaf 9520), (103, leaf 9521), (111, leaf 9522), (226, branch [(0, leaf 13489), (2, leaf 13490), (34, leaf 13491), (98, leaf 13492), (226, leaf 13493), (482, branch [(0, leaf 7444), (2, leaf 7445)]), (483, branch [(0, leaf 7444), (2, leaf 7446)]), (486, leaf 13494), (490, leaf 13495), (498, branch [(0, leaf 7444), (2, leaf 7447)]), (499, branch [(0, leaf 7444), (2, leaf 7446)])]), (227, branch [(0, leaf 13496), (2, leaf 13497), (34, leaf 13498), (98, leaf 13499), (226, leaf 13500), (482, branch [(0, leaf 7448), (2, leaf 7449)]), (483, branch [(0, leaf 7448), (2, leaf 7450)]), (486, leaf 13501), (490, leaf 13502), (498, branch [(0, leaf 7448), (2, leaf 7451)]), (499, branch [(0, leaf 7448), (2, leaf 7450)])]), (230, branch [(0, leaf 13489), (2, leaf 13503)]), (231, branch [(0, leaf 13504), (2, leaf 13505)]), (234, branch [(0, leaf 13489), (2, leaf 13506)]), (235, branch [(0, leaf 13496), (2, leaf 13507)]), (238, branch [(0, leaf 13489), (2, leaf 13503)]), (239, branch [(0, leaf 13508), (2, leaf 13509)]), (242, branch [(0, leaf 13489), (2, leaf 13490), (34, leaf 13491), (98, leaf 13492), (226, leaf 13493), (482, branch [(0, leaf 7444), (2, leaf 7452)]), (483, branch [(0, leaf 7444), (2, leaf 7453)]), (486, leaf 13494), (490, leaf 13495), (498, branch [(0, leaf 7444), (2, leaf 7447)]), (499, branch [(0, leaf 7444), (2, leaf 7453)])]), (243, branch [(0, leaf 13496), (2, leaf 13497), (34, leaf 13498), (98, leaf 13499), (226, leaf 13500), (482, branch [(0, leaf 7448), (2, leaf 7454)]), (483, branch [(0, leaf 7448), (2, leaf 7455)]), (486, leaf 13501), (490, leaf 13502), (498, branch [(0, leaf 7448), (2, leaf 7451)]), (499, branch [(0, leaf 7448), (2, leaf 7455)])]), (246, branch [(0, leaf 13489), (2, leaf 13503)]), (247, branch [(0, leaf 13504), (2, leaf 13505)]), (250, branch [(0, leaf 13489), (2, leaf 13506)]), (251, branch [(0, leaf 13496), (2, leaf 13507)]), (254, branch [(0, leaf 13489), (2, leaf 13503)]), (255, branch [(0, leaf 13508), (2, leaf 13510), (3, leaf 13488)])],
  branch [(0, leaf 9269), (1, leaf 9523), (2, leaf 9432), (3, leaf 9433), (5, leaf 9524), (7, leaf 9525), (15, leaf 9526), (31, leaf 9527), (63, leaf 9528), (127, leaf 9439), (255, leaf 9440)],
  branch [(0, leaf 9529), (1, leaf 9530), (2, leaf 9531), (3, leaf 9532), (5, leaf 9533), (7, leaf 9534), (15, leaf 9535), (31, leaf 9536), (63, leaf 9537), (127, leaf 9439), (255, leaf 9440)],
  branch [(0, leaf 9538), (1, leaf 9539), (2, leaf 9540), (3, leaf 9541), (5, leaf 9542), (6, leaf 9543), (7, leaf 9284), (13, leaf 9286), (14, leaf 9447), (15, leaf 9544), (31, leaf 9545), (35, leaf 9546), (39, leaf 9289), (63, leaf 9547), (99, leaf 9548), (103, leaf 9291), (127, leaf 9454), (227, leaf 9549), (231, leaf 9550), (255, leaf 9456)],
  branch [(0, leaf 9551), (1, leaf 9552), (2, leaf 9553), (3, leaf 9532), (5, leaf 9533), (7, leaf 9554), (15, leaf 9555), (31, leaf 9556), (63, leaf 9557), (127, leaf 9439), (255, leaf 9440)],
  branch [(0, leaf 9296), (1, leaf 9558), (2, leaf 9531), (3, leaf 9532), (5, leaf 9434), (7, leaf 9435), (15, leaf 9436), (31, leaf 9437), (63, leaf 9438), (127, leaf 9439), (255, leaf 9440)],
  branch [(0, leaf 9559), (1, leaf 9560), (2, leaf 9561), (3, leaf 9562), (32, leaf 9563), (33, leaf 9564), (34, leaf 9565), (35, leaf 9361), (67, leaf 9566), (96, leaf 9567), (97, leaf 9568), (98, leaf 9569), (99, leaf 9570), (163, leaf 9571), (195, leaf 9572), (224, leaf 9573), (225, branch [(0, leaf 13511), (1, leaf 13512), (33, leaf 13513), (97, leaf 13514), (225, leaf 13515), (481, leaf 13516)]), (226, branch [(0, leaf 13517), (2, leaf 13518)]), (227, branch [(0, leaf 13519), (1, leaf 13520), (2, leaf 13521), (32, leaf 13522), (33, leaf 13523)]), (229, branch [(0, leaf 13524), (1, leaf 13512), (33, leaf 13525)]), (230, branch [(0, leaf 13526), (2, leaf 13527)]), (231, branch [(0, leaf 13519), (1, leaf 13520), (2, leaf 13528), (32, leaf 13522), (33, leaf 13529)]), (233, leaf 9574), (234, leaf 9575), (235, leaf 9576), (239, leaf 9544), (241, branch [(0, leaf 13511), (1, leaf 13530)]), (242, branch [(0, leaf 13517), (2, leaf 13531)]), (243, branch [(0, leaf 13519), (1, leaf 13532), (2, leaf 13533), (32, leaf 13522)]), (245, branch [(0, leaf 13524), (1, leaf 13530)]), (246, branch [(0, leaf 13526), (2, leaf 13527)]), (247, branch [(0, leaf 13519), (1, leaf 13534), (2, leaf 13528), (32, leaf 13522)]), (255, leaf 9456)],
  branch [(0, leaf 9577), (1, leaf 9578), (2, leaf 9553), (3, leaf 9579), (33, leaf 9580), (35, leaf 9581), (97, leaf 9486), (99, leaf 9582), (225, branch [(0, leaf 13535), (1, leaf 13536), (33, leaf 13537), (97, leaf 13453), (225, leaf 13454), (481, leaf 13455)]), (227, branch [(0, leaf 13538), (1, leaf 13539), (33, leaf 13458)]), (229, leaf 9583), (231, leaf 9554), (233, leaf 9489), (235, leaf 9490), (239, leaf 9555), (241, branch [(0, leaf 13535), (1, leaf 13463)]), (243, branch [(0, leaf 13538), (1, leaf 13464)]), (255, leaf 9440)],
  branch [(0, leaf 9584), (1, leaf 9585), (2, leaf 9586), (3, leaf 9587), (5, leaf 9434), (34, leaf 9588), (35, leaf 9589), (98, leaf 9519), (99, leaf 9582), (226, branch [(0, leaf 13540), (2, leaf 13541)]), (227, branch [(0, leaf 13542), (2, leaf 13543)]), (230, leaf 9590), (231, leaf 9435), (234, leaf 9591), (235, leaf 9592), (239, leaf 9436), (242, branch [(0, leaf 13540), (2, leaf 13544)]), (243, branch [(0, leaf 13542), (2, leaf 13545)]), (255, leaf 9440)],
  branch [(0, leaf 9457), (1, leaf 9593), (2, leaf 9459), (3, leaf 9594), (32, leaf 9461), (33, leaf 9595), (34, leaf 9463), (35, leaf 9464), (67, leaf 9465), (96, leaf 9466), (97, leaf 9467), (98, leaf 9468), (99, leaf 9596), (163, leaf 9597), (195, leaf 9598), (224, leaf 9599), (225, branch [(0, leaf 13386), (1, leaf 13546), (33, leaf 13547), (97, leaf 13389), (225, leaf 13390), (481, branch [(0, leaf 7407), (1, leaf 7456)]), (483, branch [(0, leaf 7407), (1, leaf 7457)]), (485, leaf 13548), (489, leaf 13549), (497, branch [(0, leaf 7407), (1, leaf 7403)]), (499, branch [(0, leaf 7407), (1, leaf 7457)])]), (226, branch [(0, leaf 13393), (2, leaf 13394), (34, leaf 13395), (98, leaf 13396), (226, leaf 13397), (482, branch [(0, leaf 7411), (2, leaf 7458)]), (483, branch [(0, leaf 7411), (2, leaf 7459)]), (486, leaf 13550), (490, leaf 13551), (498, branch [(0, leaf 7411), (2, leaf 7413)]), (499, branch [(0, leaf 7411), (2, leaf 7459)])]), (227, branch [(0, leaf 13400), (1, leaf 13552), (2, leaf 13402), (3, leaf 13553), (32, leaf 13404), (33, leaf 13554), (34, leaf 13406), (35, leaf 13407), (67, leaf 13408), (96, leaf 13409), (97, leaf 13410), (98, leaf 13411), (99, leaf 13412), (163, leaf 13413), (195, leaf 13414), (224, leaf 13415), (225, leaf 13416), (226, leaf 13417), (227, leaf 13555), (355, leaf 13556), (419, leaf 13557), (451, leaf 13558), (480, leaf 13559), (481, branch [(0, leaf 7414), (1, leaf 7460)]), (482, branch [(0, leaf 7417), (2, leaf 7461)]), (483, branch [(0, leaf 7419), (1, leaf 7462), (2, leaf 7463), (32, leaf 7464)]), (485, leaf 13560), (489, leaf 13561), (497, branch [(0, leaf 7414), (1, leaf 7423)]), (498, branch [(0, leaf 7417), (2, leaf 7424)]), (499, branch [(0, leaf 7419), (1, leaf 7462), (2, leaf 7463), (32, leaf 7464)])]), (229, branch [(0, leaf 13425), (1, leaf 13562)]), (230, branch [(0, leaf 13427), (2, leaf 13563)]), (231, branch [(0, leaf 13400), (1, leaf 13564), (2, leaf 13565), (32, leaf 13431)]), (233, branch [(0, leaf 13386), (1, leaf 13566)]), (234, branch [(0, leaf 13393), (2, leaf 13567)]), (235, branch [(0, leaf 13400), (1, leaf 13568), (2, leaf 13569), (32, leaf 13437)]), (237, branch [(0, leaf 13439), (1, leaf 13562)]), (238, branch [(0, leaf 13440), (2, leaf 13563)]), (239, branch [(0, leaf 13441), (1, leaf 13570), (2, leaf 13571)]), (241, branch [(0, leaf 13386), (1, leaf 13546), (33, leaf 13547), (97, leaf 13389), (225, leaf 13390), (481, branch [(0, leaf 7407), (1, leaf 7425)]), (483, branch [(0, leaf 7407), (1, leaf 7426)]), (485, leaf 13548), (489, leaf 13549), (497, branch [(0, leaf 7407), (1, leaf 7403)]), (499, branch [(0, leaf 7407), (1, leaf 7426)])]), (242, branch [(0, leaf 13393), (2, leaf 13394), (34, leaf 13395), (98, leaf 13396), (226, leaf 13397), (482, branch [(0, leaf 7411), (2, leaf 7427)]), (483, branch [(0, leaf 7411), (2, leaf 7428)]), (486, leaf 13550), (490, leaf 13551), (498, branch [(0, leaf 7411), (2, leaf 7413)]), (499, branch [(0, leaf 7411), (2, leaf 7428)])]), (243, branch [(0, leaf 13400), (1, leaf 13552), (2, leaf 13402), (3, leaf 13553), (32, leaf 13404), (33, leaf 13554), (34, leaf 13406), (35, leaf 13407), (67, leaf 13408), (96, leaf 13409), (97, leaf 13410), (98, leaf 13411), (99, leaf 13412), (163, leaf 13413), (195, leaf 13414), (224, leaf 13415), (225, leaf 13416), (226, leaf 13417), (227, leaf 13555), (355, leaf 13556), (419, leaf 13557), (451, leaf 13558), (480, leaf 13559), (481, branch [(0, leaf 7414), (1, leaf 7429)]), (482, branch [(0, leaf 7417), (2, leaf 7430)]), (483, branch [(0, leaf 7419), (1, leaf 7431), (2, leaf 7432), (32, leaf 7464)]), (485, leaf 13560), (489, leaf 13561), (497, branch [(0, leaf 7414), (1, leaf 7423)]), (498, branch [(0, leaf 7417), (2, leaf 7424)]), (499, branch [(0, leaf 7419), (1, leaf 7431), (2, leaf 7432), (32, leaf 7464)])]), (245, branch [(0, leaf 13425), (1, leaf 13562)]), (246, branch [(0, leaf 13427), (2, leaf 13563)]), (247, branch [(0, leaf 13400), (1, leaf 13564), (2, leaf 13565), (32, leaf 13431)]), (249, branch [(0, leaf 13386), (1, leaf 13566)]), (250, branch [(0, leaf 13393), (2, leaf 13567)]), (251, branch [(0, leaf 13400), (1, leaf 13568), (2, leaf 13569), (32, leaf 13437)]), (253, branch [(0, leaf 13439), (1, leaf 13562)]), (254, branch [(0, leaf 13440), (2, leaf 13563)]), (255, branch [(0, leaf 13441), (1, leaf 13572), (2, leaf 13573), (3, leaf 13488)])],
  branch [(0, leaf 9473), (1, leaf 9474), (2, leaf 9475), (3, leaf 9476), (6, leaf 9477), (7, leaf 9478), (14, leaf 9479), (15, leaf 9480), (31, leaf 9481), (33, leaf 9482), (35, leaf 9483), (39, leaf 9484), (63, leaf 9485), (97, leaf 9486), (99, leaf 9487), (103, leaf 9488), (127, leaf 9454), (225, branch [(0, leaf 13450), (1, leaf 13451), (33, leaf 13452), (97, leaf 13453), (225, leaf 13454), (481, leaf 13455)]), (227, branch [(0, leaf 13456), (1, leaf 13457), (33, leaf 13458)]), (229, branch [(0, leaf 13450), (1, leaf 13480)]), (231, branch [(0, leaf 13460), (1, leaf 13482)]), (241, branch [(0, leaf 13450), (1, leaf 13463)]), (243, branch [(0, leaf 13456), (1, leaf 13464)]), (245, branch [(0, leaf 13450), (1, leaf 13480)]), (247, branch [(0, leaf 13460), (1, leaf 13482)]), (249, leaf 9489), (251, leaf 9490), (255, leaf 9456)],
  branch [(0, leaf 9600), (1, leaf 9441), (2, leaf 9601), (3, leaf 9602), (5, leaf 9444), (7, leaf 9603), (13, leaf 9244), (15, leaf 9448), (31, leaf 9450), (34, leaf 9604), (35, leaf 9605), (39, leaf 9606), (63, leaf 9452), (98, leaf 9519), (99, leaf 9520), (103, leaf 9521), (127, leaf 9454), (226, branch [(0, leaf 13574), (2, leaf 13541)]), (227, branch [(0, leaf 13575), (2, leaf 13543)]), (230, branch [(0, leaf 13574), (2, leaf 13503)]), (231, branch [(0, leaf 13576), (2, leaf 13505)]), (242, branch [(0, leaf 13574), (2, leaf 13544)]), (243, branch [(0, leaf 13575), (2, leaf 13545)]), (246, branch [(0, leaf 13574), (2, leaf 13503)]), (247, branch [(0, leaf 13576), (2, leaf 13505)]), (250, leaf 9591), (251, leaf 9592), (255, leaf 9456)],
  branch [(0, leaf 9607), (1, leaf 9608), (2, leaf 9553), (3, leaf 9609), (5, leaf 9434), (7, leaf 9435), (15, leaf 9436), (31, leaf 9437), (63, leaf 9438), (127, leaf 9439), (255, leaf 9440)],
  branch [(0, leaf 9347), (1, leaf 9610), (3, leaf 9532), (7, leaf 9611), (15, leaf 9612), (31, leaf 9613), (63, leaf 9614), (127, leaf 9439), (128, leaf 9349), (129, leaf 9615), (255, leaf 9440)],
  branch [(0, leaf 9616), (1, leaf 9617), (33, leaf 9618), (97, leaf 9619), (98, leaf 9620), (99, leaf 9582), (128, leaf 9621), (129, leaf 9622), (225, branch [(0, leaf 13577), (1, leaf 13578), (33, leaf 13579), (97, leaf 13580), (225, leaf 13581), (481, leaf 13582)]), (226, branch [(0, leaf 13583), (2, leaf 13584)]), (227, branch [(0, leaf 13585), (1, leaf 13586), (33, leaf 13587)]), (229, leaf 9623), (230, leaf 9624), (231, leaf 9534), (233, leaf 9625), (234, leaf 9626), (235, leaf 9627), (239, leaf 9535), (241, branch [(0, leaf 13577), (1, leaf 13588)]), (242, branch [(0, leaf 13583), (2, leaf 13589)]), (243, branch [(0, leaf 13585), (1, leaf 13590), (2, leaf 13591)]), (255, leaf 9440)],
  branch [(0, leaf 9567), (1, leaf 9566), (33, leaf 9361), (97, leaf 9568), (98, leaf 9569), (99, leaf 9570), (128, leaf 9573), (129, leaf 9572), (161, leaf 9571), (225, branch [(0, leaf 13511), (1, leaf 13592), (33, leaf 13593), (97, leaf 13514), (225, leaf 13515), (481, leaf 13516)]), (226, branch [(0, leaf 13517), (2, leaf 13518)]), (227, branch [(0, leaf 13594), (1, leaf 13520), (2, leaf 13521), (32, leaf 13522), (33, leaf 13523)]), (229, branch [(0, leaf 13524), (1, leaf 13595)]), (230, branch [(0, leaf 13526), (2, leaf 13596)]), (231, branch [(0, leaf 13597), (1, leaf 13598), (2, leaf 13599), (32, leaf 13522)]), (233, leaf 9574), (234, leaf 9575), (235, leaf 9576), (239, leaf 9544), (241, branch [(0, leaf 13511), (1, leaf 13530)]), (242, branch [(0, leaf 13517), (2, leaf 13531)]), (243, branch [(0, leaf 13594), (1, leaf 13532), (2, leaf 13533), (32, leaf 13522)]), (245, branch [(0, leaf 13524), (1, leaf 13595)]), (246, branch [(0, leaf 13526), (2, leaf 13596)]), (247, branch [(0, leaf 13597), (1, leaf 13598), (2, leaf 13599), (32, leaf 13522)]), (255, leaf 9456)],
  branch [(0, leaf 9628), (1, leaf 9629), (33, leaf 9630), (97, leaf 9486), (99, leaf 9582), (128, leaf 9631), (129, leaf 9632), (225, branch [(0, leaf 13600), (1, leaf 13601), (33, leaf 13602), (97, leaf 13453), (225, leaf 13454), (481, leaf 13455)]), (227, branch [(0, leaf 13538), (1, leaf 13539), (33, leaf 13458)]), (229, leaf 9583), (231, leaf 9554), (233, leaf 9489), (235, leaf 9490), (239, leaf 9555), (241, branch [(0, leaf 13603), (1, leaf 13463)]), (243, branch [(0, leaf 13538), (1, leaf 13464)]), (255, leaf 9440)],
  branch [(0, leaf 9633), (2, leaf 9587), (34, leaf 9589), (98, leaf 9519), (99, leaf 9582), (128, leaf 9634), (226, branch [(0, leaf 13542), (2, leaf 13541)]), (227, branch [(0, leaf 13542), (2, leaf 13543)]), (230, leaf 9590), (231, leaf 9435), (234, leaf 9591), (235, leaf 9592), (239, leaf 9436), (242, branch [(0, leaf 13542), (2, leaf 13544)]), (243, branch [(0, leaf 13542), (2, leaf 13545)]), (255, leaf 9440)],
  branch [(0, leaf 9570), (128, branch [(0, leaf 13604), (1, leaf 13605), (2, leaf 13606), (3, leaf 13607), (5, leaf 13608), (7, leaf 13609), (15, leaf 13610), (31, leaf 13611), (63, leaf 13612), (127, leaf 13613), (255, leaf 13614), (511, leaf 13615)]), (129, branch [(0, leaf 13616), (1, leaf 13617), (2, leaf 13606), (3, leaf 13618), (5, leaf 13619), (7, leaf 13620), (15, leaf 13621), (31, leaf 13622), (63, leaf 13623), (127, leaf 13613), (255, leaf 13614), (511, leaf 13615)]), (130, branch [(0, leaf 13624), (1, leaf 13583), (3, leaf 13625), (7, leaf 13609), (15, leaf 13626)]), (131, branch [(0, leaf 13624), (1, leaf 13627), (3, leaf 13625), (7, leaf 13628), (15, leaf 13626)]), (132, leaf 9440), (136, leaf 9456), (144, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 13630), (7, leaf 13631), (15, leaf 13632), (31, leaf 13633), (63, leaf 13634), (127, leaf 13635), (255, leaf 13636), (511, leaf 13637)]), (145, branch [(0, leaf 13328), (1, leaf 13638), (3, leaf 13639), (7, leaf 13640), (15, leaf 13641), (31, leaf 13642), (63, leaf 13643), (127, leaf 13635), (255, leaf 13636), (511, leaf 13637)]), (146, branch [(0, leaf 13624), (1, leaf 13629), (3, leaf 13630), (7, leaf 13644)]), (147, branch [(0, leaf 13624), (1, leaf 13645), (3, leaf 13646), (7, leaf 13644)]), (160, branch [(0, leaf 13334), (1, leaf 13335), (3, leaf 13647), (7, leaf 13648)]), (161, branch [(0, leaf 13334), (1, leaf 13649), (3, leaf 13650), (7, leaf 13648)]), (162, branch [(0, leaf 13651), (1, leaf 13583), (3, leaf 13652), (7, leaf 13648)]), (163, branch [(0, leaf 13651), (1, leaf 13653), (3, leaf 13652), (7, leaf 13648)]), (176, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 13654)]), (177, branch [(0, leaf 13328), (1, leaf 13638), (3, leaf 13654)]), (178, branch [(0, leaf 13651), (1, leaf 13629), (3, leaf 13654)]), (179, branch [(0, leaf 13651), (1, leaf 13645), (3, leaf 13654)]), (192, branch [(0, leaf 13346), (1, leaf 13347), (3, leaf 13655), (7, leaf 13656)]), (193, branch [(0, leaf 13346), (1, leaf 13657), (3, leaf 13658), (7, leaf 13656)]), (194, branch [(0, leaf 13624), (1, leaf 13583), (3, leaf 13625), (7, leaf 13656)]), (195, branch [(0, leaf 13624), (1, leaf 13627), (3, leaf 13625), (7, leaf 13656)]), (208, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 13659)]), (209, branch [(0, leaf 13328), (1, leaf 13638), (3, leaf 13659)]), (210, branch [(0, leaf 13624), (1, leaf 13629), (3, leaf 13659)]), (211, branch [(0, leaf 13624), (1, leaf 13645), (3, leaf 13659)]), (224, branch [(0, leaf 13334), (1, leaf 13335), (3, leaf 13660), (7, leaf 13661)]), (225, branch [(0, leaf 13334), (1, leaf 13662), (33, leaf 13663), (97, leaf 13664), (225, leaf 13665), (481, leaf 13666), (483, leaf 13667), (487, leaf 13661)]), (226, branch [(0, leaf 13583), (2, leaf 13668), (3, leaf 13660), (7, leaf 13661)]), (227, branch [(0, leaf 13669), (1, leaf 13670), (33, leaf 13671), (34, leaf 13672), (35, leaf 13673), (39, leaf 13661)]), (240, branch [(0, leaf 13328), (1, leaf 13629), (3, leaf 13654)]), (241, branch [(0, leaf 13328), (1, leaf 13638), (3, leaf 13654)]), (242, branch [(0, leaf 13583), (2, leaf 13674), (3, leaf 13654)]), (243, branch [(0, leaf 13669), (1, leaf 13645), (2, leaf 13675), (3, leaf 13654)])],
  branch [(0, leaf 9635), (1, leaf 9636), (2, leaf 9637), (3, leaf 9638), (7, leaf 9639), (15, leaf 9640), (31, leaf 9641), (63, leaf 9642), (127, leaf 9643), (255, leaf 9644)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 1408) (leaf 0))

private theorem checked1408_1412 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1412) :
    checkRoot i = true :=
  checkBlock_sound (start := 1408) (count := 4) (by decide +kernel) i hl hh
private theorem checked1412_1416 (i : Nat) (hl : 1412 ≤ i) (hh : i < 1416) :
    checkRoot i = true :=
  checkBlock_sound (start := 1412) (count := 4) (by decide +kernel) i hl hh
private theorem checked1408_1416 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1416) :
    checkRoot i = true :=
  replay_split checked1408_1412 checked1412_1416 i hl hh
private theorem checked1416_1420 (i : Nat) (hl : 1416 ≤ i) (hh : i < 1420) :
    checkRoot i = true :=
  checkBlock_sound (start := 1416) (count := 4) (by decide +kernel) i hl hh
private theorem checked1420_1424 (i : Nat) (hl : 1420 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  checkBlock_sound (start := 1420) (count := 4) (by decide +kernel) i hl hh
private theorem checked1416_1424 (i : Nat) (hl : 1416 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  replay_split checked1416_1420 checked1420_1424 i hl hh
private theorem checked1408_1424 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1424) :
    checkRoot i = true :=
  replay_split checked1408_1416 checked1416_1424 i hl hh
private theorem checked1424_1428 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1428) :
    checkRoot i = true :=
  checkBlock_sound (start := 1424) (count := 4) (by decide +kernel) i hl hh
private theorem checked1428_1432 (i : Nat) (hl : 1428 ≤ i) (hh : i < 1432) :
    checkRoot i = true :=
  checkBlock_sound (start := 1428) (count := 4) (by decide +kernel) i hl hh
private theorem checked1424_1432 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1432) :
    checkRoot i = true :=
  replay_split checked1424_1428 checked1428_1432 i hl hh
private theorem checked1432_1436 (i : Nat) (hl : 1432 ≤ i) (hh : i < 1436) :
    checkRoot i = true :=
  checkBlock_sound (start := 1432) (count := 4) (by decide +kernel) i hl hh
private theorem checked1436_1440 (i : Nat) (hl : 1436 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  checkBlock_sound (start := 1436) (count := 4) (by decide +kernel) i hl hh
private theorem checked1432_1440 (i : Nat) (hl : 1432 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1432_1436 checked1436_1440 i hl hh
private theorem checked1424_1440 (i : Nat) (hl : 1424 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1424_1432 checked1432_1440 i hl hh
private theorem checked1408_1440 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1440) :
    checkRoot i = true :=
  replay_split checked1408_1424 checked1424_1440 i hl hh
private theorem checked1440_1444 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1444) :
    checkRoot i = true :=
  checkBlock_sound (start := 1440) (count := 4) (by decide +kernel) i hl hh
private theorem checked1444_1448 (i : Nat) (hl : 1444 ≤ i) (hh : i < 1448) :
    checkRoot i = true :=
  checkBlock_sound (start := 1444) (count := 4) (by decide +kernel) i hl hh
private theorem checked1440_1448 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1448) :
    checkRoot i = true :=
  replay_split checked1440_1444 checked1444_1448 i hl hh
private theorem checked1448_1452 (i : Nat) (hl : 1448 ≤ i) (hh : i < 1452) :
    checkRoot i = true :=
  checkBlock_sound (start := 1448) (count := 4) (by decide +kernel) i hl hh
private theorem checked1452_1456 (i : Nat) (hl : 1452 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  checkBlock_sound (start := 1452) (count := 4) (by decide +kernel) i hl hh
private theorem checked1448_1456 (i : Nat) (hl : 1448 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  replay_split checked1448_1452 checked1452_1456 i hl hh
private theorem checked1440_1456 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1456) :
    checkRoot i = true :=
  replay_split checked1440_1448 checked1448_1456 i hl hh
private theorem checked1456_1460 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1460) :
    checkRoot i = true :=
  checkBlock_sound (start := 1456) (count := 4) (by decide +kernel) i hl hh
private theorem checked1460_1464 (i : Nat) (hl : 1460 ≤ i) (hh : i < 1464) :
    checkRoot i = true :=
  checkBlock_sound (start := 1460) (count := 4) (by decide +kernel) i hl hh
private theorem checked1456_1464 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1464) :
    checkRoot i = true :=
  replay_split checked1456_1460 checked1460_1464 i hl hh
private theorem checked1464_1468 (i : Nat) (hl : 1464 ≤ i) (hh : i < 1468) :
    checkRoot i = true :=
  checkBlock_sound (start := 1464) (count := 4) (by decide +kernel) i hl hh
private theorem checked1468_1472 (i : Nat) (hl : 1468 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  checkBlock_sound (start := 1468) (count := 4) (by decide +kernel) i hl hh
private theorem checked1464_1472 (i : Nat) (hl : 1464 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1464_1468 checked1468_1472 i hl hh
private theorem checked1456_1472 (i : Nat) (hl : 1456 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1456_1464 checked1464_1472 i hl hh
private theorem checked1440_1472 (i : Nat) (hl : 1440 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1440_1456 checked1456_1472 i hl hh
private theorem checked1408_1472 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1472) :
    checkRoot i = true :=
  replay_split checked1408_1440 checked1440_1472 i hl hh
private theorem checked1472_1476 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1476) :
    checkRoot i = true :=
  checkBlock_sound (start := 1472) (count := 4) (by decide +kernel) i hl hh
private theorem checked1476_1480 (i : Nat) (hl : 1476 ≤ i) (hh : i < 1480) :
    checkRoot i = true :=
  checkBlock_sound (start := 1476) (count := 4) (by decide +kernel) i hl hh
private theorem checked1472_1480 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1480) :
    checkRoot i = true :=
  replay_split checked1472_1476 checked1476_1480 i hl hh
private theorem checked1480_1484 (i : Nat) (hl : 1480 ≤ i) (hh : i < 1484) :
    checkRoot i = true :=
  checkBlock_sound (start := 1480) (count := 4) (by decide +kernel) i hl hh
private theorem checked1484_1488 (i : Nat) (hl : 1484 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  checkBlock_sound (start := 1484) (count := 4) (by decide +kernel) i hl hh
private theorem checked1480_1488 (i : Nat) (hl : 1480 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  replay_split checked1480_1484 checked1484_1488 i hl hh
private theorem checked1472_1488 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1488) :
    checkRoot i = true :=
  replay_split checked1472_1480 checked1480_1488 i hl hh
private theorem checked1488_1492 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1492) :
    checkRoot i = true :=
  checkBlock_sound (start := 1488) (count := 4) (by decide +kernel) i hl hh
private theorem checked1492_1496 (i : Nat) (hl : 1492 ≤ i) (hh : i < 1496) :
    checkRoot i = true :=
  checkBlock_sound (start := 1492) (count := 4) (by decide +kernel) i hl hh
private theorem checked1488_1496 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1496) :
    checkRoot i = true :=
  replay_split checked1488_1492 checked1492_1496 i hl hh
private theorem checked1496_1500 (i : Nat) (hl : 1496 ≤ i) (hh : i < 1500) :
    checkRoot i = true :=
  checkBlock_sound (start := 1496) (count := 4) (by decide +kernel) i hl hh
private theorem checked1500_1504 (i : Nat) (hl : 1500 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  checkBlock_sound (start := 1500) (count := 4) (by decide +kernel) i hl hh
private theorem checked1496_1504 (i : Nat) (hl : 1496 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1496_1500 checked1500_1504 i hl hh
private theorem checked1488_1504 (i : Nat) (hl : 1488 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1488_1496 checked1496_1504 i hl hh
private theorem checked1472_1504 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1504) :
    checkRoot i = true :=
  replay_split checked1472_1488 checked1488_1504 i hl hh
private theorem checked1504_1508 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1508) :
    checkRoot i = true :=
  checkBlock_sound (start := 1504) (count := 4) (by decide +kernel) i hl hh
private theorem checked1508_1512 (i : Nat) (hl : 1508 ≤ i) (hh : i < 1512) :
    checkRoot i = true :=
  checkBlock_sound (start := 1508) (count := 4) (by decide +kernel) i hl hh
private theorem checked1504_1512 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1512) :
    checkRoot i = true :=
  replay_split checked1504_1508 checked1508_1512 i hl hh
private theorem checked1512_1516 (i : Nat) (hl : 1512 ≤ i) (hh : i < 1516) :
    checkRoot i = true :=
  checkBlock_sound (start := 1512) (count := 4) (by decide +kernel) i hl hh
private theorem checked1516_1520 (i : Nat) (hl : 1516 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  checkBlock_sound (start := 1516) (count := 4) (by decide +kernel) i hl hh
private theorem checked1512_1520 (i : Nat) (hl : 1512 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  replay_split checked1512_1516 checked1516_1520 i hl hh
private theorem checked1504_1520 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1520) :
    checkRoot i = true :=
  replay_split checked1504_1512 checked1512_1520 i hl hh
private theorem checked1520_1524 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1524) :
    checkRoot i = true :=
  checkBlock_sound (start := 1520) (count := 4) (by decide +kernel) i hl hh
private theorem checked1524_1528 (i : Nat) (hl : 1524 ≤ i) (hh : i < 1528) :
    checkRoot i = true :=
  checkBlock_sound (start := 1524) (count := 4) (by decide +kernel) i hl hh
private theorem checked1520_1528 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1528) :
    checkRoot i = true :=
  replay_split checked1520_1524 checked1524_1528 i hl hh
private theorem checked1528_1532 (i : Nat) (hl : 1528 ≤ i) (hh : i < 1532) :
    checkRoot i = true :=
  checkBlock_sound (start := 1528) (count := 4) (by decide +kernel) i hl hh
private theorem checked1532_1536 (i : Nat) (hl : 1532 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  checkBlock_sound (start := 1532) (count := 4) (by decide +kernel) i hl hh
private theorem checked1528_1536 (i : Nat) (hl : 1528 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1528_1532 checked1532_1536 i hl hh
private theorem checked1520_1536 (i : Nat) (hl : 1520 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1520_1528 checked1528_1536 i hl hh
private theorem checked1504_1536 (i : Nat) (hl : 1504 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1504_1520 checked1520_1536 i hl hh
private theorem checked1472_1536 (i : Nat) (hl : 1472 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1472_1504 checked1504_1536 i hl hh
private theorem checked1408_1536 (i : Nat) (hl : 1408 ≤ i) (hh : i < 1536) :
    checkRoot i = true :=
  replay_split checked1408_1472 checked1472_1536 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1408 ≤ i)
    (hh : i < 1536) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1408_1536 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1408
