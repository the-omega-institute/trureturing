/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots1536
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 1536. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1536

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 9645), (1, leaf 9646), (2, leaf 9647), (3, leaf 9648), (5, leaf 9649), (6, leaf 9650), (7, leaf 9651), (11, leaf 9652), (13, leaf 9653), (14, leaf 9654), (15, leaf 9655), (23, leaf 9656), (31, leaf 9657), (55, leaf 8927), (63, leaf 9658), (119, leaf 9659), (127, leaf 9660), (247, leaf 9661), (255, leaf 9662)],
  branch [(0, leaf 9663), (1, leaf 9636), (2, leaf 9664), (3, leaf 9638), (7, leaf 9639), (15, leaf 9665), (31, leaf 9666), (63, leaf 9667), (127, leaf 9660), (255, leaf 9662)],
  branch [(0, leaf 9668), (1, leaf 9669), (2, leaf 9670), (3, leaf 9671), (7, leaf 9672), (15, leaf 9673), (31, leaf 9674), (63, leaf 9675), (127, leaf 9643), (255, leaf 9644)],
  branch [(0, leaf 9676), (1, leaf 9677), (2, leaf 9678), (3, leaf 9679), (5, leaf 9680), (6, leaf 9681), (7, leaf 9682), (11, leaf 9683), (13, leaf 9684), (14, leaf 9654), (15, leaf 9685), (23, leaf 9686), (31, leaf 9687), (55, leaf 9042), (63, leaf 9688), (119, leaf 9689), (127, leaf 9690), (247, leaf 9691), (255, leaf 9692)],
  branch [(0, leaf 9693), (1, leaf 9694), (2, leaf 9695), (3, leaf 9696), (7, leaf 9697), (15, leaf 9698), (31, leaf 9699), (63, leaf 9700), (127, leaf 9643), (255, leaf 9644)],
  branch [(0, leaf 9701), (1, leaf 9702), (2, leaf 9695), (33, leaf 9703), (97, leaf 9704), (225, branch [(0, leaf 13676), (1, leaf 13677), (33, leaf 13678), (97, leaf 13679), (225, leaf 13680), (481, leaf 13681)]), (227, leaf 9705), (229, leaf 9706), (231, leaf 9707), (233, leaf 9708), (239, leaf 9709), (241, leaf 9710), (255, leaf 9644)],
  branch [(0, leaf 9711), (1, leaf 9636), (2, leaf 9670), (3, leaf 9638), (7, leaf 9639), (15, leaf 9712), (31, leaf 9713), (63, leaf 9714), (127, leaf 9660), (255, leaf 9662)],
  branch [(0, leaf 9715), (1, leaf 9694), (2, leaf 9637), (3, leaf 9696), (7, leaf 9697), (15, leaf 9716), (31, leaf 9717), (63, leaf 9718), (127, leaf 9690), (255, leaf 9692)],
  branch [(0, leaf 9719), (1, leaf 9677), (2, leaf 9720), (3, leaf 9721), (5, leaf 9680), (6, leaf 9681), (7, leaf 9682), (13, leaf 9684), (14, leaf 9654), (15, leaf 9655), (19, leaf 9722), (23, leaf 9686), (31, leaf 9657), (51, leaf 9723), (55, leaf 9042), (63, leaf 9658), (115, leaf 9724), (119, leaf 9689), (127, leaf 9660), (243, leaf 9725), (247, leaf 9691), (255, leaf 9662)],
  branch [(0, leaf 9726), (1, leaf 9694), (2, leaf 9664), (3, leaf 9696), (7, leaf 9697), (15, leaf 9665), (31, leaf 9666), (63, leaf 9667), (127, leaf 9660), (255, leaf 9662)],
  branch [(0, leaf 9676), (1, leaf 9727), (2, leaf 9678), (3, leaf 9728), (6, leaf 9729), (7, leaf 9730), (15, leaf 9685), (31, leaf 9687), (33, leaf 9731), (35, leaf 9732), (38, leaf 9733), (39, leaf 9734), (63, leaf 9688), (97, leaf 9735), (99, leaf 9736), (102, leaf 9737), (103, leaf 9738), (127, leaf 9690), (225, branch [(0, leaf 13682), (1, leaf 13683), (33, leaf 13684), (97, leaf 13685), (225, leaf 13686), (481, leaf 13687)]), (227, branch [(0, leaf 13688), (1, leaf 13689), (33, leaf 13690)]), (229, branch [(0, leaf 13682), (1, leaf 13683), (33, leaf 13691)]), (230, leaf 9739), (231, branch [(0, leaf 13692), (1, leaf 13693), (33, leaf 13694)]), (241, branch [(0, leaf 13682), (1, leaf 13695)]), (243, branch [(0, leaf 13688), (1, leaf 13696)]), (245, branch [(0, leaf 13682), (1, leaf 13695)]), (247, branch [(0, leaf 13692), (1, leaf 13697), (2, leaf 13698)]), (249, leaf 9740), (251, leaf 9741), (255, leaf 9692)],
  branch [(0, leaf 9742), (1, leaf 9743), (2, leaf 9664), (33, leaf 9744), (97, leaf 9704), (225, branch [(0, leaf 13699), (1, leaf 13700), (33, leaf 13701), (97, leaf 13679), (225, leaf 13680), (481, leaf 13702)]), (227, leaf 9745), (229, leaf 9746), (231, leaf 9747), (233, leaf 9748), (239, leaf 9749), (241, leaf 9750), (255, leaf 9692)],
  branch [(0, leaf 9751), (1, leaf 9694), (3, leaf 9696), (7, leaf 9697), (15, leaf 9752), (31, leaf 9753), (63, leaf 9754), (127, leaf 9660), (128, leaf 9755), (255, leaf 9662)],
  branch [(0, leaf 9756), (1, leaf 9757), (33, leaf 9758), (97, leaf 9704), (128, leaf 9759), (225, branch [(0, leaf 13703), (1, leaf 13704), (33, leaf 13705), (97, leaf 13679), (225, leaf 13680), (481, leaf 13706)]), (227, leaf 9760), (229, leaf 9761), (231, leaf 9762), (233, leaf 9763), (239, leaf 9716), (241, leaf 9764), (255, leaf 9692)],
  branch [(0, leaf 9737), (1, leaf 9765), (33, leaf 9766), (97, leaf 9735), (99, leaf 9736), (103, leaf 9738), (111, leaf 9655), (127, leaf 9660), (128, leaf 9739), (129, leaf 9767), (161, leaf 9768), (225, branch [(0, leaf 13707), (1, leaf 13708), (2, leaf 13698), (33, leaf 13709), (97, leaf 13685), (225, leaf 13686), (481, leaf 13710)]), (227, branch [(0, leaf 13711), (1, leaf 13712), (2, leaf 13698)]), (229, branch [(0, leaf 13707), (1, leaf 13713), (2, leaf 13698)]), (231, branch [(0, leaf 13714), (1, leaf 13715), (2, leaf 13698)]), (241, branch [(0, leaf 13707), (1, leaf 13695), (2, leaf 13698)]), (243, branch [(0, leaf 13711), (1, leaf 13696), (2, leaf 13698)]), (245, branch [(0, leaf 13707), (1, leaf 13695), (2, leaf 13698)]), (247, branch [(0, leaf 13714), (1, leaf 13697), (2, leaf 13698)]), (249, leaf 9769), (251, leaf 9770), (255, leaf 9662)],
  branch [(0, leaf 9771), (128, branch [(0, leaf 13716), (1, leaf 13717), (3, leaf 13718), (7, leaf 13719), (15, leaf 13720), (31, leaf 13721), (63, leaf 13722), (127, leaf 13723), (255, leaf 13724), (511, leaf 13725)]), (129, branch [(0, leaf 13726), (1, leaf 13727), (3, leaf 13728), (7, leaf 13729), (15, leaf 13730)]), (130, branch [(0, leaf 13731), (1, leaf 13732), (3, leaf 13733), (7, leaf 13734)]), (131, branch [(0, leaf 13735), (1, leaf 13727), (3, leaf 13728), (7, leaf 13736)]), (132, branch [(0, leaf 13737), (1, leaf 13738), (3, leaf 13739)]), (133, branch [(0, leaf 13726), (1, leaf 13727), (3, leaf 13740)]), (134, branch [(0, leaf 13741), (1, leaf 13732), (3, leaf 13742)]), (135, branch [(0, leaf 13743), (1, leaf 13727), (3, leaf 13740)]), (136, leaf 9662), (144, branch [(0, leaf 13744), (1, leaf 13745), (3, leaf 13746)]), (145, leaf 9644), (146, branch [(0, leaf 13731), (1, leaf 13747)]), (148, branch [(0, leaf 13737), (1, leaf 13745), (3, leaf 13746)]), (150, branch [(0, leaf 13741), (1, leaf 13747)]), (160, branch [(0, leaf 13748), (1, leaf 13749), (3, leaf 13750), (7, leaf 13751)]), (161, branch [(0, leaf 13726), (1, leaf 13752), (3, leaf 13753), (7, leaf 13754)]), (162, leaf 9772), (164, branch [(0, leaf 13737), (1, leaf 13738), (3, leaf 13755)]), (165, branch [(0, leaf 13726), (1, leaf 13752), (3, leaf 13740)]), (176, branch [(0, leaf 13744), (1, leaf 13745), (3, leaf 13746)]), (180, branch [(0, leaf 13737), (1, leaf 13745), (3, leaf 13746)]), (192, branch [(0, leaf 13756), (1, leaf 13757), (3, leaf 13758), (7, leaf 13759)]), (193, branch [(0, leaf 13726), (1, leaf 13727), (3, leaf 13728), (7, leaf 13760)]), (194, branch [(0, leaf 13731), (1, leaf 13732), (3, leaf 13733), (7, leaf 13761)]), (195, branch [(0, leaf 13735), (1, leaf 13727), (3, leaf 13728), (7, leaf 13736)]), (196, leaf 9773), (208, branch [(0, leaf 13744), (1, leaf 13745), (3, leaf 13746)]), (210, branch [(0, leaf 13731), (1, leaf 13747)]), (224, branch [(0, leaf 13748), (1, leaf 13749), (3, leaf 13762)]), (225, branch [(0, leaf 13726), (1, leaf 13763), (33, leaf 13764), (97, leaf 13679), (225, leaf 13680), (481, leaf 13765), (483, leaf 13762)]), (240, branch [(0, leaf 13744), (1, leaf 13745), (3, leaf 13746)])],
  branch [(0, leaf 9774), (1, leaf 7885), (2, leaf 9775), (3, leaf 9776), (7, leaf 9777), (15, leaf 9778), (31, leaf 9779)],
  branch [(0, leaf 9780), (1, leaf 7885), (2, leaf 9781), (3, leaf 9776), (7, leaf 9782), (15, leaf 9783), (31, leaf 9784)],
  branch [(0, leaf 9785), (1, leaf 7885), (2, leaf 9786), (3, leaf 9776), (7, leaf 9782), (15, leaf 9787)],
  branch [(0, leaf 7901), (1, leaf 7885), (2, leaf 9788), (3, leaf 9776), (7, leaf 9777), (15, leaf 9778), (31, leaf 9779)],
  branch [(0, leaf 9789), (1, leaf 9790), (2, leaf 9775), (3, leaf 9791), (7, leaf 9792), (15, leaf 9793), (31, leaf 9794)],
  branch [(0, leaf 9795), (1, leaf 9796), (2, leaf 9781), (3, leaf 9797), (7, leaf 9798), (15, leaf 9799), (31, leaf 9784)],
  branch [(0, leaf 9800), (1, leaf 9801), (2, leaf 9786), (3, leaf 9802), (7, leaf 9803), (15, leaf 9804), (31, leaf 9805)],
  branch [(0, leaf 9154), (1, leaf 9806), (2, leaf 9788), (3, leaf 9807), (7, leaf 9808), (15, leaf 9809), (31, leaf 9794)],
  branch [(0, leaf 9810), (1, leaf 7885), (2, leaf 9811), (3, leaf 9776), (7, leaf 9812)],
  branch [(0, leaf 9813), (1, leaf 9796), (2, leaf 9781), (3, leaf 9797), (7, leaf 9814), (15, leaf 9815), (31, leaf 9816)],
  branch [(0, leaf 9817), (1, leaf 9801), (2, leaf 9786), (3, leaf 9802), (7, leaf 9803), (15, leaf 9804), (31, leaf 9805)],
  branch [(0, leaf 7876), (1, leaf 9790), (2, leaf 9788), (3, leaf 9807), (7, leaf 9808), (15, leaf 9809), (31, leaf 9794)],
  branch [(0, leaf 9774), (1, leaf 7885), (2, leaf 9775), (3, leaf 9776), (7, leaf 9818), (15, leaf 9819)],
  branch [(0, leaf 9820), (1, leaf 9821), (2, leaf 9786), (3, leaf 9822), (7, leaf 9823), (15, leaf 9824), (31, leaf 9825)],
  branch [(0, leaf 9780), (1, leaf 7885), (2, leaf 9781), (3, leaf 9776), (7, leaf 9782), (15, leaf 9783), (31, leaf 9784)],
  branch [(0, leaf 9826), (1, leaf 9827), (2, leaf 9828), (3, leaf 9829), (7, leaf 9830), (15, leaf 9831), (31, leaf 9805)],
  branch [(0, leaf 7900), (1, leaf 9832), (2, leaf 9788), (3, leaf 9833), (7, leaf 9808), (15, leaf 9809), (31, leaf 9834)],
  branch [(0, leaf 9785), (1, leaf 7885), (2, leaf 9786), (3, leaf 9776), (7, leaf 9782), (15, leaf 9787)],
  branch [(0, leaf 7901), (1, leaf 7885), (2, leaf 9788), (3, leaf 9776), (7, leaf 9818), (15, leaf 9819)],
  branch [(0, leaf 9835), (1, leaf 9806), (3, leaf 9836), (7, leaf 9837), (15, leaf 9838), (31, leaf 9794), (128, leaf 9839)],
  branch [(0, leaf 9840), (1, leaf 9790), (3, leaf 9791), (7, leaf 9792), (15, leaf 9793), (31, leaf 9794), (128, leaf 9841)],
  branch [(0, leaf 9842), (1, leaf 9796), (3, leaf 9797), (7, leaf 9798), (15, leaf 9799), (31, leaf 9784), (128, leaf 9843)],
  branch [(0, leaf 9844), (1, leaf 9801), (3, leaf 9802), (7, leaf 9803), (15, leaf 9804), (31, leaf 9805), (128, leaf 9845)],
  branch [(0, leaf 7934), (1, leaf 9807), (5, leaf 9846), (7, leaf 9808), (15, leaf 9809), (31, leaf 9794), (128, leaf 7936)],
  branch [(0, leaf 9847), (2, leaf 9848), (6, leaf 9849), (7, leaf 9812), (128, leaf 9850)],
  branch [(0, leaf 9851), (128, branch [(0, leaf 12496), (1, leaf 12497), (3, leaf 13766), (7, leaf 13767)]), (129, branch [(0, leaf 12506), (1, leaf 13768), (3, leaf 13769), (7, leaf 13770)]), (130, branch [(0, leaf 13771), (1, leaf 13772), (3, leaf 13773), (7, leaf 13774)]), (131, branch [(0, leaf 13775), (1, leaf 13768), (3, leaf 13776), (7, leaf 13774)]), (132, leaf 9852), (136, leaf 9853), (144, branch [(0, leaf 13777), (1, leaf 13778), (3, leaf 13779)]), (145, leaf 9854), (146, branch [(0, leaf 13771), (1, leaf 13780)]), (160, branch [(0, leaf 13781), (1, leaf 13782), (3, leaf 13783)]), (161, branch [(0, leaf 12506), (1, leaf 13768), (3, leaf 13784)]), (162, leaf 9855), (176, branch [(0, leaf 13777), (1, leaf 13785)]), (192, branch [(0, leaf 12525), (1, leaf 12526), (3, leaf 13786), (7, leaf 13787)]), (193, branch [(0, leaf 12506), (1, leaf 13768), (3, leaf 13769), (7, leaf 13770)]), (194, branch [(0, leaf 13771), (1, leaf 13772), (3, leaf 13773), (7, leaf 13774)]), (195, branch [(0, leaf 13775), (1, leaf 13768), (3, leaf 13776), (7, leaf 13774)]), (208, branch [(0, leaf 13777), (1, leaf 13778), (3, leaf 13779)]), (210, branch [(0, leaf 13771), (1, leaf 13780)]), (224, branch [(0, leaf 13781), (1, leaf 13782), (3, leaf 13788)]), (225, branch [(0, leaf 12506), (1, leaf 13768), (3, leaf 13784)]), (240, branch [(0, leaf 13777), (1, leaf 13785)])],
  branch [(0, leaf 9856), (1, leaf 9857), (2, leaf 9858), (3, leaf 9859), (5, leaf 9860), (6, leaf 9041), (7, leaf 9861), (11, leaf 9008), (13, leaf 9862), (14, leaf 9010), (15, leaf 9863), (23, leaf 9864), (31, leaf 9865), (55, leaf 9013), (63, leaf 9866), (119, leaf 9867), (127, leaf 9868), (247, leaf 9869), (255, leaf 9870)],
  branch [(0, leaf 9871), (1, leaf 9872), (2, leaf 8958), (3, leaf 8936), (7, leaf 9873), (15, leaf 9874)],
  branch [(0, leaf 9875), (1, leaf 9049), (2, leaf 9876), (3, leaf 9046), (7, leaf 9877), (15, leaf 9874)],
  branch [(0, leaf 9037), (1, leaf 8906), (2, leaf 8907), (3, leaf 8908), (7, leaf 9878), (15, leaf 9879), (31, leaf 9880)],
  branch [(0, leaf 9039), (1, leaf 9881), (2, leaf 9040), (3, leaf 9882), (5, leaf 9883), (6, leaf 9041), (7, leaf 9042), (11, leaf 9884), (13, leaf 9885), (14, leaf 8923), (15, leaf 9886), (31, leaf 9887), (63, leaf 9888), (71, leaf 9043), (127, leaf 9868), (199, leaf 9889), (255, leaf 9870)],
  branch [(0, leaf 9045), (1, leaf 9049), (2, leaf 8958), (3, leaf 9046), (7, leaf 9890), (15, leaf 9874)],
  branch [(0, leaf 9048), (1, leaf 9049), (2, leaf 9891), (3, leaf 9046), (7, leaf 9892), (15, leaf 9874)],
  branch [(0, leaf 9893), (1, leaf 9872), (2, leaf 9051), (3, leaf 8936), (7, leaf 9873), (15, leaf 9874)],
  branch [(0, leaf 9894), (1, leaf 9895), (2, leaf 9896), (3, leaf 9897), (6, leaf 9898), (7, leaf 9899), (17, leaf 9900), (19, leaf 9901), (22, leaf 9902), (23, leaf 9070), (71, leaf 9068), (81, leaf 9903), (83, leaf 9904), (86, leaf 9905), (87, leaf 9906), (151, leaf 9907), (199, leaf 9908), (209, branch [(0, leaf 13789), (1, leaf 13790)]), (211, branch [(0, leaf 13791), (1, leaf 13792)]), (213, branch [(0, leaf 13789), (1, leaf 13793)]), (214, leaf 9909), (215, branch [(0, leaf 13794), (1, leaf 13795), (2, leaf 13796)]), (217, leaf 9910), (219, leaf 9911), (223, leaf 9887), (241, branch [(0, leaf 13789), (1, leaf 13790)]), (243, branch [(0, leaf 13791), (1, leaf 13792)]), (245, branch [(0, leaf 13789), (1, leaf 13793)]), (247, branch [(0, leaf 13794), (1, leaf 13795), (2, leaf 13796)]), (255, leaf 9870)],
  branch [(0, leaf 9912), (1, leaf 9913), (2, leaf 8958), (17, leaf 9914), (19, leaf 9915), (23, leaf 9890), (31, leaf 9874)],
  branch [(0, leaf 9916), (1, leaf 9917), (2, leaf 9918), (3, leaf 9919), (17, leaf 9920), (19, leaf 9921), (22, leaf 9922), (23, leaf 9923), (31, leaf 9924), (46, leaf 8979), (47, leaf 9925), (63, leaf 8983), (81, leaf 9926), (83, leaf 9927), (87, leaf 9928), (127, leaf 9929), (209, branch [(0, leaf 13797), (1, leaf 13798)]), (211, branch [(0, leaf 13799), (1, leaf 13800)]), (213, branch [(0, leaf 13797), (1, leaf 13801)]), (215, branch [(0, leaf 13802), (1, leaf 13803)]), (227, leaf 9930), (241, branch [(0, leaf 13797), (1, leaf 13798)]), (243, branch [(0, leaf 13799), (1, leaf 13800)]), (245, branch [(0, leaf 13797), (1, leaf 13801)]), (246, leaf 9931), (247, branch [(0, leaf 13804), (1, leaf 13803), (2, leaf 13805)]), (249, leaf 9932), (251, leaf 9933), (255, leaf 9934)],
  branch [(0, leaf 9856), (1, leaf 9857), (2, leaf 9858), (3, leaf 9935), (5, leaf 9860), (6, leaf 9936), (7, leaf 9861), (13, leaf 9862), (15, leaf 9863), (19, leaf 9937), (22, leaf 9938), (23, leaf 9013), (31, leaf 9865), (59, leaf 9008), (63, leaf 9866), (86, leaf 9939), (87, leaf 9867), (127, leaf 9868), (214, leaf 9909), (215, leaf 9869), (255, leaf 9870)],
  branch [(0, leaf 9871), (1, leaf 9872), (2, leaf 8958), (3, leaf 8936), (7, leaf 9873), (15, leaf 9874)],
  branch [(0, leaf 9940), (1, leaf 9049), (3, leaf 9046), (7, leaf 9941), (15, leaf 9874), (128, leaf 9061)],
  branch [(0, leaf 9942), (1, leaf 9943), (17, leaf 9944), (19, leaf 9945), (23, leaf 9877), (31, leaf 9874), (128, leaf 9946)],
  branch [(0, leaf 9064), (1, leaf 8906), (3, leaf 8908), (7, leaf 9878), (15, leaf 9879), (31, leaf 9880), (128, leaf 9065)],
  branch [(0, leaf 9905), (1, leaf 9068), (17, leaf 9070), (81, leaf 9903), (83, leaf 9904), (87, leaf 9906), (128, leaf 9909), (129, leaf 9908), (145, leaf 9907), (209, branch [(0, leaf 13806), (1, leaf 13807), (2, leaf 13796)]), (211, branch [(0, leaf 13808), (1, leaf 13809), (2, leaf 13796)]), (213, branch [(0, leaf 13806), (1, leaf 13810), (2, leaf 13796)]), (215, branch [(0, leaf 13811), (1, leaf 13812), (2, leaf 13796)]), (217, leaf 9910), (219, leaf 9911), (223, leaf 9887), (241, branch [(0, leaf 13806), (1, leaf 13807), (2, leaf 13796)]), (243, branch [(0, leaf 13808), (1, leaf 13809), (2, leaf 13796)]), (245, branch [(0, leaf 13806), (1, leaf 13810), (2, leaf 13796)]), (247, branch [(0, leaf 13811), (1, leaf 13812), (2, leaf 13796)]), (255, leaf 9870)],
  branch [(0, leaf 9947), (1, leaf 9913), (17, leaf 9914), (19, leaf 9915), (23, leaf 9890), (31, leaf 9874), (128, leaf 9948)],
  branch [(0, leaf 9949), (1, leaf 8966), (17, leaf 9950), (19, leaf 9951), (23, leaf 9892), (31, leaf 9874), (128, leaf 9952)],
  branch [(0, leaf 9953), (2, leaf 9954), (6, leaf 9955), (7, leaf 9873), (15, leaf 9874), (128, leaf 9956)],
  branch [(0, leaf 9906), (128, branch [(0, leaf 13813), (1, leaf 13814), (3, leaf 13206), (7, leaf 13815)]), (129, branch [(0, leaf 13816), (1, leaf 13817), (3, leaf 13818), (7, leaf 13819)]), (130, branch [(0, leaf 13214), (1, leaf 13820), (3, leaf 13216), (7, leaf 13821)]), (131, branch [(0, leaf 13219), (1, leaf 13817), (3, leaf 13818), (7, leaf 13821)]), (132, leaf 9957), (136, leaf 9870), (144, branch [(0, leaf 13822), (1, leaf 13823), (3, leaf 13824)]), (145, leaf 9958), (146, branch [(0, leaf 13214), (1, leaf 13825)]), (160, branch [(0, leaf 13826), (1, leaf 13827), (3, leaf 13828)]), (161, branch [(0, leaf 13816), (1, leaf 13817), (3, leaf 13829)]), (162, leaf 9959), (176, branch [(0, leaf 13822), (1, leaf 13243)]), (192, branch [(0, leaf 13830), (1, leaf 13831), (3, leaf 13246), (7, leaf 13832)]), (193, branch [(0, leaf 13816), (1, leaf 13817), (3, leaf 13818), (7, leaf 13819)]), (194, branch [(0, leaf 13214), (1, leaf 13820), (3, leaf 13216), (7, leaf 13821)]), (195, branch [(0, leaf 13219), (1, leaf 13817), (3, leaf 13818), (7, leaf 13821)]), (208, branch [(0, leaf 13822), (1, leaf 13823), (3, leaf 13824)]), (210, branch [(0, leaf 13214), (1, leaf 13825)]), (224, branch [(0, leaf 13826), (1, leaf 13827), (3, leaf 13828)]), (225, branch [(0, leaf 13816), (1, leaf 13817), (3, leaf 13829)]), (240, branch [(0, leaf 13822), (1, leaf 13243)])],
  branch [(0, leaf 9960), (1, leaf 9961), (2, leaf 9962), (3, leaf 9963), (7, leaf 9964)],
  branch [(0, leaf 7404), (1, leaf 9961), (2, leaf 9965), (3, leaf 9963), (7, leaf 9966), (15, leaf 9967), (31, leaf 9968)],
  branch [(0, leaf 9969), (1, leaf 9961), (2, leaf 9970), (3, leaf 9963), (7, leaf 9971), (15, leaf 9972)],
  branch [(0, leaf 9960), (1, leaf 9973), (2, leaf 9962), (3, leaf 9974), (7, leaf 9964)],
  branch [(0, leaf 8749), (1, leaf 9975), (2, leaf 9965), (3, leaf 9976), (7, leaf 9977), (15, leaf 9978), (31, leaf 9968)],
  branch [(0, leaf 8753), (1, leaf 9973), (2, leaf 9970), (3, leaf 9974), (7, leaf 9979), (15, leaf 9980)],
  branch [(0, leaf 9981), (1, leaf 9973), (2, leaf 9982), (3, leaf 9974), (7, leaf 9964)],
  branch [(0, leaf 9983), (1, leaf 9961), (2, leaf 9984), (3, leaf 9963), (7, leaf 9964)],
  branch [(0, leaf 8090), (1, leaf 9985), (2, leaf 9970), (17, leaf 9986), (19, leaf 9987), (23, leaf 9979), (31, leaf 9980)],
  branch [(0, leaf 9988), (1, leaf 9989), (4, leaf 9990), (17, leaf 9991), (19, leaf 9992)],
  branch [(0, leaf 9993), (1, leaf 9961), (3, leaf 9963), (4, leaf 9994), (7, leaf 9964)],
  branch [(0, leaf 8104), (1, leaf 9975), (2, leaf 9970), (3, leaf 9976), (7, leaf 9995), (15, leaf 9972)],
  branch [(0, leaf 7404), (1, leaf 9961), (2, leaf 9965), (3, leaf 9963), (7, leaf 9966), (15, leaf 9967), (31, leaf 9968)],
  branch [(0, leaf 8117), (1, leaf 9996), (2, leaf 9997), (17, leaf 9998), (81, leaf 9999), (209, branch [(0, leaf 12585), (1, leaf 13833)]), (211, branch [(0, leaf 12585), (1, leaf 13834)]), (213, leaf 10000), (215, leaf 10001), (217, leaf 10002), (219, leaf 10003), (223, leaf 9980), (241, branch [(0, leaf 12585), (1, leaf 13833)]), (243, branch [(0, leaf 12585), (1, leaf 13834)])],
  branch [(0, leaf 10004), (1, leaf 9989), (2, leaf 9982), (17, leaf 9991), (19, leaf 10005), (23, leaf 10006), (31, leaf 10007)],
  branch [(0, leaf 9969), (1, leaf 9961), (2, leaf 9970), (3, leaf 9963), (7, leaf 9971), (15, leaf 9972)],
  branch [(0, leaf 10008), (1, leaf 9973), (3, leaf 9974), (7, leaf 9964), (128, leaf 10009)],
  branch [(0, leaf 10010), (1, leaf 10011), (17, leaf 10012), (19, leaf 9992), (128, leaf 10013)],
  branch [(0, leaf 8150), (1, leaf 9975), (3, leaf 9976), (7, leaf 9977), (15, leaf 9978), (31, leaf 9968), (128, leaf 8151)],
  branch [(0, leaf 10014), (1, leaf 9985), (17, leaf 9986), (19, leaf 9987), (23, leaf 9979), (31, leaf 9980), (128, leaf 10015)],
  branch [(0, leaf 10016), (1, leaf 9989), (17, leaf 9991), (19, leaf 9992), (128, leaf 10017)],
  branch [(0, leaf 10018), (2, leaf 10019), (6, leaf 10020), (7, leaf 9964), (128, leaf 10021)],
  branch [(0, leaf 10022), (128, branch [(0, leaf 13835), (1, leaf 13836), (3, leaf 13837), (7, leaf 13838)]), (129, branch [(0, leaf 13839), (1, leaf 13840), (3, leaf 13841), (7, leaf 13838)]), (130, branch [(0, leaf 13842), (1, leaf 13843), (3, leaf 13844), (7, leaf 13845)]), (131, branch [(0, leaf 13846), (1, leaf 13840), (3, leaf 13841), (7, leaf 13845)]), (132, leaf 10023), (136, leaf 10024), (144, branch [(0, leaf 13847), (1, leaf 12607), (3, leaf 13848)]), (145, leaf 10025), (146, branch [(0, leaf 13842), (1, leaf 13849)]), (160, branch [(0, leaf 13850), (1, leaf 13851), (3, leaf 13852)]), (161, branch [(0, leaf 13839), (1, leaf 13840), (3, leaf 13853)]), (162, leaf 10026), (176, branch [(0, leaf 13847), (1, leaf 12607), (3, leaf 13848)]), (192, branch [(0, leaf 13854), (1, leaf 13855), (3, leaf 13856), (7, leaf 13838)]), (193, branch [(0, leaf 13839), (1, leaf 13840), (3, leaf 13841), (7, leaf 13838)]), (194, branch [(0, leaf 13842), (1, leaf 13843), (3, leaf 13844), (7, leaf 13845)]), (195, branch [(0, leaf 13846), (1, leaf 13840), (3, leaf 13841), (7, leaf 13845)]), (208, branch [(0, leaf 13847), (1, leaf 12607), (3, leaf 13848)]), (210, branch [(0, leaf 13842), (1, leaf 13849)]), (224, branch [(0, leaf 13850), (1, leaf 13851), (3, leaf 13852)]), (225, branch [(0, leaf 13839), (1, leaf 13840), (3, leaf 13853)]), (240, branch [(0, leaf 13847), (1, leaf 12607), (3, leaf 13848)])],
  branch [(0, leaf 9103), (1, leaf 10027), (2, leaf 9082), (3, leaf 10028), (7, leaf 10029), (15, leaf 10030)],
  branch [(0, leaf 9156), (1, leaf 10031), (2, leaf 9157), (3, leaf 9089), (7, leaf 9090), (15, leaf 9091), (31, leaf 10032)],
  branch [(0, leaf 9120), (1, leaf 10033), (2, leaf 9122), (3, leaf 10034), (7, leaf 10035), (15, leaf 10030)],
  branch [(0, leaf 10036), (1, leaf 10037), (2, leaf 9157), (3, leaf 10028), (7, leaf 10038)],
  branch [(0, leaf 8583), (1, leaf 10039), (2, leaf 9099), (3, leaf 9100), (7, leaf 10040)],
  branch [(0, leaf 8585), (1, leaf 10027), (2, leaf 9082), (3, leaf 9165), (7, leaf 10029), (15, leaf 10030)],
  branch [(0, leaf 9103), (1, leaf 10027), (2, leaf 9082), (3, leaf 10028), (7, leaf 10029), (15, leaf 10030)],
  branch [(0, leaf 10041), (2, leaf 9176), (4, leaf 10042), (6, leaf 10043), (7, leaf 10044), (15, leaf 10045)],
  branch [(0, leaf 9120), (1, leaf 10033), (2, leaf 9122), (3, leaf 10046), (19, leaf 10047), (51, leaf 10048), (115, leaf 10049), (243, branch [(0, leaf 13857), (1, leaf 13858)]), (247, leaf 10035), (251, leaf 10050), (255, leaf 10030)],
  branch [(0, leaf 9164), (1, leaf 9155), (3, leaf 9165), (7, leaf 10038), (128, leaf 8762)],
  branch [(0, leaf 10051), (2, leaf 10052), (6, leaf 10053), (7, leaf 10038), (128, leaf 10054)],
  branch [(0, leaf 9168), (1, leaf 10039), (3, leaf 9100), (7, leaf 10040), (128, leaf 9169)],
  branch [(0, leaf 9170), (1, leaf 10027), (3, leaf 9085), (19, leaf 10055), (23, leaf 10029), (31, leaf 10030), (128, leaf 9171)],
  branch [(0, leaf 10056), (128, branch [(0, leaf 13859), (1, leaf 13860), (3, leaf 13252), (7, leaf 13861)]), (129, branch [(0, leaf 13862), (1, leaf 13863), (3, leaf 13864), (7, leaf 13861)]), (130, branch [(0, leaf 13255), (1, leaf 13865), (3, leaf 13256), (7, leaf 13866)]), (131, branch [(0, leaf 13257), (1, leaf 13863), (3, leaf 13867), (7, leaf 13866)]), (132, leaf 10057), (136, leaf 10058), (144, branch [(0, leaf 13868), (1, leaf 13869), (3, leaf 13056)]), (145, leaf 10059), (146, branch [(0, leaf 13255), (1, leaf 13057)]), (160, branch [(0, leaf 13870), (1, leaf 13871), (3, leaf 13872)]), (161, branch [(0, leaf 13862), (1, leaf 13863), (3, leaf 13873)]), (162, leaf 10060), (176, branch [(0, leaf 13868), (1, leaf 13260)]), (192, branch [(0, leaf 13874), (1, leaf 13875), (3, leaf 13261), (7, leaf 13861)]), (193, branch [(0, leaf 13862), (1, leaf 13863), (3, leaf 13864), (7, leaf 13861)]), (194, branch [(0, leaf 13255), (1, leaf 13865), (3, leaf 13256), (7, leaf 13866)]), (195, branch [(0, leaf 13257), (1, leaf 13863), (3, leaf 13867), (7, leaf 13866)]), (208, branch [(0, leaf 13868), (1, leaf 13869), (3, leaf 13056)]), (210, branch [(0, leaf 13255), (1, leaf 13057)]), (224, branch [(0, leaf 13870), (1, leaf 13871), (3, leaf 13872)]), (225, branch [(0, leaf 13862), (1, leaf 13863), (3, leaf 13873)]), (240, branch [(0, leaf 13868), (1, leaf 13260)])],
  branch [(0, leaf 10061), (1, leaf 8934), (2, leaf 8935), (3, leaf 9033), (7, leaf 10062), (15, leaf 10063)],
  branch [(0, leaf 9031), (1, leaf 9032), (2, leaf 8935), (3, leaf 9033), (7, leaf 10064), (15, leaf 10063)],
  branch [(0, leaf 10065), (1, leaf 9049), (2, leaf 9051), (3, leaf 9046), (7, leaf 10066), (15, leaf 10067), (31, leaf 10068)],
  branch [(0, leaf 10069), (1, leaf 9677), (2, leaf 10070), (3, leaf 10071), (5, leaf 9680), (6, leaf 10072), (7, leaf 9042), (13, leaf 9885), (15, leaf 10073), (31, leaf 10074), (59, leaf 9884), (62, leaf 10075), (63, leaf 10076), (71, leaf 9043), (127, leaf 10077), (199, leaf 10078), (255, leaf 10079)],
  branch [(0, leaf 10080), (1, leaf 9049), (2, leaf 9051), (3, leaf 9046), (7, leaf 10081), (15, leaf 10063)],
  branch [(0, leaf 10082), (1, leaf 9049), (2, leaf 8963), (3, leaf 9046), (7, leaf 10083), (15, leaf 10084)],
  branch [(0, leaf 9050), (1, leaf 8934), (2, leaf 9051), (3, leaf 9046), (7, leaf 10062), (15, leaf 10063)],
  branch [(0, leaf 10085), (1, leaf 10086), (2, leaf 10087), (3, leaf 10088), (5, leaf 10089), (6, leaf 10090), (7, leaf 8927), (14, leaf 10091), (15, leaf 10073), (29, leaf 10092), (31, leaf 10074), (59, leaf 10093), (63, leaf 10076), (71, leaf 8929), (127, leaf 10077), (199, leaf 10094), (255, leaf 10079)],
  branch [(0, leaf 10095), (1, leaf 9032), (2, leaf 8935), (3, leaf 9033), (7, leaf 10081), (15, leaf 10063)],
  branch [(0, leaf 10061), (1, leaf 8934), (2, leaf 8935), (3, leaf 9033), (7, leaf 10062), (15, leaf 10063)],
  branch [(0, leaf 10096), (1, leaf 10097), (2, leaf 10098), (3, leaf 10099), (32, leaf 10100), (33, leaf 10101), (34, leaf 10102), (35, leaf 9070), (67, leaf 9069), (96, leaf 10103), (97, leaf 10104), (98, leaf 10105), (99, leaf 10106), (163, leaf 10107), (195, leaf 10108), (224, leaf 10109), (225, branch [(0, leaf 13876), (1, leaf 13877), (33, leaf 13878), (97, leaf 13879), (225, leaf 13880), (481, leaf 13881)]), (226, branch [(0, leaf 13882), (2, leaf 13883)]), (227, branch [(0, leaf 13884), (1, leaf 13885), (2, leaf 13886), (32, leaf 13887), (33, leaf 13888)]), (229, branch [(0, leaf 13889), (1, leaf 13877), (33, leaf 13890)]), (230, branch [(0, leaf 13891), (1, leaf 13892), (2, leaf 13893)]), (231, branch [(0, leaf 13884), (1, leaf 13885), (2, leaf 13894), (32, leaf 13887), (33, leaf 13895)]), (233, leaf 10110), (234, leaf 10111), (235, leaf 10112), (239, leaf 10073), (241, branch [(0, leaf 13876), (1, leaf 13896)]), (242, branch [(0, leaf 13882), (2, leaf 13897)]), (243, branch [(0, leaf 13884), (1, leaf 13898), (2, leaf 13899), (32, leaf 13887)]), (245, branch [(0, leaf 13889), (1, leaf 13896), (2, leaf 13900)]), (246, branch [(0, leaf 13891), (1, leaf 13901), (2, leaf 13893)]), (247, branch [(0, leaf 13884), (1, leaf 13902), (2, leaf 13894), (32, leaf 13887)]), (255, leaf 10079)],
  branch [(0, leaf 10113), (1, leaf 10114), (2, leaf 10115), (32, leaf 10116), (33, leaf 10117), (34, leaf 10118), (97, leaf 10119), (225, branch [(0, leaf 13209), (1, leaf 13903), (33, leaf 13904), (97, leaf 13905), (225, leaf 13906), (481, leaf 13907)]), (227, leaf 10120), (229, leaf 10121), (231, leaf 10081), (233, leaf 10122), (239, leaf 10123), (241, leaf 10124), (255, leaf 10068)],
  branch [(0, leaf 10125), (1, leaf 10126), (2, leaf 10127), (3, leaf 10128), (32, leaf 9461), (33, leaf 10129), (34, leaf 10130), (35, leaf 10131), (67, leaf 10132), (96, leaf 10133), (97, leaf 10134), (98, leaf 10135), (99, leaf 9071), (163, leaf 10136), (195, leaf 10137), (224, leaf 10138), (225, branch [(0, leaf 13908), (1, leaf 13909), (33, leaf 13910), (97, leaf 13911), (225, leaf 13912), (481, leaf 13913)]), (226, branch [(0, leaf 13914), (2, leaf 13915)]), (227, branch [(0, leaf 13916), (1, leaf 13917), (2, leaf 13918), (32, leaf 13919)]), (229, branch [(0, leaf 13920), (1, leaf 13921)]), (230, branch [(0, leaf 13922), (2, leaf 13923)]), (231, branch [(0, leaf 13916), (1, leaf 13924), (2, leaf 13925), (32, leaf 13919)]), (233, leaf 10139), (234, leaf 10140), (235, leaf 10141), (239, leaf 8980), (241, branch [(0, leaf 13908), (1, leaf 13926)]), (242, branch [(0, leaf 13914), (2, leaf 13927)]), (243, branch [(0, leaf 13916), (1, leaf 13928), (2, leaf 13929), (32, leaf 13919)]), (245, branch [(0, leaf 13920), (1, leaf 13921)]), (246, branch [(0, leaf 13922), (2, leaf 13923)]), (247, branch [(0, leaf 13916), (1, leaf 13924), (2, leaf 13925), (32, leaf 13919)]), (255, leaf 8932)],
  branch [(0, leaf 10142), (1, leaf 10143), (5, leaf 10144), (21, leaf 10145), (33, leaf 10146), (34, leaf 10147), (35, leaf 10148), (38, leaf 10149), (39, leaf 10150), (47, leaf 10151), (63, leaf 10152), (85, leaf 10153), (97, leaf 10154), (99, leaf 10155), (102, leaf 10156), (103, leaf 10157), (127, leaf 10077), (213, leaf 10158), (225, branch [(0, leaf 13930), (1, leaf 13931), (33, leaf 13932), (97, leaf 13933), (225, leaf 13934), (481, leaf 13935)]), (227, branch [(0, leaf 13936), (1, leaf 13937)]), (229, branch [(0, leaf 13930), (1, leaf 13938)]), (230, leaf 10159), (231, branch [(0, leaf 13939), (1, leaf 13940), (2, leaf 13941)]), (241, branch [(0, leaf 13930), (1, leaf 13942)]), (243, branch [(0, leaf 13936), (1, leaf 13943)]), (245, branch [(0, leaf 13930), (1, leaf 13938)]), (247, branch [(0, leaf 13939), (1, leaf 13940), (2, leaf 13941)]), (249, leaf 10160), (251, leaf 10161), (255, leaf 10079)],
  branch [(0, leaf 10162), (1, leaf 10163), (2, leaf 10164), (3, leaf 10165), (5, leaf 10166), (7, leaf 10167), (15, leaf 10168), (31, leaf 10169), (34, leaf 10170), (35, leaf 10171), (37, leaf 10172), (39, leaf 10173), (98, leaf 10174), (99, leaf 10175), (101, leaf 10176), (103, leaf 10177), (127, leaf 10077), (167, leaf 10178), (226, branch [(0, leaf 13944), (2, leaf 13945)]), (227, branch [(0, leaf 13946), (2, leaf 13947)]), (229, leaf 10179), (230, branch [(0, leaf 13944), (2, leaf 13948)]), (231, branch [(0, leaf 13949), (1, leaf 13950), (2, leaf 13951)]), (242, branch [(0, leaf 13944), (2, leaf 13952)]), (243, branch [(0, leaf 13946), (2, leaf 13953)]), (246, branch [(0, leaf 13944), (2, leaf 13948)]), (247, branch [(0, leaf 13949), (1, leaf 13950), (2, leaf 13951)]), (250, leaf 10180), (251, leaf 10181), (255, leaf 10079)],
  branch [(0, leaf 9701), (1, leaf 10182), (2, leaf 8963), (33, leaf 10183), (97, leaf 10119), (225, branch [(0, leaf 13954), (1, leaf 13955), (33, leaf 13956), (97, leaf 13905), (225, leaf 13906), (481, leaf 13957)]), (227, leaf 10184), (229, leaf 10185), (231, leaf 10083), (233, leaf 10186), (239, leaf 10084), (241, leaf 10187)],
  branch [(0, leaf 10188), (1, leaf 8934), (2, leaf 10189), (3, leaf 10190), (34, leaf 10191), (35, leaf 10192), (39, leaf 10062), (47, leaf 10063)],
  branch [(0, leaf 9058), (1, leaf 9049), (3, leaf 9046), (7, leaf 10193), (15, leaf 10063), (128, leaf 9061)],
  branch [(0, leaf 10194), (1, leaf 9032), (3, leaf 9033), (7, leaf 10064), (15, leaf 10063), (128, leaf 9063)],
  branch [(0, leaf 10195), (1, leaf 10196), (2, leaf 10197), (33, leaf 10198), (34, leaf 10199), (97, leaf 10119), (128, leaf 10200), (225, branch [(0, leaf 13209), (1, leaf 13958), (33, leaf 13959), (97, leaf 13905), (225, leaf 13906), (481, leaf 13960)]), (227, leaf 10201), (229, leaf 10202), (231, leaf 10066), (233, leaf 10203), (239, leaf 10067), (241, leaf 10204), (255, leaf 10068)],
  branch [(0, leaf 10103), (1, leaf 9069), (33, leaf 9070), (97, leaf 10104), (98, leaf 10105), (99, leaf 10106), (128, leaf 10109), (129, leaf 10108), (161, leaf 10107), (225, branch [(0, leaf 13876), (1, leaf 13961), (33, leaf 13962), (97, leaf 13879), (225, leaf 13880), (481, leaf 13881)]), (226, branch [(0, leaf 13882), (2, leaf 13963)]), (227, branch [(0, leaf 13964), (1, leaf 13965), (2, leaf 13966), (32, leaf 13887)]), (229, branch [(0, leaf 13889), (1, leaf 13967), (2, leaf 13900)]), (230, branch [(0, leaf 13891), (1, leaf 13968), (2, leaf 13969)]), (231, branch [(0, leaf 13970), (1, leaf 13971), (2, leaf 13972), (32, leaf 13887)]), (233, leaf 10110), (234, leaf 10111), (235, leaf 10112), (239, leaf 10073), (241, branch [(0, leaf 13876), (1, leaf 13896)]), (242, branch [(0, leaf 13882), (2, leaf 13897)]), (243, branch [(0, leaf 13964), (1, leaf 13898), (2, leaf 13899), (32, leaf 13887)]), (245, branch [(0, leaf 13889), (1, leaf 13967), (2, leaf 13900)]), (246, branch [(0, leaf 13891), (1, leaf 13968), (2, leaf 13969)]), (247, branch [(0, leaf 13970), (1, leaf 13971), (2, leaf 13972), (32, leaf 13887)]), (255, leaf 10079)],
  branch [(0, leaf 10133), (1, leaf 10114), (2, leaf 10205), (33, leaf 10117), (34, leaf 10118), (97, leaf 10119), (128, leaf 10206), (225, branch [(0, leaf 13209), (1, leaf 13903), (33, leaf 13904), (97, leaf 13905), (225, leaf 13906), (481, leaf 13907)]), (227, leaf 10120), (229, leaf 10121), (231, leaf 10081), (233, leaf 10139), (239, leaf 10063), (241, leaf 10124)],
  branch [(0, leaf 10156), (1, leaf 10182), (33, leaf 10183), (97, leaf 10119), (128, leaf 10207), (225, branch [(0, leaf 13954), (1, leaf 13955), (33, leaf 13956), (97, leaf 13905), (225, leaf 13906), (481, leaf 13935)]), (227, leaf 10184), (229, leaf 10185), (231, leaf 10083), (233, leaf 10160), (239, leaf 10084), (241, leaf 10187)],
  branch [(0, leaf 10176), (2, leaf 10208), (34, leaf 10191), (35, leaf 10192), (39, leaf 10062), (47, leaf 10063), (128, leaf 10209)],
  branch [(0, leaf 10106), (128, branch [(0, leaf 13204), (1, leaf 13205), (3, leaf 13973), (7, leaf 13974)]), (129, branch [(0, leaf 13209), (1, leaf 13975), (3, leaf 13976), (7, leaf 13977)]), (130, branch [(0, leaf 13978), (1, leaf 13215), (3, leaf 13979), (7, leaf 13980)]), (131, branch [(0, leaf 13981), (1, leaf 13975), (3, leaf 13976), (7, leaf 13980)]), (132, leaf 10210), (136, leaf 10079), (144, branch [(0, leaf 13231), (1, leaf 13982), (3, leaf 13983)]), (145, leaf 8914), (146, branch [(0, leaf 13978), (1, leaf 13984)]), (160, branch [(0, leaf 13236), (1, leaf 13237), (3, leaf 13238), (7, leaf 13239)]), (161, branch [(0, leaf 13209), (1, leaf 13985), (3, leaf 13240), (7, leaf 13241)]), (162, leaf 9078), (176, branch [(0, leaf 13231), (1, leaf 13986)]), (192, branch [(0, leaf 13244), (1, leaf 13245), (3, leaf 13987), (7, leaf 13988)]), (193, branch [(0, leaf 13209), (1, leaf 13975), (3, leaf 13976), (7, leaf 13977)]), (194, branch [(0, leaf 13978), (1, leaf 13215), (3, leaf 13979), (7, leaf 13980)]), (195, branch [(0, leaf 13981), (1, leaf 13975), (3, leaf 13976), (7, leaf 13980)]), (208, branch [(0, leaf 13231), (1, leaf 13982), (3, leaf 13983)]), (210, branch [(0, leaf 13978), (1, leaf 13984)]), (224, branch [(0, leaf 13236), (1, leaf 13237), (3, leaf 13251)]), (225, branch [(0, leaf 13209), (1, leaf 13989), (33, leaf 13990), (97, leaf 13905), (225, leaf 13906), (481, leaf 13991)]), (240, branch [(0, leaf 13231), (1, leaf 13986)])],
  branch [(0, leaf 10211), (1, leaf 10212), (2, leaf 10213), (3, leaf 10214), (7, leaf 10215), (15, leaf 10216), (31, leaf 10217)],
  branch [(0, leaf 9960), (1, leaf 10218), (2, leaf 10213), (3, leaf 10219), (7, leaf 10220), (15, leaf 10221), (31, leaf 10222)],
  branch [(0, leaf 8749), (1, leaf 9973), (2, leaf 10223), (3, leaf 9974), (7, leaf 10224), (15, leaf 10225), (31, leaf 10226)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 1536) (leaf 0))

private theorem checked1536_1540 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1540) :
    checkRoot i = true :=
  checkBlock_sound (start := 1536) (count := 4) (by decide +kernel) i hl hh
private theorem checked1540_1544 (i : Nat) (hl : 1540 ≤ i) (hh : i < 1544) :
    checkRoot i = true :=
  checkBlock_sound (start := 1540) (count := 4) (by decide +kernel) i hl hh
private theorem checked1536_1544 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1544) :
    checkRoot i = true :=
  replay_split checked1536_1540 checked1540_1544 i hl hh
private theorem checked1544_1548 (i : Nat) (hl : 1544 ≤ i) (hh : i < 1548) :
    checkRoot i = true :=
  checkBlock_sound (start := 1544) (count := 4) (by decide +kernel) i hl hh
private theorem checked1548_1552 (i : Nat) (hl : 1548 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  checkBlock_sound (start := 1548) (count := 4) (by decide +kernel) i hl hh
private theorem checked1544_1552 (i : Nat) (hl : 1544 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  replay_split checked1544_1548 checked1548_1552 i hl hh
private theorem checked1536_1552 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1552) :
    checkRoot i = true :=
  replay_split checked1536_1544 checked1544_1552 i hl hh
private theorem checked1552_1556 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1556) :
    checkRoot i = true :=
  checkBlock_sound (start := 1552) (count := 4) (by decide +kernel) i hl hh
private theorem checked1556_1560 (i : Nat) (hl : 1556 ≤ i) (hh : i < 1560) :
    checkRoot i = true :=
  checkBlock_sound (start := 1556) (count := 4) (by decide +kernel) i hl hh
private theorem checked1552_1560 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1560) :
    checkRoot i = true :=
  replay_split checked1552_1556 checked1556_1560 i hl hh
private theorem checked1560_1564 (i : Nat) (hl : 1560 ≤ i) (hh : i < 1564) :
    checkRoot i = true :=
  checkBlock_sound (start := 1560) (count := 4) (by decide +kernel) i hl hh
private theorem checked1564_1568 (i : Nat) (hl : 1564 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  checkBlock_sound (start := 1564) (count := 4) (by decide +kernel) i hl hh
private theorem checked1560_1568 (i : Nat) (hl : 1560 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1560_1564 checked1564_1568 i hl hh
private theorem checked1552_1568 (i : Nat) (hl : 1552 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1552_1560 checked1560_1568 i hl hh
private theorem checked1536_1568 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1568) :
    checkRoot i = true :=
  replay_split checked1536_1552 checked1552_1568 i hl hh
private theorem checked1568_1572 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1572) :
    checkRoot i = true :=
  checkBlock_sound (start := 1568) (count := 4) (by decide +kernel) i hl hh
private theorem checked1572_1576 (i : Nat) (hl : 1572 ≤ i) (hh : i < 1576) :
    checkRoot i = true :=
  checkBlock_sound (start := 1572) (count := 4) (by decide +kernel) i hl hh
private theorem checked1568_1576 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1576) :
    checkRoot i = true :=
  replay_split checked1568_1572 checked1572_1576 i hl hh
private theorem checked1576_1580 (i : Nat) (hl : 1576 ≤ i) (hh : i < 1580) :
    checkRoot i = true :=
  checkBlock_sound (start := 1576) (count := 4) (by decide +kernel) i hl hh
private theorem checked1580_1584 (i : Nat) (hl : 1580 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  checkBlock_sound (start := 1580) (count := 4) (by decide +kernel) i hl hh
private theorem checked1576_1584 (i : Nat) (hl : 1576 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  replay_split checked1576_1580 checked1580_1584 i hl hh
private theorem checked1568_1584 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1584) :
    checkRoot i = true :=
  replay_split checked1568_1576 checked1576_1584 i hl hh
private theorem checked1584_1588 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1588) :
    checkRoot i = true :=
  checkBlock_sound (start := 1584) (count := 4) (by decide +kernel) i hl hh
private theorem checked1588_1592 (i : Nat) (hl : 1588 ≤ i) (hh : i < 1592) :
    checkRoot i = true :=
  checkBlock_sound (start := 1588) (count := 4) (by decide +kernel) i hl hh
private theorem checked1584_1592 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1592) :
    checkRoot i = true :=
  replay_split checked1584_1588 checked1588_1592 i hl hh
private theorem checked1592_1596 (i : Nat) (hl : 1592 ≤ i) (hh : i < 1596) :
    checkRoot i = true :=
  checkBlock_sound (start := 1592) (count := 4) (by decide +kernel) i hl hh
private theorem checked1596_1600 (i : Nat) (hl : 1596 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  checkBlock_sound (start := 1596) (count := 4) (by decide +kernel) i hl hh
private theorem checked1592_1600 (i : Nat) (hl : 1592 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1592_1596 checked1596_1600 i hl hh
private theorem checked1584_1600 (i : Nat) (hl : 1584 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1584_1592 checked1592_1600 i hl hh
private theorem checked1568_1600 (i : Nat) (hl : 1568 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1568_1584 checked1584_1600 i hl hh
private theorem checked1536_1600 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1600) :
    checkRoot i = true :=
  replay_split checked1536_1568 checked1568_1600 i hl hh
private theorem checked1600_1604 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1604) :
    checkRoot i = true :=
  checkBlock_sound (start := 1600) (count := 4) (by decide +kernel) i hl hh
private theorem checked1604_1608 (i : Nat) (hl : 1604 ≤ i) (hh : i < 1608) :
    checkRoot i = true :=
  checkBlock_sound (start := 1604) (count := 4) (by decide +kernel) i hl hh
private theorem checked1600_1608 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1608) :
    checkRoot i = true :=
  replay_split checked1600_1604 checked1604_1608 i hl hh
private theorem checked1608_1612 (i : Nat) (hl : 1608 ≤ i) (hh : i < 1612) :
    checkRoot i = true :=
  checkBlock_sound (start := 1608) (count := 4) (by decide +kernel) i hl hh
private theorem checked1612_1616 (i : Nat) (hl : 1612 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  checkBlock_sound (start := 1612) (count := 4) (by decide +kernel) i hl hh
private theorem checked1608_1616 (i : Nat) (hl : 1608 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  replay_split checked1608_1612 checked1612_1616 i hl hh
private theorem checked1600_1616 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1616) :
    checkRoot i = true :=
  replay_split checked1600_1608 checked1608_1616 i hl hh
private theorem checked1616_1620 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1620) :
    checkRoot i = true :=
  checkBlock_sound (start := 1616) (count := 4) (by decide +kernel) i hl hh
private theorem checked1620_1624 (i : Nat) (hl : 1620 ≤ i) (hh : i < 1624) :
    checkRoot i = true :=
  checkBlock_sound (start := 1620) (count := 4) (by decide +kernel) i hl hh
private theorem checked1616_1624 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1624) :
    checkRoot i = true :=
  replay_split checked1616_1620 checked1620_1624 i hl hh
private theorem checked1624_1628 (i : Nat) (hl : 1624 ≤ i) (hh : i < 1628) :
    checkRoot i = true :=
  checkBlock_sound (start := 1624) (count := 4) (by decide +kernel) i hl hh
private theorem checked1628_1632 (i : Nat) (hl : 1628 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  checkBlock_sound (start := 1628) (count := 4) (by decide +kernel) i hl hh
private theorem checked1624_1632 (i : Nat) (hl : 1624 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1624_1628 checked1628_1632 i hl hh
private theorem checked1616_1632 (i : Nat) (hl : 1616 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1616_1624 checked1624_1632 i hl hh
private theorem checked1600_1632 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1632) :
    checkRoot i = true :=
  replay_split checked1600_1616 checked1616_1632 i hl hh
private theorem checked1632_1636 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1636) :
    checkRoot i = true :=
  checkBlock_sound (start := 1632) (count := 4) (by decide +kernel) i hl hh
private theorem checked1636_1640 (i : Nat) (hl : 1636 ≤ i) (hh : i < 1640) :
    checkRoot i = true :=
  checkBlock_sound (start := 1636) (count := 4) (by decide +kernel) i hl hh
private theorem checked1632_1640 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1640) :
    checkRoot i = true :=
  replay_split checked1632_1636 checked1636_1640 i hl hh
private theorem checked1640_1644 (i : Nat) (hl : 1640 ≤ i) (hh : i < 1644) :
    checkRoot i = true :=
  checkBlock_sound (start := 1640) (count := 4) (by decide +kernel) i hl hh
private theorem checked1644_1648 (i : Nat) (hl : 1644 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  checkBlock_sound (start := 1644) (count := 4) (by decide +kernel) i hl hh
private theorem checked1640_1648 (i : Nat) (hl : 1640 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  replay_split checked1640_1644 checked1644_1648 i hl hh
private theorem checked1632_1648 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1648) :
    checkRoot i = true :=
  replay_split checked1632_1640 checked1640_1648 i hl hh
private theorem checked1648_1652 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1652) :
    checkRoot i = true :=
  checkBlock_sound (start := 1648) (count := 4) (by decide +kernel) i hl hh
private theorem checked1652_1656 (i : Nat) (hl : 1652 ≤ i) (hh : i < 1656) :
    checkRoot i = true :=
  checkBlock_sound (start := 1652) (count := 4) (by decide +kernel) i hl hh
private theorem checked1648_1656 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1656) :
    checkRoot i = true :=
  replay_split checked1648_1652 checked1652_1656 i hl hh
private theorem checked1656_1660 (i : Nat) (hl : 1656 ≤ i) (hh : i < 1660) :
    checkRoot i = true :=
  checkBlock_sound (start := 1656) (count := 4) (by decide +kernel) i hl hh
private theorem checked1660_1664 (i : Nat) (hl : 1660 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  checkBlock_sound (start := 1660) (count := 4) (by decide +kernel) i hl hh
private theorem checked1656_1664 (i : Nat) (hl : 1656 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1656_1660 checked1660_1664 i hl hh
private theorem checked1648_1664 (i : Nat) (hl : 1648 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1648_1656 checked1656_1664 i hl hh
private theorem checked1632_1664 (i : Nat) (hl : 1632 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1632_1648 checked1648_1664 i hl hh
private theorem checked1600_1664 (i : Nat) (hl : 1600 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1600_1632 checked1632_1664 i hl hh
private theorem checked1536_1664 (i : Nat) (hl : 1536 ≤ i) (hh : i < 1664) :
    checkRoot i = true :=
  replay_split checked1536_1600 checked1600_1664 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1536 ≤ i)
    (hh : i < 1664) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1536_1664 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1536
