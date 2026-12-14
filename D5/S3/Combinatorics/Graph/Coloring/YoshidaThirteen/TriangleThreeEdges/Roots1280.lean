/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Roots1280
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/TriangleThreeEdges/Upper.forces_thirteen
   digest: Check the extension trees for catalog roots starting at 1280. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Data

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1280

open YoshidaCycleProbe
open D5.S3.Combinatorics.Graph.Coloring
open YoshidaTargetRamsey YoshidaSeven.ChainWitness

open YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 5) := #[
  branch [(0, leaf 8483), (1, leaf 8484), (2, leaf 8485), (3, leaf 8486), (5, leaf 8487), (6, leaf 8488), (7, leaf 8489), (11, leaf 8490), (13, leaf 8438), (14, leaf 8491), (15, leaf 8535), (23, leaf 8493), (31, leaf 8536), (55, leaf 8495), (63, leaf 8537), (119, leaf 8497), (127, leaf 8538), (247, leaf 8498), (255, leaf 8539)],
  branch [(0, leaf 8540), (1, leaf 8449), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8462), (31, leaf 8463), (63, leaf 8464), (127, leaf 8455), (255, leaf 8456)],
  branch [(0, leaf 8541), (1, leaf 8458), (2, leaf 8542), (3, leaf 8451), (7, leaf 8543), (15, leaf 8544), (31, leaf 8545), (63, leaf 8546), (127, leaf 8455), (255, leaf 8456)],
  branch [(0, leaf 8547), (1, leaf 8548), (2, leaf 8549), (3, leaf 8550), (5, leaf 8551), (6, leaf 8552), (7, leaf 8553), (11, leaf 8437), (13, leaf 8438), (14, leaf 8439), (15, leaf 8554), (23, leaf 8555), (31, leaf 8556), (55, leaf 8557), (63, leaf 8558), (119, leaf 8559), (127, leaf 8480), (247, leaf 8560), (255, leaf 8482)],
  branch [(0, leaf 8561), (1, leaf 8449), (2, leaf 8450), (3, leaf 8562), (7, leaf 8563), (15, leaf 8474), (31, leaf 8564)],
  branch [(0, leaf 8565), (1, leaf 8566), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8492), (31, leaf 8567)],
  branch [(0, leaf 8568), (1, leaf 8516), (2, leaf 8569), (3, leaf 8517), (7, leaf 8518), (15, leaf 8519), (31, leaf 8520)],
  branch [(0, leaf 8430), (1, leaf 8431), (2, leaf 8432), (3, leaf 8433), (5, leaf 8434), (6, leaf 8435), (7, leaf 8436), (11, leaf 8437), (13, leaf 8438), (14, leaf 8439), (15, leaf 8570), (23, leaf 8441), (31, leaf 8571), (55, leaf 8443), (63, leaf 8572), (119, leaf 8445), (127, leaf 8524), (247, leaf 8447), (255, leaf 8525)],
  branch [(0, leaf 8448), (1, leaf 8449), (2, leaf 8450), (3, leaf 8451), (7, leaf 8563), (15, leaf 8521), (31, leaf 8573)],
  branch [(0, leaf 8457), (1, leaf 8458), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8462), (31, leaf 8463), (63, leaf 8464), (127, leaf 8455), (255, leaf 8456)],
  branch [(0, leaf 8574), (1, leaf 8516), (2, leaf 8542), (3, leaf 8517), (7, leaf 8518), (15, leaf 8529), (31, leaf 8575)],
  branch [(0, leaf 8465), (1, leaf 8466), (2, leaf 8467), (3, leaf 8468), (5, leaf 8469), (6, leaf 8470), (7, leaf 8471), (11, leaf 8437), (13, leaf 8472), (14, leaf 8473), (15, leaf 8474), (23, leaf 8475), (31, leaf 8476), (55, leaf 8477), (63, leaf 8478), (119, leaf 8479), (127, leaf 8480), (247, leaf 8481), (255, leaf 8482)],
  branch [(0, leaf 8483), (1, leaf 8484), (2, leaf 8485), (3, leaf 8486), (5, leaf 8487), (6, leaf 8488), (7, leaf 8489), (11, leaf 8490), (13, leaf 8438), (14, leaf 8491), (15, leaf 8492), (23, leaf 8493), (31, leaf 8494), (55, leaf 8495), (63, leaf 8496), (119, leaf 8497), (127, leaf 8480), (247, leaf 8498), (255, leaf 8482)],
  branch [(0, leaf 8499), (1, leaf 8500), (2, leaf 8501), (3, leaf 8502), (5, leaf 8503), (6, leaf 8504), (7, leaf 8505), (11, leaf 8506), (13, leaf 8507), (14, leaf 8508), (15, leaf 8529), (23, leaf 8510), (31, leaf 8530), (55, leaf 8512), (63, leaf 8531), (119, leaf 8427), (127, leaf 8524), (247, leaf 8515), (255, leaf 8525)],
  branch [(0, leaf 8540), (1, leaf 8449), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8492), (31, leaf 8564)],
  branch [(0, leaf 8430), (1, leaf 8431), (2, leaf 8432), (3, leaf 8433), (5, leaf 8434), (6, leaf 8435), (7, leaf 8436), (11, leaf 8437), (13, leaf 8438), (14, leaf 8439), (15, leaf 8576), (23, leaf 8441), (31, leaf 8577), (55, leaf 8443), (63, leaf 8578), (119, leaf 8445), (127, leaf 8538), (247, leaf 8447), (255, leaf 8539)],
  branch [(0, leaf 8448), (1, leaf 8449), (2, leaf 8450), (3, leaf 8451), (7, leaf 8563), (15, leaf 8452), (31, leaf 8453), (63, leaf 8454), (127, leaf 8455), (255, leaf 8456)],
  branch [(0, leaf 8457), (1, leaf 8458), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8535), (31, leaf 8579)],
  branch [(0, leaf 8465), (1, leaf 8466), (2, leaf 8467), (3, leaf 8468), (5, leaf 8469), (6, leaf 8470), (7, leaf 8471), (11, leaf 8437), (13, leaf 8472), (14, leaf 8473), (15, leaf 8474), (23, leaf 8475), (31, leaf 8476), (55, leaf 8477), (63, leaf 8478), (119, leaf 8479), (127, leaf 8480), (247, leaf 8481), (255, leaf 8482)],
  branch [(0, leaf 8483), (1, leaf 8484), (2, leaf 8485), (3, leaf 8486), (5, leaf 8487), (6, leaf 8488), (7, leaf 8489), (11, leaf 8490), (13, leaf 8438), (14, leaf 8491), (15, leaf 8492), (23, leaf 8493), (31, leaf 8494), (55, leaf 8495), (63, leaf 8496), (119, leaf 8497), (127, leaf 8480), (247, leaf 8498), (255, leaf 8482)],
  branch [(0, leaf 8465), (1, leaf 8466), (2, leaf 8467), (3, leaf 8468), (5, leaf 8469), (6, leaf 8470), (7, leaf 8471), (11, leaf 8437), (13, leaf 8472), (14, leaf 8473), (15, leaf 8521), (23, leaf 8475), (31, leaf 8522), (55, leaf 8477), (63, leaf 8523), (119, leaf 8479), (127, leaf 8524), (247, leaf 8481), (255, leaf 8525)],
  branch [(0, leaf 8580), (1, leaf 8566), (2, leaf 8569), (3, leaf 8562), (7, leaf 8581), (15, leaf 8582), (31, leaf 8567)],
  branch [(0, leaf 8583), (1, leaf 8458), (2, leaf 8542), (3, leaf 8451), (7, leaf 8543), (15, leaf 8584), (31, leaf 8575)],
  branch [(0, leaf 8585), (1, leaf 8586), (2, leaf 8587), (3, leaf 8588), (5, leaf 8589), (6, leaf 8590), (7, leaf 8591), (11, leaf 8437), (13, leaf 8438), (14, leaf 8439), (15, leaf 8554), (23, leaf 8592), (31, leaf 8556), (55, leaf 8593), (63, leaf 8558), (119, leaf 8594), (127, leaf 8480), (247, leaf 8595), (255, leaf 8482)],
  branch [(0, leaf 8596), (1, leaf 8449), (2, leaf 8450), (3, leaf 8597), (7, leaf 8563), (15, leaf 8474), (31, leaf 8564)],
  branch [(0, leaf 8598), (1, leaf 8599), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8492), (31, leaf 8567)],
  branch [(0, leaf 8600), (1, leaf 8516), (2, leaf 8601), (3, leaf 8517), (7, leaf 8518), (15, leaf 8602)],
  branch [(0, leaf 8541), (1, leaf 8458), (2, leaf 8542), (3, leaf 8451), (7, leaf 8543), (15, leaf 8603), (31, leaf 8579)],
  branch [(0, leaf 8547), (1, leaf 8548), (2, leaf 8549), (3, leaf 8550), (5, leaf 8551), (6, leaf 8552), (7, leaf 8553), (11, leaf 8437), (13, leaf 8438), (14, leaf 8439), (15, leaf 8554), (23, leaf 8555), (31, leaf 8556), (55, leaf 8557), (63, leaf 8558), (119, leaf 8559), (127, leaf 8480), (247, leaf 8560), (255, leaf 8482)],
  branch [(0, leaf 8561), (1, leaf 8449), (2, leaf 8450), (3, leaf 8562), (7, leaf 8563), (15, leaf 8474), (31, leaf 8564)],
  branch [(0, leaf 8565), (1, leaf 8566), (2, leaf 8459), (3, leaf 8460), (7, leaf 8461), (15, leaf 8492), (31, leaf 8567)],
  branch [(0, leaf 8430), (1, leaf 8431), (2, leaf 8432), (3, leaf 8433), (5, leaf 8434), (6, leaf 8435), (7, leaf 8436), (11, leaf 8437), (13, leaf 8438), (14, leaf 8439), (15, leaf 8570), (23, leaf 8441), (31, leaf 8571), (55, leaf 8443), (63, leaf 8572), (119, leaf 8445), (127, leaf 8524), (247, leaf 8447), (255, leaf 8525)],
  branch [(0, leaf 8448), (1, leaf 8449), (2, leaf 8450), (3, leaf 8451), (7, leaf 8563), (15, leaf 8521), (31, leaf 8573)],
  branch [(0, leaf 8604), (1, leaf 8599), (3, leaf 8597), (7, leaf 8605), (15, leaf 8606), (31, leaf 8567), (128, leaf 8607)],
  branch [(0, leaf 8608), (1, leaf 8566), (3, leaf 8562), (7, leaf 8581), (15, leaf 8582), (31, leaf 8567), (128, leaf 8609)],
  branch [(0, leaf 8610), (1, leaf 8458), (3, leaf 8451), (7, leaf 8543), (15, leaf 8584), (31, leaf 8575), (128, leaf 8611)],
  branch [(0, leaf 8612), (1, leaf 8613), (3, leaf 8614), (7, leaf 8615), (23, leaf 8616), (55, leaf 8617), (119, leaf 8618), (127, leaf 8480), (128, leaf 8619), (129, leaf 8620), (131, leaf 8621), (135, leaf 8622), (151, leaf 8623), (183, leaf 8624), (247, branch [(0, leaf 12980), (1, leaf 12981), (2, leaf 12982)]), (255, leaf 8482)],
  branch [(0, leaf 8625), (128, branch [(0, leaf 12983), (1, leaf 12984), (3, leaf 12985), (7, leaf 12986), (15, leaf 12987)]), (129, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 12990), (7, leaf 12991), (15, leaf 12992)]), (130, branch [(0, leaf 12993), (1, leaf 12994), (3, leaf 12995), (7, leaf 12996), (15, leaf 12997)]), (131, branch [(0, leaf 12998), (1, leaf 12989), (3, leaf 12999), (7, leaf 13000), (15, leaf 12992)]), (132, branch [(0, leaf 13001), (1, leaf 13002), (3, leaf 13003), (7, leaf 13004), (15, leaf 13005)]), (133, branch [(0, leaf 12988), (1, leaf 13006), (3, leaf 12990), (7, leaf 12991), (15, leaf 13005)]), (134, branch [(0, leaf 13007), (1, leaf 12994), (3, leaf 12995), (7, leaf 12996), (15, leaf 13005)]), (135, branch [(0, leaf 13008), (1, leaf 13006), (3, leaf 12999), (7, leaf 13009), (15, leaf 13005)]), (136, leaf 8482), (144, branch [(0, leaf 13010), (1, leaf 13011), (3, leaf 13012), (7, leaf 13013)]), (145, leaf 8456), (146, branch [(0, leaf 12993), (1, leaf 13011), (3, leaf 13012), (7, leaf 13013)]), (148, branch [(0, leaf 13001), (1, leaf 13014)]), (150, branch [(0, leaf 13007), (1, leaf 13014)]), (160, branch [(0, leaf 13015), (1, leaf 13016), (3, leaf 13017), (7, leaf 13018)]), (161, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 13019), (7, leaf 13020)]), (162, leaf 8626), (164, branch [(0, leaf 13001), (1, leaf 13002), (3, leaf 13021)]), (165, branch [(0, leaf 12988), (1, leaf 13006), (3, leaf 13021)]), (176, branch [(0, leaf 13010), (1, leaf 13022)]), (180, branch [(0, leaf 13001), (1, leaf 13014)]), (192, branch [(0, leaf 13023), (1, leaf 13024), (3, leaf 13025), (7, leaf 13026)]), (193, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 12990), (7, leaf 13027)]), (194, branch [(0, leaf 12993), (1, leaf 12994), (3, leaf 12995), (7, leaf 13028)]), (195, branch [(0, leaf 12998), (1, leaf 12989), (3, leaf 12999), (7, leaf 13028)]), (196, leaf 8627), (208, branch [(0, leaf 13010), (1, leaf 13011), (3, leaf 13029)]), (210, branch [(0, leaf 12993), (1, leaf 13011), (3, leaf 13029)]), (224, branch [(0, leaf 13015), (1, leaf 13016), (3, leaf 13030)]), (225, branch [(0, leaf 12988), (1, leaf 12989), (3, leaf 13030)]), (240, branch [(0, leaf 13010), (1, leaf 13022)])],
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 8631), (7, leaf 8632), (15, leaf 8633), (31, leaf 8634), (63, leaf 8635), (127, leaf 8636), (255, leaf 8637)],
  branch [(0, leaf 8638), (1, leaf 8639), (2, leaf 8640), (3, leaf 8641), (7, leaf 8642), (15, leaf 8643), (31, leaf 8644), (63, leaf 8645), (127, leaf 8646), (255, branch [(0, leaf 13031), (1, leaf 13032)])],
  branch [(0, leaf 8647), (1, leaf 8648), (2, leaf 8649), (3, leaf 8650), (7, leaf 8651), (15, leaf 8652), (31, leaf 8653), (63, leaf 8654), (127, leaf 8636), (255, leaf 8637)],
  branch [(0, leaf 8655), (1, leaf 8656), (2, leaf 8630), (3, leaf 8657), (7, leaf 8658), (15, leaf 8659), (31, leaf 8660), (63, leaf 8661), (127, leaf 8636), (255, leaf 8637)],
  branch [(0, leaf 8662), (1, leaf 8629), (2, leaf 8663), (3, leaf 8631), (7, leaf 8632), (15, leaf 8633), (31, leaf 8634), (63, leaf 8635), (127, leaf 8636), (255, leaf 8637)],
  branch [(0, leaf 8664), (1, leaf 8665), (2, leaf 8640), (3, leaf 8666), (7, leaf 8667), (15, leaf 8668), (31, leaf 8669)],
  branch [(0, leaf 8670), (1, leaf 8629), (2, leaf 8649), (3, leaf 8631), (7, leaf 8632), (15, leaf 8633), (31, leaf 8671)],
  branch [(0, leaf 8672), (1, leaf 8648), (2, leaf 8630), (3, leaf 8657), (7, leaf 8658), (15, leaf 8659), (31, leaf 8660), (63, leaf 8661), (127, leaf 8636), (255, leaf 8637)],
  branch [(0, leaf 8664), (1, leaf 8673), (2, leaf 8674), (3, leaf 8675), (5, leaf 8676), (6, leaf 8677), (7, leaf 8678), (11, leaf 8679), (15, leaf 8680), (31, leaf 8681), (63, leaf 8682), (127, leaf 8683), (255, branch [(0, leaf 13033), (1, leaf 13034), (3, leaf 13035), (7, leaf 13036)])],
  branch [(0, leaf 8672), (1, leaf 8648), (2, leaf 8630), (3, leaf 8657), (7, leaf 8658), (15, leaf 8684), (31, leaf 8685), (63, leaf 8537), (127, leaf 8686), (255, leaf 8687)],
  branch [(0, leaf 8670), (1, leaf 8629), (2, leaf 8649), (3, leaf 8631), (7, leaf 8632), (15, leaf 8688), (31, leaf 8689)],
  branch [(0, leaf 8628), (1, leaf 8629), (2, leaf 8630), (3, leaf 8631), (7, leaf 8690), (15, leaf 8691), (31, leaf 8692), (63, leaf 8693), (127, leaf 8694), (255, leaf 8695)],
  branch [(0, leaf 8696), (1, leaf 8665), (2, leaf 8697), (3, leaf 8698), (7, leaf 8699), (15, leaf 8700), (31, leaf 8701), (63, leaf 8702), (127, leaf 8703), (255, leaf 8704)],
  branch [(0, leaf 8638), (1, leaf 8639), (2, leaf 8640), (3, leaf 8641), (7, leaf 8642), (15, leaf 8643), (31, leaf 8644), (63, leaf 8645), (127, leaf 8646), (255, branch [(0, leaf 13031), (1, leaf 13032)])],
  branch [(0, leaf 8696), (1, leaf 8705), (2, leaf 8706), (3, leaf 8707), (5, leaf 8676), (7, leaf 8708), (15, leaf 8709), (31, leaf 8710), (63, leaf 8711), (127, leaf 8712), (255, branch [(0, leaf 13037), (1, leaf 13038), (3, leaf 13039)])],
  branch [(0, leaf 6945), (1, leaf 8656), (2, leaf 8663), (3, leaf 8713), (7, leaf 8651), (15, leaf 8714), (31, leaf 8715), (63, leaf 8716), (127, leaf 8636), (255, leaf 8637)],
  branch [(0, leaf 6951), (1, leaf 8648), (2, leaf 8649), (3, leaf 8650), (7, leaf 8717), (15, leaf 8718), (31, leaf 8669)],
  branch [(0, leaf 8719), (1, leaf 8720), (2, leaf 8630), (3, leaf 8657), (7, leaf 8699), (15, leaf 8700), (31, leaf 8721)],
  branch [(0, leaf 8722), (1, leaf 8629), (2, leaf 8723), (3, leaf 8631), (7, leaf 8632), (15, leaf 8633), (31, leaf 8724)],
  branch [(0, leaf 8647), (1, leaf 8648), (2, leaf 8649), (3, leaf 8650), (7, leaf 8725), (15, leaf 8726), (31, leaf 8727), (63, leaf 8728), (127, leaf 8729), (255, leaf 8730)],
  branch [(0, leaf 8655), (1, leaf 8656), (2, leaf 8630), (3, leaf 8657), (7, leaf 8658), (15, leaf 8659), (31, leaf 8660), (63, leaf 8661), (127, leaf 8636), (255, leaf 8637)],
  branch [(0, leaf 8664), (1, leaf 8665), (2, leaf 8640), (3, leaf 8666), (7, leaf 8667), (15, leaf 8668), (31, leaf 8669)],
  branch [(0, leaf 8647), (1, leaf 8648), (2, leaf 8649), (3, leaf 8650), (7, leaf 8651), (15, leaf 8731), (31, leaf 8689)],
  branch [(0, leaf 8655), (1, leaf 8656), (2, leaf 8630), (3, leaf 8657), (7, leaf 8732), (15, leaf 8733), (31, leaf 8734), (63, leaf 8735), (127, leaf 8694), (255, leaf 8695)],
  branch [(0, leaf 8662), (1, leaf 8629), (2, leaf 8663), (3, leaf 8631), (7, leaf 8690), (15, leaf 8691), (31, leaf 8736)],
  branch [(0, leaf 8664), (1, leaf 8665), (2, leaf 8640), (3, leaf 8666), (7, leaf 8667), (15, leaf 8668), (31, leaf 8669)],
  branch [(0, leaf 8672), (1, leaf 8648), (2, leaf 8630), (3, leaf 8657), (7, leaf 8699), (15, leaf 8700), (31, leaf 8701), (63, leaf 8702), (127, leaf 8703), (255, leaf 8704)],
  branch [(0, leaf 8670), (1, leaf 8629), (2, leaf 8649), (3, leaf 8631), (7, leaf 8632), (15, leaf 8737)],
  branch [(0, leaf 8664), (1, leaf 8673), (2, leaf 8738), (3, leaf 8739), (5, leaf 8676), (7, leaf 8740), (15, leaf 8741), (31, leaf 8742), (63, leaf 8743), (127, leaf 8729), (255, leaf 8730)],
  branch [(0, leaf 8672), (1, leaf 8648), (2, leaf 8630), (3, leaf 8657), (7, leaf 8658), (15, leaf 8684), (31, leaf 8685), (63, leaf 8537), (127, leaf 8686), (255, leaf 8687)],
  branch [(0, leaf 8744), (1, leaf 8720), (2, leaf 8723), (3, leaf 8745), (7, leaf 8746), (15, leaf 8747), (31, leaf 8748)],
  branch [(0, leaf 8749), (1, leaf 8656), (2, leaf 8663), (3, leaf 8713), (7, leaf 8750), (15, leaf 8751), (31, leaf 8752)],
  branch [(0, leaf 8753), (1, leaf 8648), (2, leaf 8649), (3, leaf 8650), (7, leaf 8717), (15, leaf 8718), (31, leaf 8669)],
  branch [(0, leaf 6945), (1, leaf 8656), (2, leaf 8663), (3, leaf 8713), (7, leaf 8754), (15, leaf 8755), (31, leaf 8736)],
  branch [(0, leaf 6951), (1, leaf 8648), (2, leaf 8649), (3, leaf 8650), (7, leaf 8717), (15, leaf 8718), (31, leaf 8669)],
  branch [(0, leaf 8719), (1, leaf 8720), (2, leaf 8630), (3, leaf 8657), (7, leaf 8699), (15, leaf 8700), (31, leaf 8721)],
  branch [(0, leaf 8722), (1, leaf 8629), (2, leaf 8723), (3, leaf 8631), (7, leaf 8690), (15, leaf 8756)],
  branch [(0, leaf 8647), (1, leaf 8648), (2, leaf 8649), (3, leaf 8650), (7, leaf 8725), (15, leaf 8726), (31, leaf 8727), (63, leaf 8728), (127, leaf 8729), (255, leaf 8730)],
  branch [(0, leaf 8655), (1, leaf 8656), (2, leaf 8630), (3, leaf 8657), (7, leaf 8732), (15, leaf 8733), (31, leaf 8734), (63, leaf 8735), (127, leaf 8694), (255, leaf 8695)],
  branch [(0, leaf 8664), (1, leaf 8665), (2, leaf 8640), (3, leaf 8666), (7, leaf 8667), (15, leaf 8668), (31, leaf 8669)],
  branch [(0, leaf 8757), (1, leaf 8758), (3, leaf 8759), (7, leaf 8760), (15, leaf 8761), (31, leaf 8748), (128, leaf 8762)],
  branch [(0, leaf 8763), (1, leaf 8720), (3, leaf 8745), (7, leaf 8746), (15, leaf 8747), (31, leaf 8748), (128, leaf 8764)],
  branch [(0, leaf 8765), (1, leaf 8656), (3, leaf 8713), (7, leaf 8750), (15, leaf 8751), (31, leaf 8752), (128, leaf 8766)],
  branch [(0, leaf 8767), (1, leaf 8648), (3, leaf 8650), (7, leaf 8717), (15, leaf 8718), (31, leaf 8669), (128, leaf 8768)],
  branch [(0, leaf 8769), (128, branch [(0, leaf 13040), (1, leaf 13041), (3, leaf 13042), (7, leaf 13043)]), (129, branch [(0, leaf 13044), (1, leaf 13045), (3, leaf 13046), (7, leaf 13047)]), (130, branch [(0, leaf 13048), (1, leaf 13049), (3, leaf 13050), (7, leaf 13051)]), (131, branch [(0, leaf 13052), (1, leaf 13045), (3, leaf 13053), (7, leaf 13051)]), (132, leaf 8704), (136, leaf 8770), (144, branch [(0, leaf 13054), (1, leaf 13055), (3, leaf 13056)]), (145, leaf 8637), (146, branch [(0, leaf 13048), (1, leaf 13057)]), (160, branch [(0, leaf 13058), (1, leaf 13059), (3, leaf 13060)]), (161, branch [(0, leaf 13044), (1, leaf 13045), (3, leaf 13061)]), (162, leaf 8771), (176, branch [(0, leaf 13054), (1, leaf 13055), (3, leaf 13056)]), (192, branch [(0, leaf 13062), (1, leaf 13063), (3, leaf 13064), (7, leaf 13065)]), (193, branch [(0, leaf 13044), (1, leaf 13045), (3, leaf 13046), (7, leaf 13047)]), (194, branch [(0, leaf 13048), (1, leaf 13049), (3, leaf 13050), (7, leaf 13051)]), (195, branch [(0, leaf 13052), (1, leaf 13045), (3, leaf 13053), (7, leaf 13051)]), (208, branch [(0, leaf 13054), (1, leaf 13055), (3, leaf 13056)]), (210, branch [(0, leaf 13048), (1, leaf 13057)]), (224, branch [(0, leaf 13058), (1, leaf 13059), (3, leaf 13066)]), (225, branch [(0, leaf 13044), (1, leaf 13045), (3, leaf 13061)]), (240, branch [(0, leaf 13054), (1, leaf 13055), (3, leaf 13056)])],
  branch [(0, leaf 8772), (1, leaf 8773), (2, leaf 8774), (3, leaf 8775), (5, leaf 8776), (6, leaf 8777), (7, leaf 8778), (11, leaf 8779), (13, leaf 8780), (14, leaf 8781), (15, leaf 8782), (23, leaf 8783), (31, leaf 8784), (55, leaf 8443), (63, leaf 8785), (119, leaf 8786), (127, leaf 8787), (247, leaf 8788), (255, branch [(0, leaf 13067), (1, leaf 13068), (3, leaf 13069), (7, leaf 13070)])],
  branch [(0, leaf 8789), (1, leaf 8790), (2, leaf 8791), (3, leaf 8792), (5, leaf 8793), (6, leaf 8794), (7, leaf 8795), (11, leaf 8796), (13, leaf 8797), (14, leaf 8798), (15, leaf 8799), (23, leaf 8800), (27, leaf 8801), (31, leaf 8802), (55, leaf 8803), (59, leaf 8804), (63, leaf 8805), (119, leaf 8806), (123, leaf 8807), (127, leaf 8808), (247, leaf 8809), (251, leaf 8810), (255, branch [(0, leaf 13071), (1, leaf 13072), (3, leaf 13073), (7, leaf 13074)])],
  branch [(0, leaf 8789), (1, leaf 8811), (2, leaf 8812), (3, leaf 8813), (5, leaf 8793), (6, leaf 8794), (7, leaf 8814), (11, leaf 8815), (13, leaf 8797), (14, leaf 8798), (15, leaf 8799), (23, leaf 8816), (27, leaf 8817), (31, leaf 8802), (55, leaf 8818), (59, leaf 8819), (63, leaf 8805), (119, leaf 8820), (123, leaf 8821), (127, leaf 8808), (247, leaf 8822), (251, leaf 8823), (255, branch [(0, leaf 13071), (1, leaf 13075), (3, leaf 13076), (7, leaf 13077)])],
  branch [(0, leaf 8824), (1, leaf 8825), (2, leaf 8826), (3, leaf 8827), (7, leaf 8828), (15, leaf 8829), (31, leaf 8830), (63, leaf 8831), (127, leaf 8832), (255, branch [(0, leaf 13078), (1, leaf 13079)])],
  branch [(0, leaf 8833), (1, leaf 8834), (2, leaf 8835), (3, leaf 8836), (5, leaf 8837), (6, leaf 8838), (7, leaf 8839), (11, leaf 8840), (13, leaf 8780), (14, leaf 8781), (15, leaf 8782), (23, leaf 8841), (31, leaf 8784), (55, leaf 8842), (63, leaf 8785), (119, leaf 8806), (127, leaf 8787), (247, leaf 8843), (255, branch [(0, leaf 13067), (1, leaf 13080)])],
  branch [(0, leaf 8843), (8, leaf 8844), (9, leaf 8845), (10, leaf 8846), (11, leaf 8847), (15, leaf 8848), (31, leaf 8849), (63, leaf 8850), (127, leaf 8832), (255, branch [(0, leaf 13081), (1, leaf 13079)])],
  branch [(0, leaf 8772), (1, leaf 8773), (2, leaf 8774), (3, leaf 8775), (5, leaf 8776), (6, leaf 8777), (7, leaf 8778), (11, leaf 8779), (13, leaf 8780), (14, leaf 8781), (15, leaf 8782), (23, leaf 8783), (31, leaf 8784), (55, leaf 8443), (63, leaf 8785), (119, leaf 8786), (127, leaf 8787), (247, leaf 8788), (255, branch [(0, leaf 13067), (1, leaf 13082)])],
  branch [(0, leaf 8789), (1, leaf 8851), (2, leaf 8852), (3, leaf 8853), (5, leaf 8793), (6, leaf 8794), (7, leaf 8854), (11, leaf 8855), (13, leaf 8797), (14, leaf 8798), (15, leaf 8799), (23, leaf 8856), (27, leaf 8857), (31, leaf 8802), (55, leaf 8858), (59, leaf 8859), (63, leaf 8805), (119, leaf 8860), (123, leaf 8861), (127, leaf 8808), (247, leaf 8862), (251, leaf 8863), (255, branch [(0, leaf 13071), (1, leaf 13075), (3, leaf 13083)])],
  branch [(0, leaf 8864), (1, leaf 8845), (2, leaf 8865), (3, leaf 8866), (7, leaf 8867), (15, leaf 8829), (31, leaf 8868), (63, leaf 8869), (127, leaf 8832), (255, branch [(0, leaf 13084), (1, leaf 13079)])],
  branch [(0, leaf 8583), (1, leaf 8825), (2, leaf 8826), (3, leaf 8827), (7, leaf 8828), (15, leaf 8870), (31, leaf 8830), (63, leaf 8831), (127, leaf 8832), (255, branch [(0, leaf 13078), (1, leaf 13082)])],
  branch [(0, leaf 8585), (1, leaf 8586), (2, leaf 8587), (3, leaf 8871), (5, leaf 8589), (6, leaf 8590), (7, leaf 8872), (11, leaf 8873), (13, leaf 8780), (14, leaf 8781), (15, leaf 8782), (23, leaf 8874), (31, leaf 8784), (55, leaf 8593), (63, leaf 8785), (119, leaf 8875), (127, leaf 8787), (247, leaf 8876), (255, branch [(0, leaf 13067), (1, leaf 13082)])],
  branch [(0, leaf 8789), (1, leaf 8877), (2, leaf 8878), (3, leaf 8879), (5, leaf 8793), (6, leaf 8794), (7, leaf 8880), (13, leaf 8797), (14, leaf 8798), (15, leaf 8799), (19, leaf 8881), (23, leaf 8882), (31, leaf 8802), (51, leaf 8883), (55, leaf 8884), (63, leaf 8805), (115, leaf 8885), (119, leaf 8886), (127, leaf 8808), (243, branch [(0, leaf 13085), (1, leaf 13086), (3, leaf 13087), (19, leaf 13088), (51, leaf 13089), (115, leaf 13090), (243, leaf 13091), (499, branch [(0, leaf 7391), (1, leaf 7392)]), (503, leaf 13092), (507, leaf 13093)]), (247, branch [(0, leaf 13094), (1, leaf 13095)]), (251, branch [(0, leaf 13085), (1, leaf 13096)]), (255, branch [(0, leaf 13071), (1, leaf 13075), (3, leaf 13083)])],
  branch [(0, leaf 8887), (1, leaf 8888), (3, leaf 8889), (7, leaf 8890), (15, leaf 8870), (31, leaf 8868), (63, leaf 8832), (128, leaf 8891), (191, branch [(0, leaf 13097), (1, leaf 13082)]), (255, branch [(0, leaf 13097), (1, leaf 13082)])],
  branch [(0, leaf 8892), (1, leaf 8893), (3, leaf 8894), (19, leaf 8895), (51, leaf 8896), (115, leaf 8897), (119, leaf 8898), (127, leaf 8787), (128, leaf 8899), (129, leaf 8900), (131, leaf 8901), (147, leaf 8902), (179, leaf 8903), (243, branch [(0, leaf 13098), (1, leaf 13099), (2, leaf 13100)]), (247, branch [(0, leaf 13101), (1, leaf 13102), (2, leaf 13100)]), (251, branch [(0, leaf 13067), (1, leaf 13103)]), (255, branch [(0, leaf 13067), (1, leaf 13082)])],
  branch [(0, leaf 8904), (128, branch [(0, leaf 13104), (1, leaf 13105), (2, leaf 13106), (3, leaf 13107), (7, leaf 13108), (15, leaf 13109), (31, leaf 13110), (63, leaf 13111), (127, leaf 13112), (255, leaf 13113), (511, branch [(0, leaf 7393), (1, leaf 7394)])]), (129, branch [(0, leaf 13114), (1, leaf 13115), (3, leaf 13116), (7, leaf 13117), (15, leaf 13118)]), (130, branch [(0, leaf 13119), (1, leaf 13120), (3, leaf 13121), (7, leaf 13122), (15, leaf 13123)]), (131, branch [(0, leaf 13124), (1, leaf 13115), (3, leaf 13125), (7, leaf 13126), (15, leaf 13118)]), (132, branch [(0, leaf 13127), (1, leaf 13128), (3, leaf 13129), (7, leaf 13130)]), (133, branch [(0, leaf 13114), (1, leaf 13131), (3, leaf 13132), (7, leaf 13130)]), (134, branch [(0, leaf 13133), (1, leaf 13128), (3, leaf 13129), (7, leaf 13130)]), (135, branch [(0, leaf 13134), (1, leaf 13135), (3, leaf 13136), (7, leaf 13130)]), (136, branch [(0, leaf 13137), (1, leaf 13138), (3, leaf 13139), (7, leaf 13140)]), (137, branch [(0, leaf 13114), (1, leaf 13141), (3, leaf 13142), (7, leaf 13140)]), (138, branch [(0, leaf 13119), (1, leaf 13138), (3, leaf 13139), (7, leaf 13140)]), (139, branch [(0, leaf 13124), (1, leaf 13143), (3, leaf 13144), (7, leaf 13140)]), (140, branch [(0, leaf 13127), (1, leaf 13082)]), (141, branch [(0, leaf 13114), (1, leaf 13082)]), (142, branch [(0, leaf 13145), (1, leaf 13082)]), (143, branch [(0, leaf 13146), (1, leaf 13082)]), (144, branch [(0, leaf 13147), (1, leaf 13148), (3, leaf 13149), (7, leaf 13150)]), (145, branch [(0, leaf 13114), (1, leaf 13115), (3, leaf 13116), (7, leaf 13151)]), (146, branch [(0, leaf 13119), (1, leaf 13120), (3, leaf 13121), (7, leaf 13152)]), (147, branch [(0, leaf 13124), (1, leaf 13115), (3, leaf 13153), (7, leaf 13151)]), (148, branch [(0, leaf 13127), (1, leaf 13154)]), (149, branch [(0, leaf 13114), (1, leaf 13154)]), (150, branch [(0, leaf 13133), (1, leaf 13154)]), (151, branch [(0, leaf 13134), (1, leaf 13154)]), (152, branch [(0, leaf 13137), (1, leaf 13155)]), (153, branch [(0, leaf 13114), (1, leaf 13155)]), (154, branch [(0, leaf 13119), (1, leaf 13155)]), (155, branch [(0, leaf 13124), (1, leaf 13155)]), (156, branch [(0, leaf 13127), (1, leaf 13082)]), (157, branch [(0, leaf 13114), (1, leaf 13082)]), (158, branch [(0, leaf 13156), (1, leaf 13082)]), (159, branch [(0, leaf 13157), (1, leaf 13082)]), (160, branch [(0, leaf 13158), (1, leaf 13159), (3, leaf 13160), (7, leaf 13161)]), (161, branch [(0, leaf 13114), (1, leaf 13115), (3, leaf 13162), (7, leaf 13163)]), (162, branch [(0, leaf 13119), (1, leaf 13164), (3, leaf 13165), (7, leaf 13166)]), (163, branch [(0, leaf 13124), (1, leaf 13167), (3, leaf 13168), (7, leaf 13166)]), (164, branch [(0, leaf 13127), (1, leaf 13169)]), (165, branch [(0, leaf 13114), (1, leaf 13169)]), (166, branch [(0, leaf 13133), (1, leaf 13169)]), (167, branch [(0, leaf 13134), (1, leaf 13169)]), (168, branch [(0, leaf 13137), (1, leaf 13170)]), (169, branch [(0, leaf 13114), (1, leaf 13170)]), (170, branch [(0, leaf 13119), (1, leaf 13170)]), (171, branch [(0, leaf 13124), (1, leaf 13170)]), (172, branch [(0, leaf 13127), (1, leaf 13082)]), (173, branch [(0, leaf 13114), (1, leaf 13082)]), (174, branch [(0, leaf 13145), (1, leaf 13082)]), (175, branch [(0, leaf 13146), (1, leaf 13082)]), (176, branch [(0, leaf 13147), (1, leaf 13148), (3, leaf 13149), (7, leaf 13150)]), (177, branch [(0, leaf 13114), (1, leaf 13115), (3, leaf 13171)]), (178, branch [(0, leaf 13119), (1, leaf 13164), (3, leaf 13172)]), (179, branch [(0, leaf 13124), (1, leaf 13167), (3, leaf 13172)]), (180, branch [(0, leaf 13127), (1, leaf 13154)]), (181, branch [(0, leaf 13114), (1, leaf 13154)]), (182, branch [(0, leaf 13133), (1, leaf 13154)]), (183, branch [(0, leaf 13134), (1, leaf 13154)]), (184, branch [(0, leaf 13137), (1, leaf 13155)]), (185, branch [(0, leaf 13114), (1, leaf 13155)]), (186, branch [(0, leaf 13119), (1, leaf 13155)]), (187, branch [(0, leaf 13124), (1, leaf 13155)]), (188, branch [(0, leaf 13127), (1, leaf 13082)]), (189, branch [(0, leaf 13114), (1, leaf 13082)]), (190, branch [(0, leaf 13173), (1, leaf 13082)]), (191, branch [(0, leaf 13174), (1, leaf 13082)]), (192, branch [(0, leaf 13175), (1, leaf 13176), (3, leaf 13177), (7, leaf 13178)]), (193, branch [(0, leaf 13114), (1, leaf 13115), (3, leaf 13116), (7, leaf 13179)]), (194, branch [(0, leaf 13119), (1, leaf 13120), (3, leaf 13121), (7, leaf 13180)]), (195, branch [(0, leaf 13124), (1, leaf 13115), (3, leaf 13125), (7, leaf 13179)]), (196, branch [(0, leaf 13127), (1, leaf 13128), (3, leaf 13181)]), (197, branch [(0, leaf 13114), (1, leaf 13131), (3, leaf 13181)]), (198, branch [(0, leaf 13133), (1, leaf 13128), (3, leaf 13181)]), (199, branch [(0, leaf 13134), (1, leaf 13135), (3, leaf 13181)]), (200, branch [(0, leaf 13137), (1, leaf 13138), (3, leaf 13182)]), (201, branch [(0, leaf 13114), (1, leaf 13141), (3, leaf 13182)]), (202, branch [(0, leaf 13119), (1, leaf 13138), (3, leaf 13182)]), (203, branch [(0, leaf 13124), (1, leaf 13143), (3, leaf 13182)]), (204, branch [(0, leaf 13127), (1, leaf 13082)]), (205, branch [(0, leaf 13114), (1, leaf 13082)]), (206, branch [(0, leaf 13145), (1, leaf 13082)]), (207, branch [(0, leaf 13146), (1, leaf 13082)]), (208, branch [(0, leaf 13147), (1, leaf 13183), (3, leaf 13184), (7, leaf 13185)]), (209, branch [(0, leaf 13114), (1, leaf 13186), (3, leaf 13187), (7, leaf 13185)]), (210, branch [(0, leaf 13119), (1, leaf 13183), (3, leaf 13184), (7, leaf 13185)]), (211, branch [(0, leaf 13124), (1, leaf 13188), (3, leaf 13189), (7, leaf 13185)]), (212, branch [(0, leaf 13127), (1, leaf 13154)]), (213, branch [(0, leaf 13114), (1, leaf 13154)]), (214, branch [(0, leaf 13133), (1, leaf 13154)]), (215, branch [(0, leaf 13134), (1, leaf 13154)]), (216, branch [(0, leaf 13137), (1, leaf 13155)]), (217, branch [(0, leaf 13114), (1, leaf 13155)]), (218, branch [(0, leaf 13119), (1, leaf 13155)]), (219, branch [(0, leaf 13124), (1, leaf 13155)]), (220, branch [(0, leaf 13127), (1, leaf 13082)]), (221, branch [(0, leaf 13114), (1, leaf 13082)]), (222, branch [(0, leaf 13156), (1, leaf 13082)]), (223, branch [(0, leaf 13157), (1, leaf 13082)]), (224, branch [(0, leaf 13158), (1, leaf 13159), (3, leaf 13160), (7, leaf 13161)]), (225, branch [(0, leaf 13114), (1, leaf 13115), (3, leaf 13190)]), (226, branch [(0, leaf 13119), (1, leaf 13164), (3, leaf 13191)]), (227, branch [(0, leaf 13124), (1, leaf 13167), (3, leaf 13191)]), (228, branch [(0, leaf 13127), (1, leaf 13169)]), (229, branch [(0, leaf 13114), (1, leaf 13169)]), (230, branch [(0, leaf 13133), (1, leaf 13169)]), (231, branch [(0, leaf 13134), (1, leaf 13169)]), (232, branch [(0, leaf 13137), (1, leaf 13170)]), (233, branch [(0, leaf 13114), (1, leaf 13170)]), (234, branch [(0, leaf 13119), (1, leaf 13170)]), (235, branch [(0, leaf 13124), (1, leaf 13170)]), (236, branch [(0, leaf 13127), (1, leaf 13082)]), (237, branch [(0, leaf 13114), (1, leaf 13082)]), (238, branch [(0, leaf 13145), (1, leaf 13082)]), (239, branch [(0, leaf 13146), (1, leaf 13082)]), (240, branch [(0, leaf 13147), (1, leaf 13183), (3, leaf 13192)]), (241, branch [(0, leaf 13114), (1, leaf 13186), (3, leaf 13192)]), (242, branch [(0, leaf 13119), (1, leaf 13164), (3, leaf 13172)]), (243, branch [(0, leaf 13124), (1, leaf 13167), (3, leaf 13172)]), (244, branch [(0, leaf 13127), (1, leaf 13154)]), (245, branch [(0, leaf 13114), (1, leaf 13154)]), (246, branch [(0, leaf 13133), (1, leaf 13154)]), (247, branch [(0, leaf 13134), (1, leaf 13154)]), (248, branch [(0, leaf 13137), (1, leaf 13155)]), (249, branch [(0, leaf 13114), (1, leaf 13155)]), (250, branch [(0, leaf 13119), (1, leaf 13155)]), (251, branch [(0, leaf 13124), (1, leaf 13155)]), (252, branch [(0, leaf 13127), (1, leaf 13082)]), (253, branch [(0, leaf 13114), (1, leaf 13082)]), (254, branch [(0, leaf 13120), (2, leaf 13193)]), (255, branch [(0, leaf 13194), (128, leaf 13195), (384, branch [(0, leaf 7395), (1, leaf 7396)]), (385, leaf 13082), (386, leaf 13193), (388, leaf 13196), (392, leaf 13197), (400, leaf 13198), (416, leaf 13199), (448, leaf 13200)])],
  branch [(0, leaf 8905), (1, leaf 8906), (2, leaf 8907), (3, leaf 8908), (7, leaf 8909), (15, leaf 8910), (31, leaf 8911), (63, leaf 8912), (127, leaf 8913), (255, leaf 8914)],
  branch [(0, leaf 8915), (1, leaf 8916), (2, leaf 8917), (3, leaf 7257), (5, leaf 8918), (6, leaf 8919), (7, leaf 8920), (11, leaf 8921), (13, leaf 8922), (14, leaf 8923), (15, leaf 8924), (23, leaf 8925), (31, leaf 8926), (55, leaf 8927), (63, leaf 8928), (119, leaf 8929), (127, leaf 8930), (247, leaf 8931), (255, leaf 8932)],
  branch [(0, leaf 8933), (1, leaf 8934), (2, leaf 8935), (3, leaf 8936), (7, leaf 8937), (15, leaf 8938), (31, leaf 8939)],
  branch [(0, leaf 8940), (1, leaf 8941), (2, leaf 8942), (3, leaf 8943), (5, leaf 8944), (6, leaf 8945), (7, leaf 8946), (11, leaf 8921), (13, leaf 8922), (14, leaf 8923), (15, leaf 8947), (23, leaf 8948), (31, leaf 8949), (55, leaf 8950), (63, leaf 8951), (119, leaf 8952), (127, leaf 8953), (247, leaf 8954), (255, leaf 8955)],
  branch [(0, leaf 8956), (1, leaf 8957), (2, leaf 8958), (3, leaf 8908), (7, leaf 8959), (15, leaf 8960), (31, leaf 8961)],
  branch [(0, leaf 8962), (1, leaf 8906), (2, leaf 8963), (3, leaf 8964), (7, leaf 8965), (15, leaf 8966), (31, leaf 8967), (63, leaf 8968), (127, leaf 8913), (255, leaf 8914)],
  branch [(0, leaf 8969), (1, leaf 8934), (2, leaf 8907), (3, leaf 8936), (7, leaf 8937), (15, leaf 8970), (31, leaf 8971)],
  branch [(0, leaf 8972), (1, leaf 8973), (2, leaf 8974), (3, leaf 8943), (5, leaf 8975), (6, leaf 8976), (7, leaf 8977), (11, leaf 8921), (13, leaf 8978), (14, leaf 8979), (15, leaf 8980), (23, leaf 7297), (31, leaf 8981), (55, leaf 8982), (63, leaf 8983), (119, leaf 8984), (127, leaf 8930), (247, leaf 8985), (255, leaf 8932)],
  branch [(0, leaf 8483), (1, leaf 8986), (2, leaf 8987), (3, leaf 8988), (5, leaf 8989), (6, leaf 8990), (7, leaf 8991), (11, leaf 8992), (13, leaf 8922), (14, leaf 8993), (15, leaf 8994), (23, leaf 8995), (31, leaf 8996), (55, leaf 8997), (63, leaf 8998), (119, leaf 8999), (127, leaf 8930), (247, leaf 9000), (255, leaf 8932)],
  branch [(0, leaf 9001), (1, leaf 9002), (2, leaf 9003), (3, leaf 9004), (5, leaf 9005), (6, leaf 9006), (7, leaf 9007), (11, leaf 9008), (13, leaf 9009), (14, leaf 9010), (15, leaf 8970), (23, leaf 9011), (31, leaf 9012), (55, leaf 9013), (63, leaf 9014), (119, leaf 9015), (127, leaf 8953), (247, leaf 8515), (255, leaf 8955)],
  branch [(0, leaf 8940), (1, leaf 8941), (2, leaf 8942), (3, leaf 7257), (5, leaf 8944), (6, leaf 8945), (7, leaf 8950), (11, leaf 8921), (13, leaf 8922), (14, leaf 8923), (15, leaf 9016), (31, leaf 9017), (63, leaf 9018), (71, leaf 8952), (127, leaf 9019), (199, leaf 9020), (255, leaf 9021)],
  branch [(0, leaf 8972), (1, leaf 9022), (2, leaf 8974), (3, leaf 9023), (5, leaf 9024), (6, leaf 8976), (7, leaf 7297), (13, leaf 8978), (14, leaf 8979), (15, leaf 8960), (31, leaf 9025), (35, leaf 9026), (39, leaf 8982), (63, leaf 9027), (99, leaf 9028), (103, leaf 8984), (127, leaf 8953), (227, leaf 9029), (231, leaf 9030), (255, leaf 8955)],
  branch [(0, leaf 9031), (1, leaf 9032), (2, leaf 8935), (3, leaf 9033), (7, leaf 9034), (15, leaf 9035), (31, leaf 9036)],
  branch [(0, leaf 9037), (1, leaf 8906), (2, leaf 8907), (3, leaf 8908), (7, leaf 8909), (15, leaf 9038), (31, leaf 8971)],
  branch [(0, leaf 9039), (1, leaf 8986), (2, leaf 9040), (3, leaf 8943), (5, leaf 8989), (6, leaf 9041), (7, leaf 9042), (11, leaf 8921), (13, leaf 8922), (14, leaf 8923), (15, leaf 8924), (31, leaf 8926), (63, leaf 8928), (71, leaf 9043), (127, leaf 8930), (199, leaf 9044), (255, leaf 8932)],
  branch [(0, leaf 9045), (1, leaf 8957), (2, leaf 8958), (3, leaf 9046), (7, leaf 8959), (15, leaf 8980), (31, leaf 9047)],
  branch [(0, leaf 9048), (1, leaf 9049), (2, leaf 8963), (3, leaf 8964), (7, leaf 8965), (15, leaf 8994), (31, leaf 9036)],
  branch [(0, leaf 9050), (1, leaf 8934), (2, leaf 9051), (3, leaf 8936), (7, leaf 8937), (15, leaf 9052)],
  branch [(0, leaf 8905), (1, leaf 8906), (2, leaf 8907), (3, leaf 8908), (7, leaf 8909), (15, leaf 9053), (31, leaf 9054)],
  branch [(0, leaf 8915), (1, leaf 8916), (2, leaf 8917), (3, leaf 7257), (5, leaf 8918), (6, leaf 8919), (7, leaf 8927), (11, leaf 8921), (13, leaf 8922), (14, leaf 8923), (15, leaf 8924), (31, leaf 8926), (63, leaf 8928), (71, leaf 8929), (127, leaf 8930), (199, leaf 8931), (255, leaf 8932)],
  branch [(0, leaf 9055), (1, leaf 8957), (2, leaf 8958), (3, leaf 9033), (7, leaf 8959), (15, leaf 8980), (31, leaf 9047)],
  branch [(0, leaf 9056), (1, leaf 9032), (2, leaf 8963), (3, leaf 8964), (7, leaf 8965), (15, leaf 8994), (31, leaf 9036)],
  branch [(0, leaf 8940), (1, leaf 8941), (2, leaf 8942), (3, leaf 9057), (5, leaf 8944), (6, leaf 8945), (7, leaf 8950), (13, leaf 8922), (14, leaf 8923), (15, leaf 8947), (31, leaf 8949), (59, leaf 8921), (63, leaf 8951), (71, leaf 8952), (127, leaf 8953), (199, leaf 8954), (255, leaf 8955)],
  branch [(0, leaf 8956), (1, leaf 8957), (2, leaf 8958), (3, leaf 8908), (7, leaf 8959), (15, leaf 8960), (31, leaf 8961)],
  branch [(0, leaf 9058), (1, leaf 9049), (3, leaf 9046), (7, leaf 9059), (15, leaf 9060), (31, leaf 9036), (128, leaf 9061)],
  branch [(0, leaf 9062), (1, leaf 9032), (3, leaf 9033), (7, leaf 9034), (15, leaf 9035), (31, leaf 9036), (128, leaf 9063)],
  branch [(0, leaf 9064), (1, leaf 8906), (3, leaf 8908), (7, leaf 8909), (15, leaf 9038), (31, leaf 8971), (128, leaf 9065)],
  branch [(0, leaf 9066), (1, leaf 9067), (3, leaf 9028), (7, leaf 9068), (23, leaf 9069), (55, leaf 9070), (119, leaf 9071), (128, leaf 9072), (129, leaf 9073), (131, leaf 9074), (135, leaf 9075), (151, leaf 9076), (183, leaf 9077), (247, branch [(0, leaf 13201), (1, leaf 13202), (2, leaf 13203)]), (255, leaf 8932)],
  branch [(0, leaf 9071), (128, branch [(0, leaf 13204), (1, leaf 13205), (3, leaf 13206), (7, leaf 13207), (15, leaf 13208)]), (129, branch [(0, leaf 13209), (1, leaf 13210), (3, leaf 13211), (7, leaf 13212), (15, leaf 13213)]), (130, branch [(0, leaf 13214), (1, leaf 13215), (3, leaf 13216), (7, leaf 13217), (15, leaf 13218)]), (131, branch [(0, leaf 13219), (1, leaf 13210), (3, leaf 13220), (7, leaf 13221), (15, leaf 13213)]), (132, branch [(0, leaf 13222), (1, leaf 13223), (3, leaf 13224), (7, leaf 13225), (15, leaf 13226)]), (133, branch [(0, leaf 13209), (1, leaf 13227), (3, leaf 13211), (7, leaf 13212), (15, leaf 13226)]), (134, branch [(0, leaf 13228), (1, leaf 13215), (3, leaf 13216), (7, leaf 13217), (15, leaf 13226)]), (135, branch [(0, leaf 13229), (1, leaf 13227), (3, leaf 13220), (7, leaf 13230), (15, leaf 13226)]), (136, leaf 8932), (144, branch [(0, leaf 13231), (1, leaf 13232), (3, leaf 13233), (7, leaf 13234)]), (145, leaf 8914), (146, branch [(0, leaf 13214), (1, leaf 13232), (3, leaf 13233), (7, leaf 13234)]), (148, branch [(0, leaf 13222), (1, leaf 13235)]), (150, branch [(0, leaf 13228), (1, leaf 13235)]), (160, branch [(0, leaf 13236), (1, leaf 13237), (3, leaf 13238), (7, leaf 13239)]), (161, branch [(0, leaf 13209), (1, leaf 13210), (3, leaf 13240), (7, leaf 13241)]), (162, leaf 9078), (164, branch [(0, leaf 13222), (1, leaf 13223), (3, leaf 13242)]), (165, branch [(0, leaf 13209), (1, leaf 13227), (3, leaf 13242)]), (176, branch [(0, leaf 13231), (1, leaf 13243)]), (180, branch [(0, leaf 13222), (1, leaf 13235)]), (192, branch [(0, leaf 13244), (1, leaf 13245), (3, leaf 13246), (7, leaf 13247)]), (193, branch [(0, leaf 13209), (1, leaf 13210), (3, leaf 13211), (7, leaf 13248)]), (194, branch [(0, leaf 13214), (1, leaf 13215), (3, leaf 13216), (7, leaf 13249)]), (195, branch [(0, leaf 13219), (1, leaf 13210), (3, leaf 13220), (7, leaf 13249)]), (196, leaf 9079), (208, branch [(0, leaf 13231), (1, leaf 13232), (3, leaf 13250)]), (210, branch [(0, leaf 13214), (1, leaf 13232), (3, leaf 13250)]), (224, branch [(0, leaf 13236), (1, leaf 13237), (3, leaf 13251)]), (225, branch [(0, leaf 13209), (1, leaf 13210), (3, leaf 13251)]), (240, branch [(0, leaf 13231), (1, leaf 13243)])],
  branch [(0, leaf 9080), (1, leaf 9081), (2, leaf 9082), (3, leaf 9083), (7, leaf 9084), (15, leaf 9085), (31, leaf 9086), (63, leaf 8654), (127, leaf 9087), (255, leaf 9088)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 5 8 (catalog8 i) (roots.getD (i - 1280) (leaf 0))

private theorem checked1280_1284 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1284) :
    checkRoot i = true :=
  checkBlock_sound (start := 1280) (count := 4) (by decide +kernel) i hl hh
private theorem checked1284_1288 (i : Nat) (hl : 1284 ≤ i) (hh : i < 1288) :
    checkRoot i = true :=
  checkBlock_sound (start := 1284) (count := 4) (by decide +kernel) i hl hh
private theorem checked1280_1288 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1288) :
    checkRoot i = true :=
  replay_split checked1280_1284 checked1284_1288 i hl hh
private theorem checked1288_1292 (i : Nat) (hl : 1288 ≤ i) (hh : i < 1292) :
    checkRoot i = true :=
  checkBlock_sound (start := 1288) (count := 4) (by decide +kernel) i hl hh
private theorem checked1292_1296 (i : Nat) (hl : 1292 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  checkBlock_sound (start := 1292) (count := 4) (by decide +kernel) i hl hh
private theorem checked1288_1296 (i : Nat) (hl : 1288 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  replay_split checked1288_1292 checked1292_1296 i hl hh
private theorem checked1280_1296 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1296) :
    checkRoot i = true :=
  replay_split checked1280_1288 checked1288_1296 i hl hh
private theorem checked1296_1300 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1300) :
    checkRoot i = true :=
  checkBlock_sound (start := 1296) (count := 4) (by decide +kernel) i hl hh
private theorem checked1300_1304 (i : Nat) (hl : 1300 ≤ i) (hh : i < 1304) :
    checkRoot i = true :=
  checkBlock_sound (start := 1300) (count := 4) (by decide +kernel) i hl hh
private theorem checked1296_1304 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1304) :
    checkRoot i = true :=
  replay_split checked1296_1300 checked1300_1304 i hl hh
private theorem checked1304_1308 (i : Nat) (hl : 1304 ≤ i) (hh : i < 1308) :
    checkRoot i = true :=
  checkBlock_sound (start := 1304) (count := 4) (by decide +kernel) i hl hh
private theorem checked1308_1312 (i : Nat) (hl : 1308 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  checkBlock_sound (start := 1308) (count := 4) (by decide +kernel) i hl hh
private theorem checked1304_1312 (i : Nat) (hl : 1304 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1304_1308 checked1308_1312 i hl hh
private theorem checked1296_1312 (i : Nat) (hl : 1296 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1296_1304 checked1304_1312 i hl hh
private theorem checked1280_1312 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1312) :
    checkRoot i = true :=
  replay_split checked1280_1296 checked1296_1312 i hl hh
private theorem checked1312_1316 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1316) :
    checkRoot i = true :=
  checkBlock_sound (start := 1312) (count := 4) (by decide +kernel) i hl hh
private theorem checked1316_1320 (i : Nat) (hl : 1316 ≤ i) (hh : i < 1320) :
    checkRoot i = true :=
  checkBlock_sound (start := 1316) (count := 4) (by decide +kernel) i hl hh
private theorem checked1312_1320 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1320) :
    checkRoot i = true :=
  replay_split checked1312_1316 checked1316_1320 i hl hh
private theorem checked1320_1324 (i : Nat) (hl : 1320 ≤ i) (hh : i < 1324) :
    checkRoot i = true :=
  checkBlock_sound (start := 1320) (count := 4) (by decide +kernel) i hl hh
private theorem checked1324_1328 (i : Nat) (hl : 1324 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  checkBlock_sound (start := 1324) (count := 4) (by decide +kernel) i hl hh
private theorem checked1320_1328 (i : Nat) (hl : 1320 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  replay_split checked1320_1324 checked1324_1328 i hl hh
private theorem checked1312_1328 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1328) :
    checkRoot i = true :=
  replay_split checked1312_1320 checked1320_1328 i hl hh
private theorem checked1328_1332 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1332) :
    checkRoot i = true :=
  checkBlock_sound (start := 1328) (count := 4) (by decide +kernel) i hl hh
private theorem checked1332_1336 (i : Nat) (hl : 1332 ≤ i) (hh : i < 1336) :
    checkRoot i = true :=
  checkBlock_sound (start := 1332) (count := 4) (by decide +kernel) i hl hh
private theorem checked1328_1336 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1336) :
    checkRoot i = true :=
  replay_split checked1328_1332 checked1332_1336 i hl hh
private theorem checked1336_1340 (i : Nat) (hl : 1336 ≤ i) (hh : i < 1340) :
    checkRoot i = true :=
  checkBlock_sound (start := 1336) (count := 4) (by decide +kernel) i hl hh
private theorem checked1340_1344 (i : Nat) (hl : 1340 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  checkBlock_sound (start := 1340) (count := 4) (by decide +kernel) i hl hh
private theorem checked1336_1344 (i : Nat) (hl : 1336 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1336_1340 checked1340_1344 i hl hh
private theorem checked1328_1344 (i : Nat) (hl : 1328 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1328_1336 checked1336_1344 i hl hh
private theorem checked1312_1344 (i : Nat) (hl : 1312 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1312_1328 checked1328_1344 i hl hh
private theorem checked1280_1344 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1344) :
    checkRoot i = true :=
  replay_split checked1280_1312 checked1312_1344 i hl hh
private theorem checked1344_1348 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1348) :
    checkRoot i = true :=
  checkBlock_sound (start := 1344) (count := 4) (by decide +kernel) i hl hh
private theorem checked1348_1352 (i : Nat) (hl : 1348 ≤ i) (hh : i < 1352) :
    checkRoot i = true :=
  checkBlock_sound (start := 1348) (count := 4) (by decide +kernel) i hl hh
private theorem checked1344_1352 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1352) :
    checkRoot i = true :=
  replay_split checked1344_1348 checked1348_1352 i hl hh
private theorem checked1352_1356 (i : Nat) (hl : 1352 ≤ i) (hh : i < 1356) :
    checkRoot i = true :=
  checkBlock_sound (start := 1352) (count := 4) (by decide +kernel) i hl hh
private theorem checked1356_1360 (i : Nat) (hl : 1356 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  checkBlock_sound (start := 1356) (count := 4) (by decide +kernel) i hl hh
private theorem checked1352_1360 (i : Nat) (hl : 1352 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  replay_split checked1352_1356 checked1356_1360 i hl hh
private theorem checked1344_1360 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1360) :
    checkRoot i = true :=
  replay_split checked1344_1352 checked1352_1360 i hl hh
private theorem checked1360_1364 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1364) :
    checkRoot i = true :=
  checkBlock_sound (start := 1360) (count := 4) (by decide +kernel) i hl hh
private theorem checked1364_1368 (i : Nat) (hl : 1364 ≤ i) (hh : i < 1368) :
    checkRoot i = true :=
  checkBlock_sound (start := 1364) (count := 4) (by decide +kernel) i hl hh
private theorem checked1360_1368 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1368) :
    checkRoot i = true :=
  replay_split checked1360_1364 checked1364_1368 i hl hh
private theorem checked1368_1372 (i : Nat) (hl : 1368 ≤ i) (hh : i < 1372) :
    checkRoot i = true :=
  checkBlock_sound (start := 1368) (count := 4) (by decide +kernel) i hl hh
private theorem checked1372_1376 (i : Nat) (hl : 1372 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  checkBlock_sound (start := 1372) (count := 4) (by decide +kernel) i hl hh
private theorem checked1368_1376 (i : Nat) (hl : 1368 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1368_1372 checked1372_1376 i hl hh
private theorem checked1360_1376 (i : Nat) (hl : 1360 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1360_1368 checked1368_1376 i hl hh
private theorem checked1344_1376 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1376) :
    checkRoot i = true :=
  replay_split checked1344_1360 checked1360_1376 i hl hh
private theorem checked1376_1380 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1380) :
    checkRoot i = true :=
  checkBlock_sound (start := 1376) (count := 4) (by decide +kernel) i hl hh
private theorem checked1380_1384 (i : Nat) (hl : 1380 ≤ i) (hh : i < 1384) :
    checkRoot i = true :=
  checkBlock_sound (start := 1380) (count := 4) (by decide +kernel) i hl hh
private theorem checked1376_1384 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1384) :
    checkRoot i = true :=
  replay_split checked1376_1380 checked1380_1384 i hl hh
private theorem checked1384_1388 (i : Nat) (hl : 1384 ≤ i) (hh : i < 1388) :
    checkRoot i = true :=
  checkBlock_sound (start := 1384) (count := 4) (by decide +kernel) i hl hh
private theorem checked1388_1392 (i : Nat) (hl : 1388 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  checkBlock_sound (start := 1388) (count := 4) (by decide +kernel) i hl hh
private theorem checked1384_1392 (i : Nat) (hl : 1384 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  replay_split checked1384_1388 checked1388_1392 i hl hh
private theorem checked1376_1392 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1392) :
    checkRoot i = true :=
  replay_split checked1376_1384 checked1384_1392 i hl hh
private theorem checked1392_1396 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1396) :
    checkRoot i = true :=
  checkBlock_sound (start := 1392) (count := 4) (by decide +kernel) i hl hh
private theorem checked1396_1400 (i : Nat) (hl : 1396 ≤ i) (hh : i < 1400) :
    checkRoot i = true :=
  checkBlock_sound (start := 1396) (count := 4) (by decide +kernel) i hl hh
private theorem checked1392_1400 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1400) :
    checkRoot i = true :=
  replay_split checked1392_1396 checked1396_1400 i hl hh
private theorem checked1400_1404 (i : Nat) (hl : 1400 ≤ i) (hh : i < 1404) :
    checkRoot i = true :=
  checkBlock_sound (start := 1400) (count := 4) (by decide +kernel) i hl hh
private theorem checked1404_1408 (i : Nat) (hl : 1404 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  checkBlock_sound (start := 1404) (count := 4) (by decide +kernel) i hl hh
private theorem checked1400_1408 (i : Nat) (hl : 1400 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1400_1404 checked1404_1408 i hl hh
private theorem checked1392_1408 (i : Nat) (hl : 1392 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1392_1400 checked1400_1408 i hl hh
private theorem checked1376_1408 (i : Nat) (hl : 1376 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1376_1392 checked1392_1408 i hl hh
private theorem checked1344_1408 (i : Nat) (hl : 1344 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1344_1376 checked1376_1408 i hl hh
private theorem checked1280_1408 (i : Nat) (hl : 1280 ≤ i) (hh : i < 1408) :
    checkRoot i = true :=
  replay_split checked1280_1344 checked1344_1408 i hl hh

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 1280 ≤ i)
    (hh : i < 1408) : AllExtensions (HasWitness edges) 8 (catalog8 i) 5 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked1280_1408 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaThirteen.TriangleThreeEdges.Roots1280
