/- GID: D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/SignatureProofPart1
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/SignatureProofPart1
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Initial DPLL branches with a slot for the remaining subtree. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CertificateData

/-! The initial branches of the signature certificate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false

namespace D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

set_option maxRecDepth 4096 in
set_option linter.style.longLine.maxLineLength 155 in
private def signatureProofPart1 (tail : DpllTree) : DpllTree :=
  (.units [
    (0, 0, false), (8, 1, false), (16, 2, false), (24, 3, false),
    (32, 4, false), (40, 5, false), (48, 6, false), (56, 7, false),
    (64, 8, false), (72, 9, false), (80, 10, false), (88, 11, false),
    (96, 12, false), (104, 13, false), (112, 14, false), (128, 16, false),
    (136, 17, false), (144, 18, false), (152, 19, false), (160, 20, false),
    (168, 21, false), (176, 22, false), (192, 24, false), (200, 25, false),
    (208, 26, false), (216, 27, false), (256, 32, false), (264, 33, false),
    (272, 34, false), (280, 35, false), (288, 36, false), (296, 37, false),
    (304, 38, false), (312, 39, false), (320, 40, false), (328, 41, false),
    (336, 42, false), (344, 43, false), (384, 48, false), (392, 49, false),
    (400, 50, false), (408, 51, false), (416, 52, false), (448, 56, false),
    (512, 64, false), (520, 65, false), (528, 66, false), (536, 67, false),
    (544, 68, false), (552, 69, false), (560, 70, false), (568, 71, false),
    (576, 72, false), (584, 73, false), (592, 74, false), (600, 75, false),
    (608, 76, false), (640, 80, false), (648, 81, false), (656, 82, false),
    (672, 84, false), (704, 88, false), (768, 96, false), (776, 97, false),
    (784, 98, false), (800, 100, false), (1, 127, true)]
    (.branch 125
    (.units [
      (128227, 28, false), (128235, 29, false), (128355, 44, false), (128363, 45, false),
      (128427, 53, false), (128459, 57, false), (128483, 60, false), (128491, 61, false),
      (128619, 77, false), (128683, 85, false), (128715, 89, false), (128739, 92, false),
      (128747, 93, false), (128811, 101, false), (128835, 104, false), (128843, 105, false),
      (128867, 108, false), (128875, 109, false), (128899, 112, false), (128907, 113, false),
      (128931, 116, false), (128939, 117, false), (128963, 120, false), (128971, 121, false),
      (128995, 124, false), (128124, 15, true), (128188, 23, true), (128252, 31, true),
      (128380, 47, true), (128436, 54, true), (128444, 55, true), (128468, 58, true),
      (128476, 59, true), (128500, 62, true), (128508, 63, true), (128628, 78, true),
      (128636, 79, true), (128668, 83, true), (128692, 86, true), (128700, 87, true),
      (128724, 90, true), (128732, 91, true), (128756, 94, true), (128764, 95, true),
      (128796, 99, true), (128820, 102, true), (128828, 103, true), (128860, 107, true),
      (128884, 110, true), (128892, 111, true), (128924, 115, true), (128948, 118, true),
      (128956, 119, true), (128980, 122, true), (128988, 123, true), (129459, 126, true),
      (28692, 30, false), (45076, 46, false), (106516, 106, false), (114708, 114, false)]
      (.done 1))
    (.branch 126
      (.units [
        (129251, 28, false), (129267, 30, false), (129379, 44, false), (129395, 46, false),
        (129459, 54, false), (129491, 58, false), (129507, 60, false), (129523, 62, false),
        (129651, 78, false), (129715, 86, false), (129747, 90, false), (129763, 92, false),
        (129779, 94, false), (129843, 102, false), (129859, 104, false), (129875, 106, false),
        (129891, 108, false), (129907, 110, false), (129923, 112, false), (129939, 114, false),
        (129955, 116, false), (129971, 118, false), (129987, 120, false), (130003, 122, false),
        (130019, 124, false), (129148, 15, true), (129212, 23, true), (129276, 31, true),
        (129404, 47, true), (129452, 53, true), (129468, 55, true), (129484, 57, true),
        (129500, 59, true), (129516, 61, true), (129532, 63, true), (129644, 77, true),
        (129660, 79, true), (129692, 83, true), (129708, 85, true), (129724, 87, true),
        (129740, 89, true), (129756, 91, true), (129772, 93, true), (129788, 95, true),
        (129820, 99, true), (129836, 101, true), (129852, 103, true), (129884, 107, true),
        (129900, 109, true), (129916, 111, true), (129948, 115, true), (129964, 117, true),
        (129980, 119, true), (129996, 121, true), (130012, 123, true), (28684, 29, false),
        (45068, 45, false), (106508, 105, false), (114700, 113, false)]
        (.done 0))
      (.branch 95
        (.units [
          (97403, 15, false), (97467, 23, false), (97507, 28, false), (97531, 31, false),
          (97899, 77, false), (97907, 78, false), (97915, 79, false), (97947, 83, false),
          (97963, 85, false), (97971, 86, false), (97979, 87, false), (97995, 89, false),
          (98003, 90, false), (98011, 91, false), (98019, 92, false), (98027, 93, false),
          (98035, 94, false), (97756, 59, true), (97772, 61, true), (97780, 62, true),
          (97788, 63, true), (106236, 103, true), (110332, 107, true), (111340, 108, true),
          (112483, 109, true), (113507, 110, true), (114491, 111, true), (119532, 116, true),
          (120739, 117, true), (121763, 118, true), (122683, 119, true), (123628, 120, true),
          (124867, 121, true), (125891, 122, true), (126427, 123, true), (127843, 124, true),
          (28684, 29, false), (28692, 30, false)]
          (.branch 44
          (.units [
            (45068, 45, false), (45076, 46, false), (45180, 47, false), (45284, 60, false),
            (56700, 55, true), (61868, 53, true), (61876, 54, true), (61900, 57, true),
            (61908, 58, true), (8814693, 99, true), (106852, 104, true), (108355, 105, true),
            (109379, 106, true), (10518629, 112, true), (116611, 113, true), (117635, 114, true),
            (118555, 115, true)]
            (.branch 101
            (.units [
              (105260, 102, true)]
              (.done 349))
            (.branch 102
              (.done 320)
              (.done 386))))
          (.units [
            (46435, 45, true), (47459, 46, true), (48483, 47, true), (61795, 60, true)]
            (.branch 112
            (.units [
              (114700, 113, false), (114708, 114, false), (115356, 115, false), (115524, 104, true),
              (118555, 99, false), (118204, 55, true), (54460, 53, true), (55484, 54, true),
              (104220, 101, true), (105244, 102, true), (108355, 105, true), (109379, 106, true)]
              (.branch 57
              (.units [
                (59852, 58, true)]
                (.done 133))
              (.branch 58
                (.done 132)
                (.done 134))))
            (.units [
              (116611, 113, true), (117635, 114, true), (118659, 115, true), (102044, 99, true)]
              (.branch 104
              (.units [
                (106508, 105, false), (106516, 106, false), (9470125, 53, true), (9470133, 54, true),
                (56747, 55, true)]
                (.branch 57
                (.units [
                  (59852, 58, true)]
                  (.branch 101
                  (.units [
                    (105260, 102, true)]
                    (.done 303))
                  (.branch 102
                    (.done 294)
                    (.done 312))))
                (.branch 101
                  (.units [
                    (105260, 102, true)]
                    (.branch 58
                    (.done 302)
                    (.done 304)))
                  (.branch 58
                    (.branch 102
                      (.done 293)
                      (.done 311))
                    (.branch 102
                      (.done 295)
                      (.done 313))))))
              (.units [
                (108355, 105, true), (109379, 106, true)]
                (.branch 55
                (.units [
                  (56747, 53, false), (56755, 54, false)]
                  (.branch 57
                  (.units [
                    (59852, 58, true)]
                    (.branch 101
                    (.units [
                      (105260, 102, true)]
                      (.done 352))
                    (.branch 102
                      (.done 323)
                      (.done 389))))
                  (.branch 101
                    (.units [
                      (105260, 102, true)]
                      (.branch 58
                      (.done 350)
                      (.done 354)))
                    (.branch 58
                      (.branch 102
                        (.done 321)
                        (.done 387))
                      (.branch 102
                        (.done 325)
                        (.done 391))))))
                (.units [
                  (54460, 53, true), (55484, 54, true)]
                  (.branch 57
                  (.units [
                    (59852, 58, true)]
                    (.branch 101
                    (.units [
                      (105260, 102, true)]
                      (.done 353))
                    (.branch 102
                      (.done 324)
                      (.done 390))))
                  (.branch 101
                    (.units [
                      (105260, 102, true)]
                      (.branch 58
                      (.done 351)
                      (.done 355)))
                    (.branch 58
                      (.branch 102
                        (.done 322)
                        (.done 388))
                      (.branch 102
                        (.done 326)
                        (.done 392))))))))))))))
        (.branch 119
          (.units [
            (122043, 23, false), (122283, 53, false), (122291, 54, false), (122299, 55, false),
            (122523, 83, false), (122539, 85, false), (122547, 86, false), (122555, 87, false),
            (122651, 99, false), (122667, 101, false), (122675, 102, false), (122683, 103, false),
            (122755, 112, false), (122779, 115, false), (122787, 116, false), (122795, 117, false),
            (122803, 118, false), (122236, 47, true), (122332, 59, true), (122340, 60, true),
            (122348, 61, true), (122356, 62, true), (122364, 63, true), (122492, 79, true),
            (122596, 92, true), (122604, 93, true), (122612, 94, true), (122724, 108, true),
            (122732, 109, true), (122740, 110, true), (122748, 111, true), (124844, 121, true),
            (125876, 122, true), (126427, 123, true), (127459, 124, true), (114700, 113, false),
            (114708, 114, false)]
            (.branch 104
            (.units [
              (106508, 105, false), (106516, 106, false), (106852, 44, true), (107292, 107, false),
              (12591165, 15, true), (110300, 91, true), (115524, 120, false), (12603461, 28, true),
              (12604485, 29, true), (12605509, 30, true), (123340, 57, true), (123348, 58, true),
              (123596, 89, true), (123604, 90, true), (31867, 31, true), (46435, 45, true),
              (47459, 46, true)]
              (.branch 77
              (.units [
                (80492, 78, true)]
                (.done 46))
              (.branch 78
                (.done 45)
                (.done 47))))
            (.units [
              (108355, 105, true), (109379, 106, true), (110403, 107, true), (123715, 120, true)]
              (.branch 28
              (.units [
                (28684, 29, false), (28692, 30, false), (28860, 31, false), (31867, 15, false),
                (45180, 44, true), (46435, 45, true), (47459, 46, true), (78972, 77, true),
                (79996, 78, true), (93436, 91, true), (91804, 89, true), (92828, 90, true)]
                (.branch 57
                (.units [
                  (59852, 58, true)]
                  (.done 127))
                (.branch 58
                  (.done 124)
                  (.done 130))))
              (.units [
                (29923, 29, true), (30947, 30, true), (31971, 31, true), (23676, 15, true)]
                (.branch 44
                (.units [
                  (45068, 45, false), (45076, 46, false), (10653765, 89, true), (10784837, 90, true),
                  (93899, 91, true)]
                  (.branch 57
                  (.units [
                    (59852, 58, true)]
                    (.branch 77
                    (.units [
                      (80492, 78, true)]
                      (.done 119))
                    (.branch 78
                      (.done 113)
                      (.done 126))))
                  (.branch 77
                    (.units [
                      (80492, 78, true)]
                      (.branch 58
                      (.done 117)
                      (.done 121)))
                    (.branch 58
                      (.branch 78
                        (.done 111)
                        (.done 123))
                      (.branch 78
                        (.done 115)
                        (.done 129))))))
                (.units [
                  (46435, 45, true), (47459, 46, true)]
                  (.branch 91
                  (.units [
                    (93899, 89, false), (93907, 90, false)]
                    (.branch 57
                    (.units [
                      (59852, 58, true)]
                      (.branch 77
                      (.units [
                        (80492, 78, true)]
                        (.done 106))
                      (.branch 78
                        (.done 103)
                        (.done 109))))
                    (.branch 77
                      (.units [
                        (80492, 78, true)]
                        (.branch 58
                        (.done 105)
                        (.done 107)))
                      (.branch 58
                        (.branch 78
                          (.done 102)
                          (.done 108))
                        (.branch 78
                          (.done 104)
                          (.done 110))))))
                  (.units [
                    (91804, 89, true), (92828, 90, true)]
                    (.branch 57
                    (.units [
                      (59852, 58, true)]
                      (.branch 77
                      (.units [
                        (80492, 78, true)]
                        (.done 120))
                      (.branch 78
                        (.done 114)
                        (.done 128))))
                    (.branch 77
                      (.units [
                        (80492, 78, true)]
                        (.branch 58
                        (.done 118)
                        (.done 122)))
                      (.branch 58
                        (.branch 78
                          (.done 112)
                          (.done 125))
                        (.branch 78
                          (.done 116)
                          (.done 131))))))))))))))
          (.branch 111
            (.units [
              (113787, 15, false), (114019, 44, false), (114043, 47, false), (114283, 77, false),
              (114291, 78, false), (114299, 79, false), (114459, 99, false), (114475, 101, false),
              (114483, 102, false), (114491, 103, false), (114499, 104, false), (114523, 107, false),
              (114531, 108, false), (114539, 109, false), (114547, 110, false), (114108, 55, true),
              (114140, 59, true), (114156, 61, true), (114164, 62, true), (114172, 63, true),
              (114364, 87, true), (114396, 91, true), (114404, 92, true), (114412, 93, true),
              (114420, 94, true), (119612, 116, true), (120739, 117, true), (121763, 118, true),
              (124780, 121, true), (125812, 122, true), (126427, 123, true), (127715, 124, true),
              (45068, 45, false), (45076, 46, false), (106508, 105, false), (106516, 106, false)]
              (.branch 28
              (.units [
                (28684, 29, false), (28692, 30, false), (28796, 31, false), (31931, 23, false),
                (45284, 60, false), (54460, 53, true), (55484, 54, true), (61900, 57, true),
                (61908, 58, true), (85180, 83, true), (87228, 85, true), (88252, 86, true),
                (12599357, 112, true), (116611, 113, true), (117635, 114, true), (118427, 115, true),
                (123779, 120, true)]
                (.branch 89
                (.units [
                  (92876, 90, true)]
                  (.done 248))
                (.branch 90
                  (.done 220)
                  (.done 276))))
              (.units [
                (29923, 29, true), (30947, 30, true), (31971, 31, true), (61667, 60, true),
                (23676, 23, true)]
                (.branch 112
                (.units [
                  (114700, 113, false), (114708, 114, false), (115484, 115, false), (115524, 120, false),
                  (118427, 83, false), (123340, 57, true), (123348, 58, true), (123596, 89, true),
                  (123604, 90, true), (87708, 85, true), (88732, 86, true)]
                  (.branch 53
                  (.units [
                    (55724, 54, true)]
                    (.done 53))
                  (.branch 54
                    (.done 52)
                    (.done 54))))
                (.units [
                  (116611, 113, true), (117635, 114, true), (118659, 115, true), (123779, 120, true),
                  (102044, 83, true)]
                  (.branch 53
                  (.units [
                    (55724, 54, true)]
                    (.branch 57
                    (.units [
                      (59852, 58, true)]
                      (.branch 85
                      (.units [
                        (88748, 86, true)]
                        (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.done 243))
                        (.branch 90
                          (.done 215)
                          (.done 271))))
                      (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 86
                          (.done 234)
                          (.done 253)))
                        (.branch 86
                          (.branch 90
                            (.done 206)
                            (.done 262))
                          (.branch 90
                            (.done 225)
                            (.done 281))))))
                    (.branch 85
                      (.units [
                        (88748, 86, true)]
                        (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 58
                          (.done 240)
                          (.done 246)))
                        (.branch 58
                          (.branch 90
                            (.done 212)
                            (.done 268))
                          (.branch 90
                            (.done 218)
                            (.done 274)))))
                      (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 58
                          (.branch 86
                            (.done 231)
                            (.done 250))
                          (.branch 86
                            (.done 237)
                            (.done 256))))
                        (.branch 58
                          (.branch 86
                            (.branch 90
                              (.done 203)
                              (.done 259))
                            (.branch 90
                              (.done 222)
                              (.done 278)))
                          (.branch 86
                            (.branch 90
                              (.done 209)
                              (.done 265))
                            (.branch 90
                              (.done 228)
                              (.done 284))))))))
                  (.branch 57
                    (.units [
                      (59852, 58, true)]
                      (.branch 85
                      (.units [
                        (88748, 86, true)]
                        (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 54
                          (.done 242)
                          (.done 244)))
                        (.branch 54
                          (.branch 90
                            (.done 214)
                            (.done 270))
                          (.branch 90
                            (.done 216)
                            (.done 272)))))
                      (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 54
                          (.branch 86
                            (.done 233)
                            (.done 252))
                          (.branch 86
                            (.done 235)
                            (.done 254))))
                        (.branch 54
                          (.branch 86
                            (.branch 90
                              (.done 205)
                              (.done 261))
                            (.branch 90
                              (.done 224)
                              (.done 280)))
                          (.branch 86
                            (.branch 90
                              (.done 207)
                              (.done 263))
                            (.branch 90
                              (.done 226)
                              (.done 282)))))))
                    (.branch 85
                      (.units [
                        (88748, 86, true)]
                        (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 54
                          (.branch 58
                            (.done 239)
                            (.done 245))
                          (.branch 58
                            (.done 241)
                            (.done 247))))
                        (.branch 54
                          (.branch 58
                            (.branch 90
                              (.done 211)
                              (.done 267))
                            (.branch 90
                              (.done 217)
                              (.done 273)))
                          (.branch 58
                            (.branch 90
                              (.done 213)
                              (.done 269))
                            (.branch 90
                              (.done 219)
                              (.done 275))))))
                      (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 54
                          (.branch 58
                            (.branch 86
                              (.done 230)
                              (.done 249))
                            (.branch 86
                              (.done 236)
                              (.done 255)))
                          (.branch 58
                            (.branch 86
                              (.done 232)
                              (.done 251))
                            (.branch 86
                              (.done 238)
                              (.done 257)))))
                        (.branch 54
                          (.branch 58
                            (.branch 86
                              (.branch 90
                                (.done 202)
                                (.done 258))
                              (.branch 90
                                (.done 221)
                                (.done 277)))
                            (.branch 86
                              (.branch 90
                                (.done 208)
                                (.done 264))
                              (.branch 90
                                (.done 227)
                                (.done 283))))
                          (.branch 58
                            (.branch 86
                              (.branch 90
                                (.done 204)
                                (.done 260))
                              (.branch 90
                                (.done 223)
                                (.done 279)))
                            (.branch 86
                              (.branch 90
                                (.done 210)
                                (.done 266))
                              (.branch 90
                                (.done 229)
                                (.done 285))))))))))))))
            (.branch 63
              (.units [
                (64635, 15, false), (64699, 23, false), (64763, 31, false), (64867, 44, false),
                (64891, 47, false), (64939, 53, false), (64947, 54, false), (64955, 55, false),
                (64971, 57, false), (64979, 58, false), (64987, 59, false), (64995, 60, false),
                (65003, 61, false), (65011, 62, false), (93436, 91, true), (95356, 93, true),
                (96380, 94, true), (105852, 103, true), (109948, 107, true), (111740, 109, true),
                (112764, 110, true), (118204, 115, true), (119228, 116, true), (120739, 117, true),
                (121763, 118, true), (123372, 120, true), (124867, 121, true), (125891, 122, true),
                (126683, 123, true), (127907, 124, true), (31971, 28, false), (31979, 29, false),
                (31987, 30, false), (45068, 45, false), (45076, 46, false)]
                (.branch 104
                (.units [
                  (106508, 105, false), (106516, 106, false), (106852, 108, false), (8429725, 83, true),
                  (8429741, 85, true), (8429749, 86, true), (107292, 99, true), (111212, 77, true),
                  (111220, 78, true), (111228, 79, true), (111332, 92, true), (111404, 101, true),
                  (111412, 102, true), (115524, 112, true), (116611, 113, true), (117635, 114, true),
                  (89755, 87, true)]
                  (.branch 89
                  (.units [
                    (92876, 90, true)]
                    (.done 288))
                  (.branch 90
                    (.done 286)
                    (.done 291))))
                (.units [
                  (108355, 105, true), (109379, 106, true), (111427, 108, true)]
                  (.branch 112
                  (.units [
                    (114700, 113, false), (114708, 114, false), (8437869, 77, true), (8437877, 78, true),
                    (115356, 83, true), (10518629, 92, true), (115484, 99, true), (81515, 79, true),
                    (89755, 87, true), (87228, 85, true), (88252, 86, true)]
                    (.branch 89
                    (.units [
                      (92876, 90, true)]
                      (.branch 101
                      (.units [
                        (105260, 102, true)]
                        (.done 188))
                      (.branch 102
                        (.done 179)
                        (.done 197))))
                    (.branch 101
                      (.units [
                        (105260, 102, true)]
                        (.branch 90
                        (.done 185)
                        (.done 191)))
                      (.branch 90
                        (.branch 102
                          (.done 176)
                          (.done 194))
                        (.branch 102
                          (.done 182)
                          (.done 200))))))
                  (.units [
                    (116611, 113, true), (117635, 114, true)]
                    (.branch 87
                    (.units [
                      (89755, 83, false), (89771, 85, false), (89779, 86, false), (89724, 79, true),
                      (91804, 89, true), (92828, 90, true), (10498077, 92, true), (102044, 99, true),
                      (78972, 77, true), (79996, 78, true)]
                      (.branch 101
                      (.units [
                        (105260, 102, true)]
                        (.done 366))
                      (.branch 102
                        (.done 337)
                        (.done 403))))
                    (.units [
                      (85180, 83, true), (87228, 85, true), (88252, 86, true)]
                      (.branch 79
                      (.units [
                        (81515, 77, false), (81523, 78, false), (94828, 92, true), (8814693, 99, true)]
                        (.branch 89
                        (.units [
                          (92876, 90, true)]
                          (.branch 101
                          (.units [
                            (105260, 102, true)]
                            (.done 362))
                          (.branch 102
                            (.done 333)
                            (.done 399))))
                        (.branch 101
                          (.units [
                            (105260, 102, true)]
                            (.branch 90
                            (.done 358)
                            (.done 374)))
                          (.branch 90
                            (.branch 102
                              (.done 329)
                              (.done 395))
                            (.branch 102
                              (.done 345)
                              (.done 411))))))
                      (.units [
                        (78972, 77, true), (79996, 78, true)]
                        (.branch 89
                        (.units [
                          (92876, 90, true), (94924, 92, true)]
                          (.branch 99
                          (.units [
                            (104220, 101, true), (105244, 102, true)]
                            (.done 382))
                          (.branch 101
                            (.units [
                              (105260, 102, true)]
                              (.done 364))
                            (.branch 102
                              (.done 335)
                              (.done 401)))))
                        (.branch 99
                          (.units [
                            (104220, 101, true), (105244, 102, true)]
                            (.branch 90
                            (.units [
                              (94932, 92, true)]
                              (.done 380))
                            (.branch 92
                              (.done 378)
                              (.done 384))))
                          (.branch 90
                            (.units [
                              (94932, 92, true)]
                              (.branch 101
                              (.units [
                                (105260, 102, true)]
                                (.done 360))
                              (.branch 102
                                (.done 331)
                                (.done 397))))
                            (.branch 101
                              (.units [
                                (105260, 102, true)]
                                (.branch 92
                                (.done 356)
                                (.done 376)))
                              (.branch 92
                                (.branch 102
                                  (.done 327)
                                  (.done 393))
                                (.branch 102
                                  (.done 347)
                                  (.done 413))))))))))))))))
              (.branch 123
                (.units [
                  (126411, 57, false), (126419, 58, false), (126427, 59, false), (126619, 83, false),
                  (126667, 89, false), (126675, 90, false), (126683, 91, false), (126747, 99, false),
                  (126787, 104, false), (126811, 107, false), (126875, 115, false), (126915, 120, false),
                  (126923, 121, false), (126931, 122, false), (126204, 31, true), (126332, 47, true),
                  (126396, 55, true), (126436, 60, true), (126444, 61, true), (126452, 62, true),
                  (126588, 79, true), (126692, 92, true), (126700, 93, true), (126708, 94, true),
                  (126828, 109, true), (126836, 110, true), (126892, 117, true), (126900, 118, true),
                  (127459, 124, true), (106508, 105, false), (106516, 106, false), (118659, 112, false),
                  (118667, 113, false), (118675, 114, false)]
                  (.branch 28
                  (.units [
                    (28684, 29, false), (28692, 30, false), (28796, 15, true), (28860, 23, true),
                    (45284, 44, true), (46435, 45, true), (47459, 46, true), (89275, 87, true),
                    (110947, 108, true), (12603461, 116, true), (12738597, 101, true), (12869669, 102, true),
                    (87708, 85, true), (88732, 86, true), (106283, 103, true)]
                    (.branch 53
                    (.units [
                      (55724, 54, true)]
                      (.branch 77
                      (.units [
                        (80492, 78, true)]
                        (.done 32))
                      (.branch 78
                        (.done 26)
                        (.done 39))))
                    (.branch 77
                      (.units [
                        (80492, 78, true)]
                        (.branch 54
                        (.done 30)
                        (.done 34)))
                      (.branch 54
                        (.branch 78
                          (.done 24)
                          (.done 36))
                        (.branch 78
                          (.done 28)
                          (.done 42))))))
                  (.units [
                    (29923, 29, true), (30947, 30, true)]
                    (.branch 44
                    (.units [
                      (45068, 45, false), (45076, 46, false), (45180, 15, true), (5262373, 23, true),
                      (89275, 87, true), (106852, 108, false), (111212, 77, true), (111220, 78, true),
                      (111404, 101, true), (111412, 102, true), (111420, 103, true), (119652, 116, true),
                      (10657829, 85, true), (10788901, 86, true)]
                      (.branch 53
                      (.units [
                        (55724, 54, true)]
                        (.done 10))
                      (.branch 54
                        (.done 9)
                        (.done 11))))
                    (.units [
                      (46435, 45, true), (47459, 46, true), (110947, 108, true)]
                      (.branch 87
                      (.units [
                        (89275, 23, false), (89771, 85, false), (89779, 86, false), (106172, 103, true),
                        (119468, 116, true), (23676, 15, true), (54460, 53, true), (55484, 54, true),
                        (104220, 101, true), (105244, 102, true)]
                        (.branch 77
                        (.units [
                          (80492, 78, true)]
                          (.done 22))
                        (.branch 78
                          (.done 21)
                          (.done 23))))
                      (.units [
                        (85180, 23, true), (87708, 85, true), (88732, 86, true)]
                        (.branch 103
                        (.units [
                          (106283, 101, false), (106291, 102, false), (12591165, 15, true), (119596, 116, true)]
                          (.branch 53
                          (.units [
                            (55724, 54, true)]
                            (.branch 77
                            (.units [
                              (80492, 78, true)]
                              (.done 16))
                            (.branch 78
                              (.done 13)
                              (.done 19))))
                          (.branch 77
                            (.units [
                              (80492, 78, true)]
                              (.branch 54
                              (.done 15)
                              (.done 17)))
                            (.branch 54
                              (.branch 78
                                (.done 12)
                                (.done 18))
                              (.branch 78
                                (.done 14)
                                (.done 20))))))
                        (.units [
                          (104220, 101, true), (105244, 102, true)]
                          (.branch 15
                          (.units [
                            (78972, 77, true), (79996, 78, true)]
                            (.branch 53
                            (.units [
                              (55724, 54, true), (119212, 116, true)]
                              (.done 40))
                            (.branch 54
                              (.units [
                                (119220, 116, true)]
                                (.done 37))
                              (.branch 116
                                (.done 7)
                                (.done 43)))))
                          (.branch 53
                            (.units [
                              (55724, 54, true), (119212, 116, true)]
                              (.branch 77
                              (.units [
                                (80492, 78, true)]
                                (.done 33))
                              (.branch 78
                                (.done 27)
                                (.done 41))))
                            (.branch 54
                              (.units [
                                (119220, 116, true)]
                                (.branch 77
                                (.units [
                                  (80492, 78, true)]
                                  (.done 31))
                                (.branch 78
                                  (.done 25)
                                  (.done 38))))
                              (.branch 77
                                (.units [
                                  (80492, 78, true)]
                                  (.branch 116
                                  (.done 6)
                                  (.done 35)))
                                (.branch 78
                                  (.branch 116
                                    (.done 5)
                                    (.done 29))
                                  (.branch 116
                                    (.done 8)
                                    (.done 44))))))))))))))))
                tail))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
