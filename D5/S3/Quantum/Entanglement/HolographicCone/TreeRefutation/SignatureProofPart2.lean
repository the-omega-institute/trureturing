/- GID: D5/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/SignatureProofPart2
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/TreeRefutation/SignatureProofPart2
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: The remaining DPLL subtree beginning with coalition mask 124. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.CertificateData

/-! The final branches of the signature certificate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false

namespace D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

set_option maxRecDepth 4096 in
set_option linter.style.longLine.maxLineLength 155 in
private def signatureProofPart2 : DpllTree :=
  (.branch 124
                  (.units [
                    (127203, 28, false), (127331, 44, false), (127459, 60, false), (127715, 92, false),
                    (127811, 104, false), (127843, 108, false), (127875, 112, false), (127907, 116, false),
                    (127939, 120, false), (127404, 53, true), (127412, 54, true), (127420, 55, true),
                    (127436, 57, true), (127444, 58, true), (127452, 59, true), (127468, 61, true),
                    (127476, 62, true), (127596, 77, true), (127604, 78, true), (127612, 79, true),
                    (127660, 85, true), (127668, 86, true), (127676, 87, true), (127692, 89, true),
                    (127700, 90, true), (127708, 91, true), (127724, 93, true), (127732, 94, true),
                    (127788, 101, true), (127796, 102, true), (127804, 103, true), (127852, 109, true),
                    (127860, 110, true), (127916, 117, true), (127924, 118, true), (127948, 121, true),
                    (127956, 122, true), (28684, 29, false), (28692, 30, false), (45068, 45, false),
                    (45076, 46, false), (106508, 105, false), (106516, 106, false), (114700, 113, false),
                    (114708, 114, false)]
                    (.branch 15
                    (.units [
                      (28796, 31, false), (31931, 23, false), (45180, 47, false), (85180, 83, true),
                      (109948, 107, true), (12595229, 99, true), (118427, 115, true)]
                      (.done 3))
                    (.units [
                      (31867, 31, true), (48251, 47, true), (28860, 23, true)]
                      (.branch 99
                      (.units [
                        (107292, 107, false), (115484, 115, false), (118427, 83, false)]
                        (.done 2))
                      (.units [
                        (110363, 107, true), (118555, 115, true), (115356, 83, true)]
                        (.done 4))))))
                  (.branch 93
                    (.units [
                      (95467, 29, false), (95851, 77, false), (95915, 85, false), (95947, 89, false),
                      (95971, 92, false), (95356, 15, true), (95420, 23, true), (95484, 31, true),
                      (95724, 61, true), (95860, 78, true), (95868, 79, true), (95900, 83, true),
                      (95924, 86, true), (95932, 87, true), (95956, 90, true), (95964, 91, true),
                      (96883, 94, true), (111332, 108, true), (112483, 109, true), (113267, 110, true),
                      (118427, 115, true), (119524, 116, true), (120739, 117, true), (121523, 118, true),
                      (123620, 120, true), (124867, 121, true), (125651, 122, true), (85346, 44, false),
                      (106682, 104, false), (114810, 112, false), (29923, 28, false), (45068, 45, false),
                      (45076, 46, false), (45284, 60, false), (48251, 47, true), (56507, 55, true),
                      (61868, 53, true), (61900, 57, true), (61916, 59, true), (106508, 105, false),
                      (106516, 106, false)]
                      (.fail 106852))
                    (.branch 118
                      (.units [
                        (121267, 54, false), (121523, 86, false), (121651, 102, false), (121747, 114, false),
                        (121763, 116, false), (121020, 23, true), (121260, 53, true), (121276, 55, true),
                        (121316, 60, true), (121324, 61, true), (121332, 62, true), (121500, 83, true),
                        (121516, 85, true), (121532, 87, true), (121572, 92, true), (121588, 94, true),
                        (121628, 99, true), (121644, 101, true), (121660, 103, true), (121700, 108, true),
                        (121708, 109, true), (121716, 110, true), (121756, 115, true), (121772, 117, true),
                        (125876, 122, true), (85346, 44, false), (101602, 28, false), (106682, 104, false),
                        (28684, 29, false), (28692, 30, false), (31931, 31, true), (45068, 45, false),
                        (45076, 46, false)]
                        (.fail 45284))
                      (.branch 94
                        (.units [
                          (96499, 30, false), (96883, 78, false), (96947, 86, false), (96979, 90, false),
                          (96995, 92, false), (96380, 15, true), (96444, 23, true), (96508, 31, true),
                          (96756, 62, true), (96876, 77, true), (96892, 79, true), (96924, 83, true),
                          (96940, 85, true), (96956, 87, true), (96972, 89, true), (96988, 91, true),
                          (111332, 108, true), (112235, 109, true), (113507, 110, true), (118427, 115, true),
                          (119476, 116, true), (120491, 117, true), (123620, 120, true), (124619, 121, true),
                          (125891, 122, true), (85346, 44, false), (106682, 104, false), (114810, 112, false),
                          (30947, 28, false), (45068, 45, false), (45076, 46, false), (45284, 60, false),
                          (48251, 47, true), (56507, 55, true), (61876, 54, true), (61908, 58, true),
                          (61916, 59, true), (106508, 105, false), (106516, 106, false)]
                          (.fail 106852))
                        (.branch 117
                          (.units [
                            (120235, 53, false), (120491, 85, false), (120619, 101, false), (120715, 113, false),
                            (120739, 116, false), (119996, 23, true), (120244, 54, true), (120252, 55, true),
                            (120292, 60, true), (120300, 61, true), (120308, 62, true), (120476, 83, true),
                            (120500, 86, true), (120508, 87, true), (120548, 92, true), (120604, 99, true),
                            (120628, 102, true), (120636, 103, true), (120676, 108, true), (120684, 109, true),
                            (120692, 110, true), (120732, 115, true), (124844, 121, true), (85346, 44, false),
                            (101602, 28, false), (106682, 104, false), (28684, 29, false), (28692, 30, false),
                            (31931, 31, true), (45068, 45, false), (45076, 46, false)]
                            (.fail 45284))
                          (.branch 28
                            (.units [
                              (28684, 29, false), (28692, 30, false)]
                              (.branch 112
                              (.units [
                                (114700, 113, false), (114708, 114, false), (12599397, 108, true), (12599405, 109, true),
                                (12599413, 110, true)]
                                (.branch 44
                                (.units [
                                  (45068, 45, false), (45076, 46, false), (45284, 60, false), (61884, 55, true),
                                  (61916, 59, true), (106852, 104, true), (108355, 105, true), (109379, 106, true),
                                  (110403, 107, true), (10518629, 92, true), (119268, 116, true), (123715, 120, true),
                                  (124747, 121, true), (125779, 122, true), (106682, 23, false), (28860, 31, false),
                                  (31867, 15, false), (45180, 47, false), (54460, 53, true), (55484, 54, true),
                                  (62891, 61, true), (63923, 62, true), (93436, 91, true), (105852, 103, true),
                                  (61900, 57, true), (61908, 58, true)]
                                  (.branch 83
                                  (.units [
                                    (85180, 87, false), (8798309, 79, true), (89771, 85, false), (89779, 86, false),
                                    (91804, 89, true), (92828, 90, true), (115356, 115, false), (118555, 99, false),
                                    (78972, 77, true), (79996, 78, true), (104220, 101, true), (105244, 102, true)]
                                    (.done 165))
                                  (.units [
                                    (89755, 87, true), (118427, 115, true), (87228, 85, true), (88252, 86, true),
                                    (115484, 99, true)]
                                    (.branch 79
                                    (.units [
                                      (81515, 77, false), (81523, 78, false)]
                                      (.branch 89
                                      (.units [
                                        (92876, 90, true)]
                                        (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.done 187))
                                        (.branch 102
                                          (.done 178)
                                          (.done 196))))
                                      (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.branch 90
                                          (.done 184)
                                          (.done 190)))
                                        (.branch 90
                                          (.branch 102
                                            (.done 175)
                                            (.done 193))
                                          (.branch 102
                                            (.done 181)
                                            (.done 199))))))
                                    (.units [
                                      (78972, 77, true), (79996, 78, true)]
                                      (.branch 89
                                      (.units [
                                        (92876, 90, true)]
                                        (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.done 189))
                                        (.branch 102
                                          (.done 180)
                                          (.done 198))))
                                      (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.branch 90
                                          (.done 186)
                                          (.done 192)))
                                        (.branch 90
                                          (.branch 102
                                            (.done 177)
                                            (.done 195))
                                          (.branch 102
                                            (.done 183)
                                            (.done 201))))))))))
                                (.units [
                                  (85346, 83, false), (46435, 45, true), (47459, 46, true), (48483, 47, true),
                                  (61795, 60, true), (62827, 61, true), (63859, 62, true), (8798309, 79, true),
                                  (115356, 115, false), (118555, 99, false), (118204, 55, true), (118236, 59, true),
                                  (124572, 121, true), (125596, 122, true)]
                                  (.branch 104
                                  (.units [
                                    (106508, 105, false), (106516, 106, false), (107292, 107, false), (110300, 91, true),
                                    (115524, 120, false), (12603461, 116, true), (123340, 57, true), (123348, 58, true),
                                    (123596, 89, true), (123604, 90, true), (123620, 92, true)]
                                    (.branch 23
                                    (.units [
                                      (28860, 31, false), (31867, 15, false), (54460, 53, true), (55484, 54, true),
                                      (78972, 77, true), (79996, 78, true), (85180, 87, false), (89771, 85, false),
                                      (89779, 86, false), (106172, 103, true), (104220, 101, true), (105244, 102, true)]
                                      (.done 79))
                                    (.units [
                                      (31931, 31, true), (89275, 87, true), (28796, 15, true), (87708, 85, true),
                                      (88732, 86, true)]
                                      (.branch 103
                                      (.units [
                                        (106283, 101, false), (106291, 102, false)]
                                        (.branch 53
                                        (.units [
                                          (55724, 54, true)]
                                          (.branch 77
                                          (.units [
                                            (80492, 78, true)]
                                            (.done 67))
                                          (.branch 78
                                            (.done 61)
                                            (.done 73))))
                                        (.branch 77
                                          (.units [
                                            (80492, 78, true)]
                                            (.branch 54
                                            (.done 65)
                                            (.done 69)))
                                          (.branch 54
                                            (.branch 78
                                              (.done 59)
                                              (.done 71))
                                            (.branch 78
                                              (.done 63)
                                              (.done 75))))))
                                      (.units [
                                        (104220, 101, true), (105244, 102, true)]
                                        (.branch 53
                                        (.units [
                                          (55724, 54, true)]
                                          (.branch 77
                                          (.units [
                                            (80492, 78, true)]
                                            (.done 89))
                                          (.branch 78
                                            (.done 83)
                                            (.done 96))))
                                        (.branch 77
                                          (.units [
                                            (80492, 78, true)]
                                            (.branch 54
                                            (.done 87)
                                            (.done 91)))
                                          (.branch 54
                                            (.branch 78
                                              (.done 81)
                                              (.done 93))
                                            (.branch 78
                                              (.done 85)
                                              (.done 99))))))))))
                                  (.units [
                                    (106682, 23, false), (28860, 31, false), (31867, 15, false), (54460, 53, true),
                                    (55484, 54, true), (78972, 77, true), (79996, 78, true), (85180, 87, false),
                                    (89771, 85, false), (89779, 86, false), (93436, 91, true), (10498077, 92, true),
                                    (106172, 103, true), (108355, 105, true), (109379, 106, true), (110403, 107, true),
                                    (119468, 116, true), (123715, 120, true), (91804, 89, true), (92828, 90, true),
                                    (104220, 101, true), (105244, 102, true)]
                                    (.branch 57
                                    (.units [
                                      (59852, 58, true)]
                                      (.done 170))
                                    (.branch 58
                                      (.done 167)
                                      (.done 173))))))))
                              (.units [
                                (114810, 15, false), (28796, 31, false), (31931, 23, false), (60668, 59, true),
                                (62588, 61, true), (63612, 62, true), (93436, 91, true), (111740, 109, true),
                                (112764, 110, true), (116611, 113, true), (117635, 114, true), (118659, 115, true),
                                (119683, 116, true), (123779, 120, true), (124811, 121, true), (125843, 122, true)]
                                (.branch 44
                                (.units [
                                  (45068, 45, false), (45076, 46, false), (45180, 47, false), (45284, 60, false),
                                  (56700, 55, true), (61868, 53, true), (61876, 54, true), (61900, 57, true),
                                  (61908, 58, true), (105852, 103, true), (109948, 107, true)]
                                  (.branch 104
                                  (.units [
                                    (106508, 105, false), (106516, 106, false), (106852, 108, false), (107292, 99, true),
                                    (111212, 77, true), (111220, 78, true), (111228, 79, true), (111332, 92, true),
                                    (111404, 101, true), (111412, 102, true)]
                                    (.branch 87
                                    (.units [
                                      (89755, 83, false), (89771, 85, false), (89779, 86, false), (91804, 89, true),
                                      (92828, 90, true)]
                                      (.done 290))
                                    (.units [
                                      (85180, 83, true), (87228, 85, true), (88252, 86, true)]
                                      (.branch 89
                                      (.units [
                                        (92876, 90, true)]
                                        (.done 289))
                                      (.branch 90
                                        (.done 287)
                                        (.done 292))))))
                                  (.units [
                                    (108355, 105, true), (109379, 106, true), (111427, 108, true)]
                                    (.branch 87
                                    (.units [
                                      (89755, 83, false), (89771, 85, false), (89779, 86, false), (89724, 79, true),
                                      (91804, 89, true), (92828, 90, true), (10498077, 92, true), (102044, 99, true),
                                      (78972, 77, true), (79996, 78, true)]
                                      (.branch 101
                                      (.units [
                                        (105260, 102, true)]
                                        (.done 367))
                                      (.branch 102
                                        (.done 338)
                                        (.done 404))))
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
                                            (.done 363))
                                          (.branch 102
                                            (.done 334)
                                            (.done 400))))
                                        (.branch 101
                                          (.units [
                                            (105260, 102, true)]
                                            (.branch 90
                                            (.done 359)
                                            (.done 375)))
                                          (.branch 90
                                            (.branch 102
                                              (.done 330)
                                              (.done 396))
                                            (.branch 102
                                              (.done 346)
                                              (.done 412))))))
                                      (.units [
                                        (78972, 77, true), (79996, 78, true)]
                                        (.branch 89
                                        (.units [
                                          (92876, 90, true), (94924, 92, true)]
                                          (.branch 99
                                          (.units [
                                            (104220, 101, true), (105244, 102, true)]
                                            (.done 383))
                                          (.branch 101
                                            (.units [
                                              (105260, 102, true)]
                                              (.done 365))
                                            (.branch 102
                                              (.done 336)
                                              (.done 402)))))
                                        (.branch 99
                                          (.units [
                                            (104220, 101, true), (105244, 102, true)]
                                            (.branch 90
                                            (.units [
                                              (94932, 92, true)]
                                              (.done 381))
                                            (.branch 92
                                              (.done 379)
                                              (.done 385))))
                                          (.branch 90
                                            (.units [
                                              (94932, 92, true)]
                                              (.branch 101
                                              (.units [
                                                (105260, 102, true)]
                                                (.done 361))
                                              (.branch 102
                                                (.done 332)
                                                (.done 398))))
                                            (.branch 101
                                              (.units [
                                                (105260, 102, true)]
                                                (.branch 92
                                                (.done 357)
                                                (.done 377)))
                                              (.branch 92
                                                (.branch 102
                                                  (.done 328)
                                                  (.done 394))
                                                (.branch 102
                                                  (.done 348)
                                                  (.done 414))))))))))))))
                                (.units [
                                  (85346, 83, false), (46435, 45, true), (47459, 46, true), (48483, 47, true),
                                  (61795, 60, true), (85180, 87, false), (8798309, 79, true), (89771, 85, false),
                                  (89779, 86, false), (91804, 89, true), (92828, 90, true), (10498077, 92, true),
                                  (102044, 99, true), (106267, 103, true), (110363, 107, true), (110947, 108, true),
                                  (78972, 77, true), (79996, 78, true)]
                                  (.branch 104
                                  (.units [
                                    (106508, 105, false), (106516, 106, false)]
                                    (.branch 55
                                    (.units [
                                      (56747, 53, false), (56755, 54, false)]
                                      (.branch 57
                                      (.units [
                                        (59852, 58, true)]
                                        (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.done 307))
                                        (.branch 102
                                          (.done 298)
                                          (.done 316))))
                                      (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.branch 58
                                          (.done 305)
                                          (.done 309)))
                                        (.branch 58
                                          (.branch 102
                                            (.done 296)
                                            (.done 314))
                                          (.branch 102
                                            (.done 300)
                                            (.done 318))))))
                                    (.units [
                                      (54460, 53, true), (55484, 54, true)]
                                      (.branch 57
                                      (.units [
                                        (59852, 58, true)]
                                        (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.done 308))
                                        (.branch 102
                                          (.done 299)
                                          (.done 317))))
                                      (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.branch 58
                                          (.done 306)
                                          (.done 310)))
                                        (.branch 58
                                          (.branch 102
                                            (.done 297)
                                            (.done 315))
                                          (.branch 102
                                            (.done 301)
                                            (.done 319))))))))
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
                                          (.done 370))
                                        (.branch 102
                                          (.done 341)
                                          (.done 407))))
                                      (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.branch 58
                                          (.done 368)
                                          (.done 372)))
                                        (.branch 58
                                          (.branch 102
                                            (.done 339)
                                            (.done 405))
                                          (.branch 102
                                            (.done 343)
                                            (.done 409))))))
                                    (.units [
                                      (54460, 53, true), (55484, 54, true)]
                                      (.branch 57
                                      (.units [
                                        (59852, 58, true)]
                                        (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.done 371))
                                        (.branch 102
                                          (.done 342)
                                          (.done 408))))
                                      (.branch 101
                                        (.units [
                                          (105260, 102, true)]
                                          (.branch 58
                                          (.done 369)
                                          (.done 373)))
                                        (.branch 58
                                          (.branch 102
                                            (.done 340)
                                            (.done 406))
                                          (.branch 102
                                            (.done 344)
                                            (.done 410))))))))))))))
                            (.units [
                              (101602, 99, false), (29923, 29, true), (30947, 30, true), (31971, 31, true),
                              (61667, 60, true), (62699, 61, true), (63731, 62, true), (94435, 92, true),
                              (112412, 109, true), (113436, 110, true), (124700, 121, true), (125724, 122, true)]
                              (.branch 104
                              (.units [
                                (106508, 105, false), (106516, 106, false), (107292, 107, false), (109948, 47, true),
                                (110044, 59, true), (110204, 79, true), (110300, 91, true)]
                                (.branch 112
                                (.units [
                                  (114700, 113, false), (114708, 114, false), (115484, 115, false), (115524, 120, false),
                                  (118427, 83, false), (118204, 55, true), (123340, 57, true), (123348, 58, true),
                                  (123596, 89, true), (123604, 90, true)]
                                  (.branch 44
                                  (.units [
                                    (45068, 45, false), (45076, 46, false), (45180, 15, true), (106852, 108, false),
                                    (111212, 77, true), (111220, 78, true), (111404, 101, true), (111412, 102, true),
                                    (111420, 103, true), (119652, 116, true)]
                                    (.branch 87
                                    (.units [
                                      (89275, 23, false), (89771, 85, false), (89779, 86, false), (54460, 53, true),
                                      (55484, 54, true)]
                                      (.done 55))
                                    (.units [
                                      (85180, 23, true), (87708, 85, true), (88732, 86, true)]
                                      (.branch 53
                                      (.units [
                                        (55724, 54, true)]
                                        (.done 57))
                                      (.branch 54
                                        (.done 56)
                                        (.done 58))))))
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
                                        (.done 78))
                                      (.branch 78
                                        (.done 77)
                                        (.done 80))))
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
                                            (.done 68))
                                          (.branch 78
                                            (.done 62)
                                            (.done 74))))
                                        (.branch 77
                                          (.units [
                                            (80492, 78, true)]
                                            (.branch 54
                                            (.done 66)
                                            (.done 70)))
                                          (.branch 54
                                            (.branch 78
                                              (.done 60)
                                              (.done 72))
                                            (.branch 78
                                              (.done 64)
                                              (.done 76))))))
                                      (.units [
                                        (104220, 101, true), (105244, 102, true)]
                                        (.branch 15
                                        (.units [
                                          (78972, 77, true), (79996, 78, true)]
                                          (.branch 53
                                          (.units [
                                            (55724, 54, true), (119212, 116, true)]
                                            (.done 97))
                                          (.branch 54
                                            (.units [
                                              (119220, 116, true)]
                                              (.done 94))
                                            (.branch 116
                                              (.done 50)
                                              (.done 100)))))
                                        (.branch 53
                                          (.units [
                                            (55724, 54, true), (119212, 116, true)]
                                            (.branch 77
                                            (.units [
                                              (80492, 78, true)]
                                              (.done 90))
                                            (.branch 78
                                              (.done 84)
                                              (.done 98))))
                                          (.branch 54
                                            (.units [
                                              (119220, 116, true)]
                                              (.branch 77
                                              (.units [
                                                (80492, 78, true)]
                                                (.done 88))
                                              (.branch 78
                                                (.done 82)
                                                (.done 95))))
                                            (.branch 77
                                              (.units [
                                                (80492, 78, true)]
                                                (.branch 116
                                                (.done 49)
                                                (.done 92)))
                                              (.branch 78
                                                (.branch 116
                                                  (.done 48)
                                                  (.done 86))
                                                (.branch 116
                                                  (.done 51)
                                                  (.done 101))))))))))))))
                                (.units [
                                  (114810, 15, false), (23676, 23, true), (45180, 44, true), (46435, 45, true),
                                  (47459, 46, true), (56507, 55, true), (78972, 77, true), (79996, 78, true),
                                  (89275, 87, true), (12591165, 103, true), (110947, 108, true), (116611, 113, true),
                                  (117635, 114, true), (118659, 115, true), (119683, 116, true), (123779, 120, true),
                                  (85346, 83, false), (87708, 85, true), (88732, 86, true), (91804, 89, true),
                                  (92828, 90, true)]
                                  (.fail 102044))))
                              (.units [
                                (106682, 23, false), (23676, 15, true), (48251, 47, true), (81019, 79, true),
                                (108355, 105, true), (109379, 106, true), (110403, 107, true), (111427, 108, true),
                                (12603421, 116, true), (123715, 120, true), (114810, 112, false), (114700, 113, false),
                                (114708, 114, false), (115484, 115, false), (12599357, 103, true), (118427, 83, false),
                                (118204, 55, true), (118236, 59, true), (54460, 53, true), (55484, 54, true),
                                (85180, 87, false), (89771, 85, false), (89779, 86, false), (104220, 101, true),
                                (105244, 102, true)]
                                (.branch 44
                                (.units [
                                  (45068, 45, false), (45076, 46, false)]
                                  (.branch 91
                                  (.units [
                                    (93899, 89, false), (93907, 90, false)]
                                    (.branch 57
                                    (.units [
                                      (59852, 58, true)]
                                      (.branch 77
                                      (.units [
                                        (80492, 78, true)]
                                        (.done 143))
                                      (.branch 78
                                        (.done 137)
                                        (.done 149))))
                                    (.branch 77
                                      (.units [
                                        (80492, 78, true)]
                                        (.branch 58
                                        (.done 141)
                                        (.done 145)))
                                      (.branch 58
                                        (.branch 78
                                          (.done 135)
                                          (.done 147))
                                        (.branch 78
                                          (.done 139)
                                          (.done 151))))))
                                  (.units [
                                    (91804, 89, true), (92828, 90, true)]
                                    (.branch 57
                                    (.units [
                                      (59852, 58, true)]
                                      (.branch 77
                                      (.units [
                                        (80492, 78, true)]
                                        (.done 161))
                                      (.branch 78
                                        (.done 155)
                                        (.done 169))))
                                    (.branch 77
                                      (.units [
                                        (80492, 78, true)]
                                        (.branch 58
                                        (.done 159)
                                        (.done 163)))
                                      (.branch 58
                                        (.branch 78
                                          (.done 153)
                                          (.done 166))
                                        (.branch 78
                                          (.done 157)
                                          (.done 172))))))))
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
                                        (.done 144))
                                      (.branch 78
                                        (.done 138)
                                        (.done 150))))
                                    (.branch 77
                                      (.units [
                                        (80492, 78, true)]
                                        (.branch 58
                                        (.done 142)
                                        (.done 146)))
                                      (.branch 58
                                        (.branch 78
                                          (.done 136)
                                          (.done 148))
                                        (.branch 78
                                          (.done 140)
                                          (.done 152))))))
                                  (.units [
                                    (91804, 89, true), (92828, 90, true)]
                                    (.branch 57
                                    (.units [
                                      (59852, 58, true)]
                                      (.branch 77
                                      (.units [
                                        (80492, 78, true)]
                                        (.done 162))
                                      (.branch 78
                                        (.done 156)
                                        (.done 171))))
                                    (.branch 77
                                      (.units [
                                        (80492, 78, true)]
                                        (.branch 58
                                        (.done 160)
                                        (.done 164)))
                                      (.branch 58
                                        (.branch 78
                                          (.done 154)
                                          (.done 168))
                                        (.branch 78
                                          (.done 158)
                                          (.done 174))))))))))))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation
