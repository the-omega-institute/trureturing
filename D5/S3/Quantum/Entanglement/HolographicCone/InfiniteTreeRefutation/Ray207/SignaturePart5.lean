/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart5
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart5
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Signature certificate branch 5 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData

/-! Signature certificate branch 5 -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 10000
set_option linter.style.longLine.maxLineLength 700
open scoped BigOperators
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207

/-! Exhaustive DPLL subtree. -/

set_option maxHeartbeats 8000000 in
-- Elaborate the nested Boolean branches and their forced assignments.
private def SignaturePart5 : DpllTree :=
(.branch 125 (.units [(128171, 21, false), (128235, 29, false), (128363, 45, false), (128459, 57, false), (128491, 61, false), (128619, 77,
false), (128675, 84, false), (128683, 85, false), (128747, 93, false), (128835, 104, false), (128843, 105, false), (128875, 109, false),
(128899, 112, false), (128931, 116, false), (128939, 117, false), (128963, 120, false), (128971, 121, false), (128995, 124, false), (128124,
15, true), (128252, 31, true), (128348, 43, true), (128380, 47, true), (128444, 55, true), (128476, 59, true), (128500, 62, true), (128636,
79, true), (128732, 91, true), (128756, 94, true), (128828, 103, true), (128860, 107, true), (128884, 110, true), (128924, 115, true),
(129523, 126, true), (32940, 53, false), (62947, 60, false), (86036, 86, false), (86084, 92, false), (95947, 89, false), (106532, 108,
false), (112427, 101, false), (114700, 113, false), (114708, 114, false)] (.branch 7 (.units [(11324, 11, true), (21564, 23, false), (27739,
27, true), (30908, 30, true), (32828, 39, false), (5248021, 42, true), (47443, 46, true), (52412, 51, true), (55484, 54, true), (59731, 58,
true), (65596, 71, false), (76891, 75, true), (86204, 87, false), (89755, 83, false), (11539477, 90, true), (108883, 106, true), (12603421,
99, true), (121267, 118, true), (125267, 122, true), (119604, 102, true)] (.branch 78 (.done 42) (.done 43))) (.units [(23611, 23, true),
(39995, 39, true), (72763, 71, true), (89147, 87, true), (87708, 83, true)] (.branch 42 (.units [(43044, 46, false), (43100, 11, true),
(43140, 58, false), (76891, 75, true), (106836, 106, false), (109172, 78, true), (109340, 99, true), (109364, 102, true), (115540, 122,
false), (12603477, 30, true), (121651, 118, true), (125651, 90, false), (27739, 27, true), (119220, 54, true)] (.branch 51 (.done 28) (.done
29))) (.units [(47443, 46, true), (59731, 58, true), (108883, 106, true), (125267, 122, true), (123604, 90, true)] (.branch 11 (.units
[(16476, 27, false), (2631693, 30, true), (6824981, 54, true), (65628, 75, false), (12591133, 99, true), (13116437, 102, true), (121267,
118, true)] (.branch 51 (.branch 78 (.done 44) (.done 50)) (.branch 78 (.done 45) (.done 51)))) (.units [(27739, 27, true), (76891, 75,
true)] (.branch 118 (.units [(121267, 54, false), (121651, 102, false), (12865549, 99, true), (12605509, 30, true)] (.branch 51 (.branch 78
(.done 30) (.done 32)) (.branch 78 (.done 31) (.done 33)))) (.units [(119220, 54, true), (119604, 102, true)] (.branch 30 (.branch 51
(.branch 78 (.branch 99 (.done 34) (.done 46)) (.branch 99 (.done 38) (.done 52))) (.branch 78 (.branch 99 (.done 36) (.done 48)) (.branch
99 (.done 40) (.done 54)))) (.branch 51 (.branch 78 (.branch 99 (.done 35) (.done 47)) (.branch 99 (.done 39) (.done 53))) (.branch 78
(.branch 99 (.done 37) (.done 49)) (.branch 99 (.done 41) (.done 55)))))))))))))) (.branch 126 (.units [(129267, 30, false), (129363, 42,
false), (129395, 46, false), (129459, 54, false), (129523, 62, false), (129651, 78, false), (129699, 84, false), (129715, 86, false),
(129779, 94, false), (129859, 104, false), (129875, 106, false), (129907, 110, false), (129923, 112, false), (129955, 116, false), (129971,
118, false), (129987, 120, false), (130003, 122, false), (130019, 124, false), (129148, 15, true), (129212, 23, true), (129276, 31, true),
(129404, 47, true), (129468, 55, true), (129500, 59, true), (129516, 61, true), (129660, 79, true), (129724, 87, true), (129756, 91, true),
(129772, 93, true), (129852, 103, true), (129900, 109, true), (129948, 115, true), (43140, 58, false), (63971, 60, false), (86084, 92,
false), (96979, 90, false), (106508, 105, false), (106532, 108, false), (113459, 102, false), (114700, 113, false), (114708, 114, false)]
(.branch 11 (.units [(11324, 7, true), (16476, 27, false), (2631693, 21, true), (39995, 39, true), (43100, 43, false), (46428, 45, true),
(52572, 51, true), (54443, 53, true), (58716, 57, true), (65628, 75, false), (72763, 71, true), (87211, 85, true), (106844, 107, false),
(110363, 99, false), (13117453, 101, true), (119979, 117, true), (10526749, 83, true), (124363, 121, true), (29867, 29, true), (123596, 89,
true)] (.branch 77 (.done 6) (.done 7))) (.units [(27739, 27, true), (44123, 43, true), (76891, 75, true), (109659, 107, true), (109340, 99,
true)] (.branch 21 (.units [(21564, 7, true), (21572, 29, false), (32940, 53, false), (39995, 39, true), (72763, 71, true), (86188, 85,
false), (87660, 77, true), (87708, 83, true), (91820, 89, true), (115372, 117, false), (120619, 101, false), (10526765, 45, true), (124619,
121, true), (123340, 57, true)] (.branch 51 (.done 4) (.done 5))) (.units [(29867, 29, true), (54443, 53, true), (87211, 85, true), (119979,
117, true), (119596, 101, true)] (.branch 7 (.units [(32828, 39, false), (5248021, 45, true), (7346189, 57, true), (65596, 71, false),
(10489885, 83, true), (11540493, 89, true), (124363, 121, true)] (.branch 51 (.branch 77 (.done 16) (.done 22)) (.branch 77 (.done 17)
(.done 23)))) (.units [(39995, 39, true), (72763, 71, true)] (.branch 121 (.units [(124363, 57, false), (124619, 89, false), (10657813, 83,
true), (10527781, 45, true)] (.branch 51 (.branch 77 (.done 0) (.done 2)) (.branch 77 (.done 1) (.done 3)))) (.units [(123340, 57, true),
(123596, 89, true)] (.branch 45 (.branch 51 (.branch 77 (.branch 83 (.done 8) (.done 18)) (.branch 83 (.done 12) (.done 24))) (.branch 77
(.branch 83 (.done 10) (.done 20)) (.branch 83 (.done 14) (.done 26)))) (.branch 51 (.branch 77 (.branch 83 (.done 9) (.done 19)) (.branch
83 (.done 13) (.done 25))) (.branch 77 (.branch 83 (.done 11) (.done 21)) (.branch 83 (.done 15) (.done 27)))))))))))))) (.branch 7 (.units
[(32828, 39, false), (65596, 71, false)] (.branch 11 (.units [(11324, 15, false), (16476, 27, false), (62588, 61, true), (63612, 62, true),
(65628, 75, false), (95356, 93, true), (96380, 94, true), (111740, 109, true), (112764, 110, true)] (.branch 21 (.units [(21564, 23, false),
(21572, 29, false), (21628, 31, false), (31987, 30, false), (32940, 53, false), (60604, 59, true), (93372, 91, true), (117948, 115, true),
(121020, 118, true)] (.branch 42 (.units [(43044, 46, false), (43100, 43, false), (43132, 47, false), (43140, 58, false), (48491, 45,
false), (52572, 51, true), (56731, 55, true), (58716, 57, true), (5263389, 60, true), (105820, 103, true), (124363, 121, true), (127459,
124, true), (55484, 54, true)] (.branch 112 (.units [(114700, 113, false), (114708, 114, false)] (.branch 84 (.units [(86036, 86, false),
(86084, 92, false), (86188, 85, false), (86204, 87, false), (87660, 77, true), (87676, 79, true), (89755, 83, false), (91820, 89, true),
(10496045, 90, true), (115364, 116, false), (115372, 117, false), (12603421, 99, true), (119604, 102, true), (119620, 104, true), (12603477,
106, true), (119652, 108, true), (120619, 101, false), (123715, 120, true), (125651, 122, true), (79996, 78, true), (108355, 105, true),
(110363, 107, true)] (.done 235)) (.units [(87715, 85, true), (88739, 86, true), (89763, 87, true), (94883, 92, true), (119459, 116, true),
(120491, 117, true), (85180, 83, true), (12599341, 101, true)] (.branch 104 (.units [(106508, 105, false), (106532, 108, false), (106836,
106, false), (106844, 107, false), (109172, 78, true), (109180, 79, true), (109364, 102, true), (110363, 99, false), (115524, 120, false),
(115540, 122, false), (123596, 89, true), (125651, 90, false), (78972, 77, true)] (.done 177)) (.units [(108355, 105, true), (109379, 106,
true), (110403, 107, true), (111427, 108, true), (123715, 120, true), (125779, 122, true), (101724, 99, true), (10518613, 90, true)]
(.branch 79 (.units [(81515, 77, false), (81523, 78, false)] (.branch 89 (.branch 102 (.done 244) (.done 250)) (.branch 102 (.done 247)
(.done 253)))) (.units [(78972, 77, true), (79996, 78, true)] (.branch 89 (.branch 102 (.done 246) (.done 252)) (.branch 102 (.done 249)
(.done 255)))))))))) (.units [(116611, 113, true), (117635, 114, true), (119683, 116, true), (120707, 117, true), (123779, 120, true),
(125827, 122, true)] (.branch 84 (.units [(86036, 86, false), (86084, 92, false), (86188, 85, false), (86204, 87, false), (87660, 77, true),
(87676, 79, true), (89755, 83, false), (91820, 89, true), (10496045, 90, true), (104108, 101, true), (79996, 78, true)] (.branch 104 (.units
[(106508, 105, false), (106532, 108, false), (106836, 106, false), (106844, 107, false), (109364, 102, true), (110363, 99, false)] (.done
286)) (.units [(108355, 105, true), (109379, 106, true), (110403, 107, true), (111427, 108, true), (101724, 99, true)] (.branch 102 (.done
353) (.done 396))))) (.units [(87715, 85, true), (88739, 86, true), (89763, 87, true), (94883, 92, true), (85180, 83, true)] (.branch 104
(.units [(106508, 105, false), (106532, 108, false), (106836, 106, false), (106844, 107, false), (109172, 78, true), (109180, 79, true),
(109268, 90, true), (12593197, 101, true), (109364, 102, true), (110363, 99, false), (78972, 77, true)] (.branch 89 (.done 301) (.done
313))) (.units [(108355, 105, true), (109379, 106, true), (110403, 107, true), (111427, 108, true), (101724, 99, true)] (.branch 79 (.units
[(81515, 77, false), (81523, 78, false), (9715757, 90, true), (9076821, 101, true)] (.branch 89 (.branch 102 (.done 363) (.done 406))
(.branch 102 (.done 367) (.done 410)))) (.units [(78972, 77, true), (79996, 78, true)] (.branch 89 (.branch 90 (.branch 101 (.branch 102
(.done 328) (.done 371)) (.branch 102 (.done 359) (.done 402))) (.branch 101 (.branch 102 (.done 332) (.done 375)) (.branch 102 (.done 365)
(.done 408)))) (.branch 90 (.branch 101 (.branch 102 (.done 330) (.done 373)) (.branch 102 (.done 361) (.done 404))) (.branch 101 (.branch
102 (.done 334) (.done 377)) (.branch 102 (.done 369) (.done 412)))))))))))))) (.units [(43682, 84, false), (87378, 85, false), (44371, 43,
true), (47443, 46, true), (48467, 47, true), (59731, 58, true), (86036, 86, false), (86084, 92, false), (86204, 87, false), (87660, 77,
true), (87676, 79, true), (89755, 83, false), (91820, 89, true), (10496045, 90, true), (106156, 103, true), (108883, 106, true), (109915,
107, true), (124619, 121, true), (125267, 122, true), (46204, 45, true), (79996, 78, true)] (.branch 112 (.units [(114700, 113, false),
(114708, 114, false), (115364, 116, false), (115372, 117, false), (119220, 54, true), (119228, 55, true), (12603421, 99, true), (119604,
102, true), (120619, 101, false), (52412, 51, true)] (.branch 104 (.units [(106508, 105, false), (106532, 108, false), (115524, 120, false),
(119620, 124, false), (123340, 57, true), (127459, 60, false)] (.done 112)) (.units [(108355, 105, true), (111427, 108, true), (123715, 120,
true), (127811, 124, true), (119268, 60, true)] (.branch 57 (.done 236) (.done 237))))) (.units [(116611, 113, true), (117635, 114, true),
(119683, 116, true), (120707, 117, true), (123779, 120, true), (127907, 124, true), (104108, 101, true)] (.branch 104 (.units [(106508, 105,
false), (106532, 108, false), (8429733, 60, true), (12591133, 99, true)] (.branch 55 (.units [(56731, 51, false), (56755, 54, false)]
(.branch 57 (.branch 102 (.done 317) (.done 323)) (.branch 102 (.done 319) (.done 325)))) (.units [(52412, 51, true), (55484, 54, true)]
(.branch 57 (.branch 102 (.done 318) (.done 324)) (.branch 102 (.done 320) (.done 326)))))) (.units [(108355, 105, true), (111427, 108,
true)] (.branch 55 (.units [(56731, 51, false), (56755, 54, false), (6823965, 60, true), (8424613, 99, true)] (.branch 57 (.branch 102
(.done 354) (.done 397)) (.branch 102 (.done 356) (.done 399)))) (.units [(52412, 51, true), (55484, 54, true)] (.branch 57 (.branch 60
(.branch 99 (.branch 102 (.done 339) (.done 382)) (.branch 102 (.done 351) (.done 394))) (.branch 99 (.branch 102 (.done 341) (.done 384))
(.branch 102 (.done 355) (.done 398)))) (.branch 60 (.branch 99 (.branch 102 (.done 340) (.done 383)) (.branch 102 (.done 352) (.done 395)))
(.branch 99 (.branch 102 (.done 342) (.done 385)) (.branch 102 (.done 357) (.done 400)))))))))))))) (.units [(21842, 42, false), (22338,
104, false), (108714, 106, false), (23723, 23, true), (29867, 29, true), (31915, 31, true), (43044, 46, false), (43100, 43, false), (43132,
47, false), (43140, 58, false), (48491, 45, false), (54443, 53, true), (56507, 55, true), (87211, 85, true), (89275, 87, true), (105820,
103, true), (106508, 105, false), (106532, 108, false), (106844, 107, false), (109172, 78, true), (109180, 79, true), (109276, 91, true),
(12593197, 101, true), (109364, 102, true), (110363, 99, false), (118108, 115, true), (119979, 117, true), (121651, 118, true), (124252,
121, true), (30844, 30, true), (78972, 77, true)] (.branch 112 (.units [(114700, 113, false), (114708, 114, false), (115524, 120, false),
(115540, 122, false), (123340, 57, true), (123356, 59, true), (10526749, 83, true), (123596, 89, true), (125651, 90, false), (52572, 51,
true)] (.branch 84 (.units [(86036, 86, false), (86084, 92, false), (115364, 116, false), (119220, 54, true), (119620, 124, false), (127459,
60, false)] (.done 71)) (.units [(88739, 86, true), (94883, 92, true), (119459, 116, true), (127651, 124, true), (123364, 60, true)]
(.branch 54 (.done 176) (.done 178))))) (.units [(116611, 113, true), (117635, 114, true), (119683, 116, true), (123779, 120, true),
(125827, 122, true), (127907, 124, true), (109268, 90, true)] (.branch 84 (.units [(86036, 86, false), (86084, 92, false), (10489885, 83,
true), (8429733, 60, true)] (.branch 59 (.units [(60827, 51, false), (60875, 57, false)] (.branch 54 (.branch 89 (.done 282) (.done 287))
(.branch 89 (.done 283) (.done 288)))) (.units [(52572, 51, true), (58716, 57, true)] (.branch 54 (.branch 89 (.done 284) (.done 289))
(.branch 89 (.done 285) (.done 290)))))) (.units [(88739, 86, true), (94883, 92, true)] (.branch 59 (.units [(60827, 51, false), (60875, 57,
false), (7344157, 60, true), (8429725, 83, true)] (.branch 54 (.branch 89 (.done 298) (.done 310)) (.branch 89 (.done 299) (.done 311))))
(.units [(52572, 51, true), (58716, 57, true)] (.branch 54 (.branch 60 (.branch 83 (.branch 89 (.done 291) (.done 303)) (.branch 89 (.done
296) (.done 308))) (.branch 83 (.branch 89 (.done 293) (.done 305)) (.branch 89 (.done 300) (.done 312)))) (.branch 60 (.branch 83 (.branch
89 (.done 292) (.done 304)) (.branch 89 (.done 297) (.done 309))) (.branch 83 (.branch 89 (.done 294) (.done 306)) (.branch 89 (.done 302)
(.done 314)))))))))))))) (.units [(11938, 84, false), (12162, 112, false), (118874, 116, false), (15451, 15, true), (27739, 27, true),
(31835, 31, true), (44123, 43, true), (48251, 47, true), (60635, 59, true), (76891, 75, true), (81019, 79, true), (86036, 86, false),
(86084, 92, false), (93403, 91, true), (109659, 107, true), (114700, 113, false), (114708, 114, false), (10521637, 115, true), (119228, 55,
true), (119276, 61, true), (119284, 62, true), (119612, 103, true), (119660, 109, true), (119668, 110, true)] (.branch 21 (.units [(21564,
23, false), (21572, 29, false), (30908, 30, true), (32940, 53, false), (52412, 51, true), (55484, 54, true), (86188, 85, false), (86204, 87,
false), (89755, 83, false), (96499, 94, true), (115372, 117, false), (12603421, 99, true), (120619, 101, false), (121267, 118, true),
(124588, 121, true), (119604, 102, true)] (.branch 104 (.units [(106508, 105, false), (106532, 108, false), (115524, 120, false), (119620,
124, false), (123340, 57, true), (10526765, 45, true), (123596, 89, true), (123628, 93, true), (127459, 60, false), (87660, 77, true)]
(.branch 42 (.units [(43044, 46, false), (43140, 58, false), (106836, 106, false), (109172, 78, true), (115540, 122, false), (125651, 90,
false)] (.done 67)) (.units [(47443, 46, true), (59731, 58, true), (108883, 106, true), (125267, 122, true), (123604, 90, true)] (.branch 78
(.done 111) (.done 113))))) (.units [(108355, 105, true), (109379, 106, true), (111427, 108, true), (123715, 120, true), (125779, 122,
true), (127811, 124, true), (119268, 60, true)] (.branch 42 (.units [(43044, 46, false), (43140, 58, false), (5248021, 45, true), (10518613,
90, true)] (.branch 93 (.units [(95851, 77, false), (95947, 89, false)] (.branch 57 (.branch 78 (.done 213) (.done 217)) (.branch 78 (.done
214) (.done 218)))) (.units [(87660, 77, true), (91820, 89, true)] (.branch 57 (.branch 78 (.done 229) (.done 238)) (.branch 78 (.done 230)
(.done 239)))))) (.units [(47443, 46, true), (59731, 58, true)] (.branch 93 (.units [(95851, 77, false), (95947, 89, false), (11539477, 90,
true), (10518637, 45, true)] (.branch 57 (.branch 78 (.done 215) (.done 219)) (.branch 78 (.done 216) (.done 220)))) (.units [(87660, 77,
true), (91820, 89, true)] (.branch 45 (.branch 57 (.branch 78 (.branch 90 (.done 221) (.done 231)) (.branch 90 (.done 225) (.done 240)))
(.branch 78 (.branch 90 (.done 223) (.done 233)) (.branch 90 (.done 227) (.done 242)))) (.branch 57 (.branch 78 (.branch 90 (.done 222)
(.done 232)) (.branch 90 (.done 226) (.done 241))) (.branch 78 (.branch 90 (.done 224) (.done 234)) (.branch 90 (.done 228) (.done
243)))))))))))) (.units [(21842, 42, false), (22338, 104, false), (108714, 106, false), (23723, 23, true), (29867, 29, true), (43044, 46,
false), (43140, 58, false), (5248021, 45, true), (54443, 53, true), (87211, 85, true), (89275, 87, true), (95467, 93, true), (106508, 105,
false), (106532, 108, false), (109172, 78, true), (109300, 94, true), (109340, 99, true), (109364, 102, true), (115524, 120, false),
(115540, 122, false), (119620, 124, false), (12603477, 30, true), (119979, 117, true), (121651, 118, true), (125651, 90, false), (127459,
60, false), (10489885, 83, true), (119220, 54, true), (119596, 101, true)] (.branch 121 (.units [(124363, 57, false), (124619, 89, false)]
(.branch 51 (.branch 77 (.done 58) (.done 62)) (.branch 77 (.done 59) (.done 63)))) (.units [(123340, 57, true), (123596, 89, true)]
(.branch 51 (.branch 77 (.done 81) (.done 87)) (.branch 77 (.done 82) (.done 88)))))))))) (.units [(8002, 104, false), (8066, 112, false),
(122938, 120, false), (15419, 15, true), (23611, 23, true), (31867, 31, true), (39995, 39, true), (48187, 47, true), (56507, 55, true),
(72763, 71, true), (81019, 79, true), (89147, 87, true), (105787, 103, true), (106508, 105, false), (106532, 108, false), (114700, 113,
false), (114708, 114, false), (123356, 59, true), (123372, 61, true), (123380, 62, true), (123612, 91, true), (123628, 93, true), (123636,
94, true)] (.branch 42 (.units [(43044, 46, false), (43140, 58, false), (106836, 106, false), (115540, 122, false), (118612, 115, true),
(121684, 118, true), (125651, 90, false)] (.branch 84 (.units [(86036, 86, false), (86084, 92, false), (115364, 116, false), (119220, 54,
true), (119604, 102, true), (119620, 124, false), (12603477, 30, true), (119660, 109, true), (119668, 110, true), (127459, 60, false),
(109172, 78, true)] (.branch 11 (.units [(16476, 27, false), (43100, 43, false), (46428, 45, true), (52572, 51, true), (58716, 57, true),
(65628, 75, false), (106844, 107, false), (110363, 99, false), (10526749, 83, true), (124363, 121, true), (123596, 89, true)] (.branch 21
(.units [(21572, 29, false), (32940, 53, false), (86188, 85, false), (87660, 77, true), (115372, 117, false), (120619, 101, false)] (.done
66)) (.units [(29867, 29, true), (54443, 53, true), (87211, 85, true), (119979, 117, true), (119596, 101, true)] (.branch 77 (.done 70)
(.done 72))))) (.units [(27739, 27, true), (44123, 43, true), (76891, 75, true), (109659, 107, true), (109340, 99, true)] (.branch 21
(.units [(21572, 29, false), (32940, 53, false), (86188, 85, false), (87660, 77, true), (87708, 83, true), (91820, 89, true), (115372, 117,
false), (120619, 101, false), (10526765, 45, true), (124619, 121, true), (123340, 57, true)] (.branch 51 (.done 68) (.done 69))) (.units
[(29867, 29, true), (54443, 53, true), (87211, 85, true), (119979, 117, true), (119596, 101, true)] (.branch 121 (.units [(124363, 57,
false), (124619, 89, false), (10657813, 83, true), (10527781, 45, true)] (.branch 51 (.branch 77 (.done 60) (.done 64)) (.branch 77 (.done
61) (.done 65)))) (.units [(123340, 57, true), (123596, 89, true)] (.branch 45 (.branch 51 (.branch 77 (.branch 83 (.done 73) (.done 83))
(.branch 83 (.done 77) (.done 89))) (.branch 77 (.branch 83 (.done 75) (.done 85)) (.branch 83 (.done 79) (.done 91)))) (.branch 51 (.branch
77 (.branch 83 (.done 74) (.done 84)) (.branch 83 (.done 78) (.done 90))) (.branch 77 (.branch 83 (.done 76) (.done 86)) (.branch 83 (.done
80) (.done 92)))))))))))) (.units [(11938, 11, false), (86362, 43, false), (16476, 27, false), (46428, 45, true), (52572, 51, true), (58716,
57, true), (65628, 75, false), (87715, 85, true), (88739, 86, true), (94883, 92, true), (106844, 107, false), (110363, 99, false), (111979,
109, true), (119459, 116, true), (120491, 117, true), (10526749, 83, true), (124363, 121, true), (127651, 124, true), (123364, 60, true),
(123596, 89, true)] (.branch 21 (.units [(21572, 29, false), (2631693, 30, true), (32940, 53, false), (12599341, 101, true)] (.branch 110
(.units [(113267, 78, false), (113459, 102, false)] (.branch 54 (.branch 77 (.done 154) (.done 158)) (.branch 77 (.done 156) (.done 160))))
(.units [(109172, 78, true), (109364, 102, true)] (.branch 54 (.branch 77 (.done 170) (.done 179)) (.branch 77 (.done 173) (.done 182))))))
(.units [(29867, 29, true), (54443, 53, true)] (.branch 110 (.units [(113267, 78, false), (113459, 102, false), (13117453, 101, true),
(12599413, 30, true)] (.branch 54 (.branch 77 (.done 155) (.done 159)) (.branch 77 (.done 157) (.done 161)))) (.units [(109172, 78, true),
(109364, 102, true)] (.branch 30 (.branch 54 (.branch 77 (.branch 101 (.done 162) (.done 171)) (.branch 101 (.done 166) (.done 180)))
(.branch 77 (.branch 101 (.done 164) (.done 174)) (.branch 101 (.done 168) (.done 183)))) (.branch 54 (.branch 77 (.branch 101 (.done 163)
(.done 172)) (.branch 101 (.done 167) (.done 181))) (.branch 77 (.branch 101 (.done 165) (.done 175)) (.branch 101 (.done 169) (.done
184)))))))))))) (.units [(21842, 21, false), (43682, 84, false), (87378, 85, false), (21572, 29, false), (32940, 53, false), (44371, 43,
true), (47443, 46, true), (59731, 58, true), (86036, 86, false), (86084, 92, false), (87660, 77, true), (87708, 83, true), (91820, 89,
true), (108883, 106, true), (109915, 107, true), (112235, 109, true), (113011, 110, true), (115364, 116, false), (115372, 117, false),
(118427, 115, true), (119620, 124, false), (120619, 101, false), (10526765, 45, true), (124619, 121, true), (125267, 122, true), (127459,
60, false), (123340, 57, true), (123604, 90, true)] (.branch 11 (.units [(16476, 27, false), (2631693, 30, true), (65628, 75, false),
(12591133, 99, true)] (.branch 118 (.units [(121267, 54, false), (121651, 102, false)] (.branch 51 (.branch 78 (.done 95) (.done 99))
(.branch 78 (.done 96) (.done 100)))) (.units [(119220, 54, true), (119604, 102, true)] (.branch 51 (.branch 78 (.done 114) (.done 120))
(.branch 78 (.done 115) (.done 121)))))) (.units [(27739, 27, true), (76891, 75, true)] (.branch 118 (.units [(121267, 54, false), (121651,
102, false), (12865549, 99, true), (12605509, 30, true)] (.branch 51 (.branch 78 (.done 97) (.done 101)) (.branch 78 (.done 98) (.done
102)))) (.units [(119220, 54, true), (119604, 102, true)] (.branch 30 (.branch 51 (.branch 78 (.branch 99 (.done 103) (.done 116)) (.branch
99 (.done 107) (.done 122))) (.branch 78 (.branch 99 (.done 105) (.done 118)) (.branch 99 (.done 109) (.done 124)))) (.branch 51 (.branch 78
(.branch 99 (.done 104) (.done 117)) (.branch 99 (.done 108) (.done 123))) (.branch 78 (.branch 99 (.done 106) (.done 119)) (.branch 99
(.done 110) (.done 125)))))))))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
