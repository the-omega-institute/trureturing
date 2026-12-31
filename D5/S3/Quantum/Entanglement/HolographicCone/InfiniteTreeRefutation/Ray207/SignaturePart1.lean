/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart1
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart1
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Signature certificate branch 1 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData

/-! Signature certificate branch 1 -/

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
private def SignaturePart1 : DpllTree :=
(.units [(97339, 7, false), (97371, 11, false), (97403, 15, false), (97451, 21, false), (97467, 23, false), (97531, 31, false), (97883, 75,
false), (97907, 78, false), (97915, 79, false), (97955, 84, false), (97963, 85, false), (97979, 87, false), (97995, 89, false), (98003, 90,
false), (98011, 91, false), (98019, 92, false), (98027, 93, false), (98035, 94, false), (97756, 59, true), (97772, 61, true), (97780, 62,
true), (106236, 103, true), (109308, 106, true), (110419, 107, true), (112380, 109, true), (113491, 110, true), (114491, 111, true),
(118524, 115, true), (121596, 118, true), (122683, 119, true), (123644, 120, true), (124867, 121, true), (125779, 122, true), (126427, 123,
true), (127939, 124, true), (128491, 125, true), (129523, 126, true), (16476, 27, false), (21572, 29, false), (31987, 30, false), (32828,
39, false), (32940, 53, false), (65596, 71, false), (81515, 77, false), (86036, 86, false), (89755, 83, false)] (.branch 42 (.units [(43044,
46, false), (43100, 43, false), (43132, 47, false), (43140, 58, false), (48491, 45, false), (52572, 51, true), (56731, 55, true), (58716,
57, true), (5263389, 60, true), (101724, 99, true), (9076821, 101, true), (106836, 104, true), (108355, 105, true), (111427, 108, true),
(10518613, 112, true), (116611, 113, true), (117635, 114, true), (119683, 116, true), (120619, 117, true), (55484, 54, true)] (.branch 102
(.done 345) (.done 388))) (.units [(44371, 43, true), (47443, 46, true), (48467, 47, true), (59731, 58, true), (46204, 45, true)] (.branch
112 (.units [(114700, 113, false), (114708, 114, false), (115364, 116, false), (115372, 117, false), (115524, 104, true), (119220, 54,
true), (119228, 55, true), (119268, 60, true), (12603421, 99, true), (119604, 102, true), (119652, 108, true), (120619, 101, false), (52412,
51, true), (108355, 105, true)] (.branch 57 (.done 211) (.done 212))) (.units [(116611, 113, true), (117635, 114, true), (119683, 116,
true), (120707, 117, true), (104108, 101, true)] (.branch 104 (.units [(106508, 105, false), (106532, 108, false), (8429733, 60, true),
(9470109, 51, true), (9470133, 54, true), (12591133, 99, true), (56731, 55, true)] (.branch 57 (.branch 102 (.done 315) (.done 321))
(.branch 102 (.done 316) (.done 322)))) (.units [(108355, 105, true), (111427, 108, true)] (.branch 55 (.units [(56731, 51, false), (56755,
54, false), (6823965, 60, true), (8424613, 99, true)] (.branch 57 (.branch 102 (.done 346) (.done 389)) (.branch 102 (.done 348) (.done
391)))) (.units [(52412, 51, true), (55484, 54, true)] (.branch 57 (.branch 60 (.branch 99 (.branch 102 (.done 335) (.done 378)) (.branch
102 (.done 343) (.done 386))) (.branch 99 (.branch 102 (.done 337) (.done 380)) (.branch 102 (.done 347) (.done 390)))) (.branch 60 (.branch
99 (.branch 102 (.done 336) (.done 379)) (.branch 102 (.done 344) (.done 387))) (.branch 99 (.branch 102 (.done 338) (.done 381)) (.branch
102 (.done 349) (.done 392))))))))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
