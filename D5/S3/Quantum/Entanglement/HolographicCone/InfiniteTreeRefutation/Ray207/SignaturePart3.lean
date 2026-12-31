/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart3
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart3
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Signature certificate branch 3 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData

/-! Signature certificate branch 3 -/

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
private def SignaturePart3 : DpllTree :=
(.units [(121915, 7, false), (122027, 21, false), (122043, 23, false), (122171, 39, false), (122267, 51, false), (122299, 55, false),
(122531, 84, false), (122539, 85, false), (122555, 87, false), (122651, 99, false), (122675, 102, false), (122683, 103, false), (122755,
112, false), (122771, 114, false), (122779, 115, false), (122787, 116, false), (122795, 117, false), (122803, 118, false), (122204, 43,
true), (122236, 47, true), (122332, 59, true), (122348, 61, true), (122356, 62, true), (122492, 79, true), (122588, 91, true), (122612, 94,
true), (122708, 106, true), (122716, 107, true), (122732, 109, true), (122740, 110, true), (124860, 121, true), (125779, 122, true),
(126299, 123, true), (128491, 125, true), (129523, 126, true), (21572, 29, false), (32940, 53, false), (56755, 54, false), (65596, 71,
false), (86036, 86, false), (86084, 92, false), (89755, 83, false), (106283, 101, false), (114700, 113, false)] (.branch 11 (.units [(11324,
15, false), (16476, 27, false), (21628, 31, false), (31987, 30, false), (43100, 42, true), (46204, 45, true), (47443, 46, true), (59731, 58,
true), (6823965, 60, true), (65628, 75, false), (78972, 77, true), (79996, 78, true), (10496045, 90, true), (95851, 93, true), (12591133,
104, true), (108355, 105, true), (111427, 108, true), (123715, 120, true), (127459, 124, true), (91820, 89, true)] (.branch 57 (.done 203)
(.done 204))) (.units [(15451, 15, true), (27739, 27, true), (31835, 31, true), (76891, 75, true), (30908, 30, true)] (.branch 104 (.units
[(106508, 105, false), (106532, 108, false), (106836, 42, true), (115524, 120, false), (119620, 124, false), (123340, 57, true), (123348,
58, true), (10526765, 45, true), (123596, 89, true), (123604, 90, true), (123628, 93, true), (127459, 60, false), (47443, 46, true), (87660,
77, true)] (.branch 78 (.done 93) (.done 94))) (.units [(108355, 105, true), (111427, 108, true), (123715, 120, true), (127811, 124, true),
(119268, 60, true)] (.branch 42 (.units [(43044, 46, false), (43140, 58, false), (5248021, 45, true), (9078853, 77, true), (10518613, 90,
true), (10651717, 89, true), (95851, 93, true)] (.branch 57 (.branch 78 (.done 197) (.done 205)) (.branch 78 (.done 198) (.done 206))))
(.units [(47443, 46, true), (59731, 58, true)] (.branch 93 (.units [(95851, 77, false), (95947, 89, false), (11539477, 90, true), (10518637,
45, true)] (.branch 57 (.branch 78 (.done 185) (.done 187)) (.branch 78 (.done 186) (.done 188)))) (.units [(87660, 77, true), (91820, 89,
true)] (.branch 45 (.branch 57 (.branch 78 (.branch 90 (.done 189) (.done 199)) (.branch 90 (.done 193) (.done 207))) (.branch 78 (.branch
90 (.done 191) (.done 201)) (.branch 90 (.done 195) (.done 209)))) (.branch 57 (.branch 78 (.branch 90 (.done 190) (.done 200)) (.branch 90
(.done 194) (.done 208))) (.branch 78 (.branch 90 (.done 192) (.done 202)) (.branch 90 (.done 196) (.done 210))))))))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
