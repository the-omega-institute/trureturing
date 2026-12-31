/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart4
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart4
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Signature certificate branch 4 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData

/-! Signature certificate branch 4 -/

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
private def SignaturePart4 : DpllTree :=
(.units [(126043, 11, false), (126171, 27, false), (126291, 42, false), (126299, 43, false), (126363, 51, false), (126427, 59, false),
(126619, 83, false), (126667, 89, false), (126683, 91, false), (126787, 104, false), (126803, 106, false), (126811, 107, false), (126851,
112, false), (126859, 113, false), (126875, 115, false), (126915, 120, false), (126923, 121, false), (126931, 122, false), (126140, 23,
true), (126204, 31, true), (126396, 55, true), (126444, 61, true), (126452, 62, true), (126588, 79, true), (126636, 85, true), (126652, 87,
true), (126700, 93, true), (126708, 94, true), (126780, 103, true), (126828, 109, true), (126892, 117, true), (126900, 118, true), (128491,
125, true), (129523, 126, true), (43044, 46, false), (43140, 58, false), (60875, 57, false), (65628, 75, false), (93907, 90, false),
(106508, 105, false), (106532, 108, false), (110363, 99, false), (114708, 114, false)] (.branch 7 (.units [(11324, 15, false), (21564, 21,
true), (29867, 29, true), (30844, 30, true), (32828, 39, false), (43132, 47, false), (48491, 45, false), (54443, 53, true), (7344157, 60,
true), (65596, 71, false), (78972, 77, true), (79996, 78, true), (10489885, 84, true), (88739, 86, true), (94883, 92, true), (12593197, 101,
true), (113267, 110, true), (119459, 116, true), (127459, 124, true), (109364, 102, true)] (.branch 54 (.done 144) (.done 145))) (.units
[(15419, 15, true), (39995, 39, true), (48187, 47, true), (72763, 71, true), (46428, 45, true)] (.branch 84 (.units [(86036, 86, false),
(86084, 92, false), (86188, 21, true), (115364, 116, false), (119212, 53, true), (119220, 54, true), (119596, 101, true), (119604, 102,
true), (119620, 124, false), (12603477, 30, true), (119668, 110, true), (127459, 60, false), (29867, 29, true), (109172, 78, true)] (.branch
77 (.done 56) (.done 57))) (.units [(88739, 86, true), (94883, 92, true), (119459, 116, true), (127651, 124, true), (123364, 60, true)]
(.branch 21 (.units [(21572, 29, false), (2631693, 30, true), (32940, 53, false), (9716773, 78, true), (113267, 110, true), (12599341, 101,
true), (12862501, 102, true)] (.branch 54 (.branch 77 (.done 138) (.done 146)) (.branch 77 (.done 141) (.done 149)))) (.units [(29867, 29,
true), (54443, 53, true)] (.branch 110 (.units [(113267, 78, false), (113459, 102, false), (13117453, 101, true), (12599413, 30, true)]
(.branch 54 (.branch 77 (.done 126) (.done 128)) (.branch 77 (.done 127) (.done 129)))) (.units [(109172, 78, true), (109364, 102, true)]
(.branch 30 (.branch 54 (.branch 77 (.branch 101 (.done 130) (.done 139)) (.branch 101 (.done 134) (.done 147))) (.branch 77 (.branch 101
(.done 132) (.done 142)) (.branch 101 (.done 136) (.done 150)))) (.branch 54 (.branch 77 (.branch 101 (.done 131) (.done 140)) (.branch 101
(.done 135) (.done 148))) (.branch 77 (.branch 101 (.done 133) (.done 143)) (.branch 101 (.done 137) (.done 151))))))))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
