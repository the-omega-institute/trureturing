/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart2
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart2
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Signature certificate branch 2 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData

/-! Signature certificate branch 2 -/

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
private def SignaturePart2 : DpllTree :=
(.units [(113723, 7, false), (113755, 11, false), (113787, 15, false), (114003, 42, false), (114011, 43, false), (114043, 47, false),
(114235, 71, false), (114283, 77, false), (114299, 79, false), (114475, 101, false), (114483, 102, false), (114491, 103, false), (114499,
104, false), (114515, 106, false), (114523, 107, false), (114531, 108, false), (114539, 109, false), (114547, 110, false), (114108, 55,
true), (114156, 61, true), (114164, 62, true), (114348, 85, true), (114364, 87, true), (114396, 91, true), (114412, 93, true), (114420, 94,
true), (118652, 115, true), (119676, 116, true), (120491, 117, true), (121763, 118, true), (122299, 119, true), (124796, 121, true),
(126683, 123, true), (127907, 124, true), (128491, 125, true), (129523, 126, true), (16476, 27, false), (32828, 39, false), (43044, 46,
false), (43140, 58, false), (48491, 45, false), (65628, 75, false), (81523, 78, false), (106267, 99, false), (106508, 105, false)] (.branch
21 (.units [(21564, 23, false), (21572, 29, false), (21628, 31, false), (31987, 30, false), (32940, 53, false), (52412, 51, true), (55484,
54, true), (60827, 59, true), (5263389, 60, true), (85180, 83, true), (86188, 84, true), (88739, 86, true), (9715757, 90, true), (94883, 92,
true), (12599341, 112, true), (116611, 113, true), (117635, 114, true), (123779, 120, true), (125651, 122, true), (58716, 57, true)]
(.branch 89 (.done 269) (.done 280))) (.units [(23723, 23, true), (29867, 29, true), (31915, 31, true), (54443, 53, true), (30844, 30,
true)] (.branch 112 (.units [(114700, 113, false), (114708, 114, false), (115364, 84, true), (115524, 120, false), (115540, 122, false),
(123340, 57, true), (123356, 59, true), (123364, 60, true), (10526749, 83, true), (123596, 89, true), (123620, 92, true), (125651, 90,
false), (52572, 51, true), (88739, 86, true)] (.branch 54 (.done 152) (.done 153))) (.units [(116611, 113, true), (117635, 114, true),
(123779, 120, true), (125827, 122, true), (109268, 90, true)] (.branch 84 (.units [(86036, 86, false), (86084, 92, false), (10489885, 83,
true), (8948869, 51, true), (8429733, 60, true), (8955013, 57, true), (60827, 59, true)] (.branch 54 (.branch 89 (.done 256) (.done 258))
(.branch 89 (.done 257) (.done 259)))) (.units [(88739, 86, true), (94883, 92, true)] (.branch 59 (.units [(60827, 51, false), (60875, 57,
false), (7344157, 60, true), (8429725, 83, true)] (.branch 54 (.branch 89 (.done 266) (.done 277)) (.branch 89 (.done 267) (.done 278))))
(.units [(52572, 51, true), (58716, 57, true)] (.branch 54 (.branch 60 (.branch 83 (.branch 89 (.done 260) (.done 271)) (.branch 89 (.done
264) (.done 275))) (.branch 83 (.branch 89 (.done 262) (.done 273)) (.branch 89 (.done 268) (.done 279)))) (.branch 60 (.branch 83 (.branch
89 (.done 261) (.done 272)) (.branch 89 (.done 265) (.done 276))) (.branch 83 (.branch 89 (.done 263) (.done 274)) (.branch 89 (.done 270)
(.done 281))))))))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
