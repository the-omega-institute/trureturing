/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart0
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/SignaturePart0
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Signature certificate branch 0 -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData

/-! Signature certificate branch 0 -/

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
private def SignaturePart0 : DpllTree :=
(.units [(64571, 7, false), (64603, 11, false), (64635, 15, false), (64683, 21, false), (64699, 23, false), (64763, 31, false), (64851, 42,
false), (64859, 43, false), (64891, 47, false), (64939, 53, false), (64947, 54, false), (64955, 55, false), (64971, 57, false), (64979, 58,
false), (64987, 59, false), (64995, 60, false), (65003, 61, false), (65011, 62, false), (65596, 71, false), (65628, 75, false), (93692, 91,
true), (95740, 93, true), (96764, 94, true), (98011, 95, true), (105980, 103, true), (112124, 109, true), (113148, 110, true), (114491, 111,
true), (118268, 115, true), (119292, 116, true), (120739, 117, true), (121763, 118, true), (122683, 119, true), (123388, 120, true),
(124867, 121, true), (125891, 122, true), (126683, 123, true), (127907, 124, true), (128747, 125, true), (129779, 126, true), (16476, 27,
false), (21572, 29, false), (31987, 30, false), (32828, 39, false), (43044, 46, false), (48491, 45, false), (56731, 51, false)] (.branch 84
(.units [(86036, 86, false), (86084, 92, false), (86188, 85, false), (86204, 87, false), (87660, 77, true), (87676, 79, true), (89755, 83,
false), (91820, 89, true), (10496045, 90, true), (8424613, 99, true), (104108, 101, true), (8429725, 104, true), (108355, 105, true),
(109379, 106, true), (110363, 107, true), (111427, 108, true), (115364, 112, true), (116611, 113, true), (117635, 114, true), (79996, 78,
true)] (.branch 102 (.done 350) (.done 393))) (.units [(87715, 85, true), (88739, 86, true), (89763, 87, true), (94883, 92, true), (85180,
83, true)] (.branch 104 (.units [(106508, 105, false), (106532, 108, false), (106836, 106, false), (106844, 107, false), (109172, 78, true),
(109180, 79, true), (109268, 90, true), (12593197, 101, true), (109364, 102, true), (110363, 99, false), (115524, 112, true), (116611, 113,
true), (117635, 114, true), (78972, 77, true)] (.branch 89 (.done 295) (.done 307))) (.units [(108355, 105, true), (109379, 106, true),
(110403, 107, true), (111427, 108, true), (101724, 99, true)] (.branch 112 (.units [(114700, 113, false), (114708, 114, false), (8437869,
77, true), (8437877, 78, true), (10518613, 90, true), (12599341, 101, true), (81515, 79, true)] (.branch 89 (.branch 102 (.done 245) (.done
251)) (.branch 102 (.done 248) (.done 254)))) (.units [(116611, 113, true), (117635, 114, true)] (.branch 79 (.units [(81515, 77, false),
(81523, 78, false), (9715757, 90, true), (9076821, 101, true)] (.branch 89 (.branch 102 (.done 362) (.done 405)) (.branch 102 (.done 366)
(.done 409)))) (.units [(78972, 77, true), (79996, 78, true)] (.branch 89 (.branch 90 (.branch 101 (.branch 102 (.done 327) (.done 370))
(.branch 102 (.done 358) (.done 401))) (.branch 101 (.branch 102 (.done 331) (.done 374)) (.branch 102 (.done 364) (.done 407)))) (.branch
90 (.branch 101 (.branch 102 (.done 329) (.done 372)) (.branch 102 (.done 360) (.done 403))) (.branch 101 (.branch 102 (.done 333) (.done
376)) (.branch 102 (.done 368) (.done 411))))))))))))))

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
