/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks09
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Kernel checks of repeated coefficient bounds in polar quadrature. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SharedQuadrature.Tables

open NymanTaylor

namespace NymanTaylor.SharedQuadrature

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem check1152 : jetTableRefines 5 (table1007.sub table1008) table1009 = true := by decide +kernel

theorem check1153 : jetTableRefines 5 (table1009.add table180) table1010 = true := by decide +kernel

theorem check1154 : jetTableRefines 5 (table45.mul table969) table1011 = true := by decide +kernel

theorem check1155 : jetTableRefines 5 (table1001.sub table1011) table1012 = true := by decide +kernel

theorem check1156 : jetTableRefines 5 (table247.mul table1006) table1013 = true := by decide +kernel

theorem check1157 : jetTableRefines 5 (table1012.sub table1013) table1014 = true := by decide +kernel

theorem check1158 : jetTableRefines 5 (table325.mul table1006) table1015 = true := by decide +kernel

theorem check1159 : jetTableRefines 5 (table1015.mul table246) table349 = true := by decide +kernel

theorem check1160 : jetTableRefines 5 (table1006.mul table12) table12 = true := by decide +kernel

theorem check1161 : jetTableRefines 5 (table992.mul table956) table1016 = true := by decide +kernel

theorem check1162 : jetTableRefines 5 (table36.mul table1016) table1017 = true := by decide +kernel

theorem check1163 : jetTableRefines 5 (table1017.mul table994) table1018 = true := by decide +kernel

theorem check1164 : jetTableRefines 5 (table21.mul table967) table967 = true := by decide +kernel

theorem check1165 : jetTableRefines 5 (table967.mul table967) table1019 = true := by decide +kernel

theorem check1166 : jetTableRefines 5 (table969.sub table24) table1020 = true := by decide +kernel

theorem check1167 : jetTableRefines 5 (table366.mul table1020) table1021 = true := by decide +kernel

theorem check1168 : jetTableRefines 5 (table393.mul table1020) table1022 = true := by decide +kernel

theorem check1169 : jetTableRefines 5 (table389.add table1022) table1023 = true := by decide +kernel

theorem check1170 : jetTableRefines 5 (table21.mul table1020) table1020 = true := by decide +kernel

theorem check1171 : jetTableRefines 5 (table1020.mul table1020) table1024 = true := by decide +kernel

theorem check1172 : jetTableRefines 5 (table397.mul table1024) table1025 = true := by decide +kernel

theorem check1173 : jetTableRefines 5 (table1026.add table950) table1027 = true := by decide +kernel

theorem check1174 : jetTableRefines 5 (table427.mul table1027) table1028 = true := by decide +kernel

theorem check1175 : jetTableRefines 5 (table8.add table1028) table1029 = true := by decide +kernel

theorem check1176 : jetTableRefines 5 (table1.mul table1029) table1030 = true := by decide +kernel

theorem check1177 : jetTableRefines 5 (table21.sub table1030) table1031 = true := by decide +kernel

theorem check1178 : replayReciprocal 5 table1032 table1033 = true := by decide +kernel

theorem check1179 : jetTableRefines 5 (table62.mul table1033) table888 = true := by decide +kernel

theorem check1180 : jetTableRefines 5 (table98.mul table1033) table1034 = true := by decide +kernel

theorem check1181 : jetTableRefines 5 (table21.mul table1034) table1034 = true := by decide +kernel

theorem check1182 : jetTableRefines 5 (table1034.mul table1034) table1035 = true := by decide +kernel

theorem check1183 : jetTableRefines 5 (table57.mul table1033) table1036 = true := by decide +kernel

theorem check1184 : jetTableRefines 5 (table12.add table1036) table1036 = true := by decide +kernel

theorem check1185 : jetTableRefines 5 (table21.mul table1036) table1036 = true := by decide +kernel

theorem check1186 : jetTableRefines 5 (table1036.mul table1036) table1037 = true := by decide +kernel

theorem check1187 : jetTableRefines 5 (table12.add table1037) table1037 = true := by decide +kernel

theorem check1188 : jetTableRefines 5 (table1037.add table1037) table1038 = true := by decide +kernel

theorem check1189 : jetTableRefines 5 (table144.mul table1039) table1040 = true := by decide +kernel

theorem check1190 : jetTableRefines 5 (table21.mul table1041) table1041 = true := by decide +kernel

theorem check1191 : jetTableRefines 5 (table1029.sub table4) table1042 = true := by decide +kernel

theorem check1192 : jetTableRefines 5 (table25.mul table1042) table1043 = true := by decide +kernel

theorem check1193 : jetTableRefines 5 (table25.mul table1031) table1044 = true := by decide +kernel

theorem check1194 : replayReciprocal 5 table1031 table1045 = true := by decide +kernel

theorem check1195 : jetTableRefines 5 (table186.mul table1043) table1046 = true := by decide +kernel

theorem check1196 : jetTableRefines 5 (table182.sub table1046) table1047 = true := by decide +kernel

theorem check1197 : jetTableRefines 5 (table1.mul table1043) table1048 = true := by decide +kernel

theorem check1198 : jetTableRefines 5 (table21.mul table1048) table1048 = true := by decide +kernel

theorem check1199 : jetTableRefines 5 (table1048.mul table1048) table1049 = true := by decide +kernel

theorem check1200 : jetTableRefines 5 (table191.mul table1049) table1050 = true := by decide +kernel

theorem check1201 : jetTableRefines 5 (table1047.sub table1050) table1051 = true := by decide +kernel

theorem check1202 : jetTableRefines 5 (table21.mul table1044) table1044 = true := by decide +kernel

theorem check1203 : jetTableRefines 5 (table1044.mul table1044) table1052 = true := by decide +kernel

theorem check1204 : jetTableRefines 5 (table1052.mul table1044) table1053 = true := by decide +kernel

theorem check1205 : jetTableRefines 5 (table191.mul table1053) table1054 = true := by decide +kernel

theorem check1206 : jetTableRefines 5 (table197.mul table1052) table1055 = true := by decide +kernel

theorem check1207 : jetTableRefines 5 (table1054.sub table1055) table1056 = true := by decide +kernel

theorem check1208 : jetTableRefines 5 (table200.mul table1044) table1057 = true := by decide +kernel

theorem check1209 : jetTableRefines 5 (table1056.add table1057) table1058 = true := by decide +kernel

theorem check1210 : jetTableRefines 5 (table1058.sub table203) table1059 = true := by decide +kernel

theorem check1211 : jetTableRefines 5 (table1043.mul table1051) table1060 = true := by decide +kernel

theorem check1212 : jetTableRefines 5 (table21.mul table1031) table1031 = true := by decide +kernel

theorem check1213 : jetTableRefines 5 (table1031.mul table1031) table1061 = true := by decide +kernel

theorem check1214 : replayReciprocal 5 table1061 table1062 = true := by decide +kernel

theorem check1215 : jetTableRefines 5 (table1061.mul table1031) table1063 = true := by decide +kernel

theorem check1216 : jetTableRefines 5 (table1063.mul table1031) table1064 = true := by decide +kernel

theorem check1217 : replayReciprocal 5 table1064 table1065 = true := by decide +kernel

theorem check1218 : jetTableRefines 5 (table1064.mul table1031) table1066 = true := by decide +kernel

theorem check1219 : jetTableRefines 5 (table1066.mul table1031) table1067 = true := by decide +kernel

theorem check1220 : jetTableRefines 5 (table36.mul table1067) table1068 = true := by decide +kernel

theorem check1221 : jetTableRefines 5 (table21.sub table1044) table1069 = true := by decide +kernel

theorem check1222 : jetTableRefines 5 (table21.mul table1069) table1069 = true := by decide +kernel

theorem check1223 : jetTableRefines 5 (table1069.mul table1069) table1070 = true := by decide +kernel

theorem check1224 : jetTableRefines 5 (table1068.mul table1070) table1071 = true := by decide +kernel

theorem check1225 : jetTableRefines 5 (table12.mul table1053) table12 = true := by decide +kernel

theorem check1226 : jetTableRefines 5 (table1053.mul table1044) table1072 = true := by decide +kernel

theorem check1227 : jetTableRefines 5 (table248.mul table1072) table250 = true := by decide +kernel

theorem check1228 : jetTableRefines 5 (table252.mul table1053) table253 = true := by decide +kernel

theorem check1229 : jetTableRefines 5 (table256.mul table1052) table257 = true := by decide +kernel

theorem check1230 : jetTableRefines 5 (table246.mul table1044) table259 = true := by decide +kernel

theorem check1231 : jetTableRefines 5 (table247.mul table1072) table1073 = true := by decide +kernel

theorem check1232 : jetTableRefines 5 (table282.mul table1052) table1074 = true := by decide +kernel

theorem check1233 : jetTableRefines 5 (table285.mul table1044) table1075 = true := by decide +kernel

theorem check1234 : jetTableRefines 5 (table248.mul table1052) table289 = true := by decide +kernel

theorem check1235 : jetTableRefines 5 (table290.mul table1044) table291 = true := by decide +kernel

theorem check1236 : jetTableRefines 5 (table247.mul table1052) table1076 = true := by decide +kernel

theorem check1237 : jetTableRefines 5 (table304.mul table1044) table1077 = true := by decide +kernel

theorem check1238 : jetTableRefines 5 (table1070.mul table1069) table1078 = true := by decide +kernel

theorem check1239 : jetTableRefines 5 (table1066.mul table1078) table1079 = true := by decide +kernel

theorem check1240 : jetTableRefines 5 (table1080.mul table10) table1081 = true := by decide +kernel

theorem check1241 : jetTableRefines 5 (table1081.add table12) table1081 = true := by decide +kernel

theorem check1242 : jetTableRefines 5 (table1082.add table1081) table1083 = true := by decide +kernel

theorem check1243 : jetTableRefines 5 (table427.mul table1083) table1084 = true := by decide +kernel

theorem check1244 : jetTableRefines 5 (table6.add table1084) table1085 = true := by decide +kernel

theorem check1245 : jetTableRefines 5 (table1.mul table1085) table1086 = true := by decide +kernel

theorem check1246 : jetTableRefines 5 (table21.mul table1086) table1086 = true := by decide +kernel

theorem check1247 : jetTableRefines 5 (table1086.mul table1086) table1087 = true := by decide +kernel

theorem check1248 : jetTableRefines 5 (table1087.mul table85) table1088 = true := by decide +kernel

theorem check1249 : jetTableRefines 5 (table1086.mul table30) table1089 = true := by decide +kernel

theorem check1250 : jetTableRefines 5 (table1086.mul table115) table799 = true := by decide +kernel

theorem check1251 : jetTableRefines 5 (table1086.mul table139) table1090 = true := by decide +kernel

theorem check1252 : jetTableRefines 5 (table144.mul table1091) table1092 = true := by decide +kernel

theorem check1253 : jetTableRefines 5 (table21.mul table1093) table1093 = true := by decide +kernel

theorem check1254 : jetTableRefines 5 (table1086.mul table85) table1094 = true := by decide +kernel

theorem check1255 : jetTableRefines 5 (table21.mul table1085) table1085 = true := by decide +kernel

theorem check1256 : jetTableRefines 5 (table1085.mul table1085) table1095 = true := by decide +kernel

theorem check1257 : jetTableRefines 5 (table1.mul table1095) table1096 = true := by decide +kernel

theorem check1258 : jetTableRefines 5 (table1095.mul table1085) table1097 = true := by decide +kernel

theorem check1259 : jetTableRefines 5 (table1097.mul table1085) table1098 = true := by decide +kernel

theorem check1260 : jetTableRefines 5 (table215.mul table1098) table1099 = true := by decide +kernel

theorem check1261 : jetTableRefines 5 (table36.mul table1097) table1100 = true := by decide +kernel

theorem check1262 : replayReciprocal 5 table1100 table1101 = true := by decide +kernel

theorem check1263 : replayReciprocal 5 table1097 table1102 = true := by decide +kernel

theorem check1264 : jetTableRefines 5 (table1103.add table1081) table1104 = true := by decide +kernel

theorem check1265 : jetTableRefines 5 (table427.mul table1104) table1105 = true := by decide +kernel

theorem check1266 : jetTableRefines 5 (table6.add table1105) table1106 = true := by decide +kernel

theorem check1267 : jetTableRefines 5 (table1.mul table1106) table1107 = true := by decide +kernel

theorem check1268 : jetTableRefines 5 (table21.mul table1107) table1107 = true := by decide +kernel

theorem check1269 : jetTableRefines 5 (table1107.mul table1107) table1108 = true := by decide +kernel

theorem check1270 : jetTableRefines 5 (table1108.mul table85) table1109 = true := by decide +kernel

theorem check1271 : jetTableRefines 5 (table1107.mul table30) table1110 = true := by decide +kernel

theorem check1272 : jetTableRefines 5 (table1107.mul table115) table894 = true := by decide +kernel

theorem check1273 : jetTableRefines 5 (table1107.mul table139) table1111 = true := by decide +kernel

theorem check1274 : jetTableRefines 5 (table144.mul table1112) table1113 = true := by decide +kernel

theorem check1275 : jetTableRefines 5 (table21.mul table1114) table1114 = true := by decide +kernel

theorem check1276 : jetTableRefines 5 (table1107.mul table85) table1115 = true := by decide +kernel

theorem check1277 : jetTableRefines 5 (table21.mul table1106) table1106 = true := by decide +kernel

theorem check1278 : jetTableRefines 5 (table1106.mul table1106) table1116 = true := by decide +kernel

theorem check1279 : jetTableRefines 5 (table1.mul table1116) table1117 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
