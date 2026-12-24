/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SharedQuadrature/Checks08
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

theorem check1024 : replayReciprocal 5 table884 table906 = true := by decide +kernel

theorem check1025 : jetTableRefines 5 (table186.mul table904) table907 = true := by decide +kernel

theorem check1026 : jetTableRefines 5 (table182.sub table907) table908 = true := by decide +kernel

theorem check1027 : jetTableRefines 5 (table1.mul table904) table909 = true := by decide +kernel

theorem check1028 : jetTableRefines 5 (table21.mul table909) table909 = true := by decide +kernel

theorem check1029 : jetTableRefines 5 (table909.mul table909) table910 = true := by decide +kernel

theorem check1030 : jetTableRefines 5 (table191.mul table910) table911 = true := by decide +kernel

theorem check1031 : jetTableRefines 5 (table908.sub table911) table912 = true := by decide +kernel

theorem check1032 : jetTableRefines 5 (table21.mul table905) table905 = true := by decide +kernel

theorem check1033 : jetTableRefines 5 (table905.mul table905) table913 = true := by decide +kernel

theorem check1034 : jetTableRefines 5 (table913.mul table905) table914 = true := by decide +kernel

theorem check1035 : jetTableRefines 5 (table191.mul table914) table915 = true := by decide +kernel

theorem check1036 : jetTableRefines 5 (table197.mul table913) table916 = true := by decide +kernel

theorem check1037 : jetTableRefines 5 (table915.sub table916) table917 = true := by decide +kernel

theorem check1038 : jetTableRefines 5 (table200.mul table905) table918 = true := by decide +kernel

theorem check1039 : jetTableRefines 5 (table917.add table918) table919 = true := by decide +kernel

theorem check1040 : jetTableRefines 5 (table919.sub table203) table920 = true := by decide +kernel

theorem check1041 : jetTableRefines 5 (table904.mul table912) table921 = true := by decide +kernel

theorem check1042 : jetTableRefines 5 (table21.mul table880) table880 = true := by decide +kernel

theorem check1043 : jetTableRefines 5 (table880.mul table880) table922 = true := by decide +kernel

theorem check1044 : jetTableRefines 5 (table1.mul table922) table923 = true := by decide +kernel

theorem check1045 : jetTableRefines 5 (table21.mul table884) table884 = true := by decide +kernel

theorem check1046 : jetTableRefines 5 (table884.mul table884) table924 = true := by decide +kernel

theorem check1047 : replayReciprocal 5 table924 table925 = true := by decide +kernel

theorem check1048 : jetTableRefines 5 (table922.mul table880) table926 = true := by decide +kernel

theorem check1049 : jetTableRefines 5 (table926.mul table880) table927 = true := by decide +kernel

theorem check1050 : jetTableRefines 5 (table215.mul table927) table928 = true := by decide +kernel

theorem check1051 : jetTableRefines 5 (table924.mul table884) table929 = true := by decide +kernel

theorem check1052 : jetTableRefines 5 (table929.mul table884) table930 = true := by decide +kernel

theorem check1053 : replayReciprocal 5 table930 table931 = true := by decide +kernel

theorem check1054 : jetTableRefines 5 (table930.mul table884) table932 = true := by decide +kernel

theorem check1055 : jetTableRefines 5 (table932.mul table884) table933 = true := by decide +kernel

theorem check1056 : jetTableRefines 5 (table36.mul table933) table934 = true := by decide +kernel

theorem check1057 : jetTableRefines 5 (table21.sub table905) table935 = true := by decide +kernel

theorem check1058 : jetTableRefines 5 (table21.mul table935) table935 = true := by decide +kernel

theorem check1059 : jetTableRefines 5 (table935.mul table935) table936 = true := by decide +kernel

theorem check1060 : jetTableRefines 5 (table934.mul table936) table937 = true := by decide +kernel

theorem check1061 : jetTableRefines 5 (table36.mul table926) table938 = true := by decide +kernel

theorem check1062 : replayReciprocal 5 table938 table939 = true := by decide +kernel

theorem check1063 : jetTableRefines 5 (table12.mul table914) table12 = true := by decide +kernel

theorem check1064 : jetTableRefines 5 (table914.mul table905) table940 = true := by decide +kernel

theorem check1065 : jetTableRefines 5 (table248.mul table940) table250 = true := by decide +kernel

theorem check1066 : jetTableRefines 5 (table252.mul table914) table253 = true := by decide +kernel

theorem check1067 : jetTableRefines 5 (table256.mul table913) table257 = true := by decide +kernel

theorem check1068 : jetTableRefines 5 (table246.mul table905) table259 = true := by decide +kernel

theorem check1069 : jetTableRefines 5 (table247.mul table940) table941 = true := by decide +kernel

theorem check1070 : jetTableRefines 5 (table282.mul table913) table942 = true := by decide +kernel

theorem check1071 : jetTableRefines 5 (table285.mul table905) table943 = true := by decide +kernel

theorem check1072 : jetTableRefines 5 (table248.mul table913) table289 = true := by decide +kernel

theorem check1073 : jetTableRefines 5 (table290.mul table905) table291 = true := by decide +kernel

theorem check1074 : jetTableRefines 5 (table247.mul table913) table944 = true := by decide +kernel

theorem check1075 : jetTableRefines 5 (table304.mul table905) table945 = true := by decide +kernel

theorem check1076 : jetTableRefines 5 (table936.mul table935) table946 = true := by decide +kernel

theorem check1077 : jetTableRefines 5 (table932.mul table946) table947 = true := by decide +kernel

theorem check1078 : replayReciprocal 5 table926 table948 = true := by decide +kernel

theorem check1079 : jetTableRefines 5 (table949.mul table10) table950 = true := by decide +kernel

theorem check1080 : jetTableRefines 5 (table950.add table12) table950 = true := by decide +kernel

theorem check1081 : jetTableRefines 5 (table951.add table950) table952 = true := by decide +kernel

theorem check1082 : jetTableRefines 5 (table427.mul table952) table953 = true := by decide +kernel

theorem check1083 : jetTableRefines 5 (table8.add table953) table954 = true := by decide +kernel

theorem check1084 : jetTableRefines 5 (table1.mul table954) table955 = true := by decide +kernel

theorem check1085 : jetTableRefines 5 (table21.sub table955) table956 = true := by decide +kernel

theorem check1086 : replayReciprocal 5 table957 table958 = true := by decide +kernel

theorem check1087 : jetTableRefines 5 (table62.mul table958) table793 = true := by decide +kernel

theorem check1088 : jetTableRefines 5 (table98.mul table958) table959 = true := by decide +kernel

theorem check1089 : jetTableRefines 5 (table21.mul table959) table959 = true := by decide +kernel

theorem check1090 : jetTableRefines 5 (table959.mul table959) table960 = true := by decide +kernel

theorem check1091 : jetTableRefines 5 (table57.mul table958) table961 = true := by decide +kernel

theorem check1092 : jetTableRefines 5 (table12.add table961) table961 = true := by decide +kernel

theorem check1093 : jetTableRefines 5 (table21.mul table961) table961 = true := by decide +kernel

theorem check1094 : jetTableRefines 5 (table961.mul table961) table962 = true := by decide +kernel

theorem check1095 : jetTableRefines 5 (table12.add table962) table962 = true := by decide +kernel

theorem check1096 : jetTableRefines 5 (table962.add table962) table963 = true := by decide +kernel

theorem check1097 : jetTableRefines 5 (table144.mul table964) table965 = true := by decide +kernel

theorem check1098 : jetTableRefines 5 (table21.mul table966) table966 = true := by decide +kernel

theorem check1099 : jetTableRefines 5 (table954.sub table4) table967 = true := by decide +kernel

theorem check1100 : jetTableRefines 5 (table25.mul table967) table968 = true := by decide +kernel

theorem check1101 : jetTableRefines 5 (table25.mul table956) table969 = true := by decide +kernel

theorem check1102 : replayReciprocal 5 table956 table970 = true := by decide +kernel

theorem check1103 : jetTableRefines 5 (table186.mul table968) table971 = true := by decide +kernel

theorem check1104 : jetTableRefines 5 (table182.sub table971) table972 = true := by decide +kernel

theorem check1105 : jetTableRefines 5 (table1.mul table968) table973 = true := by decide +kernel

theorem check1106 : jetTableRefines 5 (table21.mul table973) table973 = true := by decide +kernel

theorem check1107 : jetTableRefines 5 (table973.mul table973) table974 = true := by decide +kernel

theorem check1108 : jetTableRefines 5 (table191.mul table974) table975 = true := by decide +kernel

theorem check1109 : jetTableRefines 5 (table972.sub table975) table976 = true := by decide +kernel

theorem check1110 : jetTableRefines 5 (table21.mul table969) table969 = true := by decide +kernel

theorem check1111 : jetTableRefines 5 (table969.mul table969) table977 = true := by decide +kernel

theorem check1112 : jetTableRefines 5 (table977.mul table969) table978 = true := by decide +kernel

theorem check1113 : jetTableRefines 5 (table191.mul table978) table979 = true := by decide +kernel

theorem check1114 : jetTableRefines 5 (table197.mul table977) table980 = true := by decide +kernel

theorem check1115 : jetTableRefines 5 (table979.sub table980) table981 = true := by decide +kernel

theorem check1116 : jetTableRefines 5 (table200.mul table969) table982 = true := by decide +kernel

theorem check1117 : jetTableRefines 5 (table981.add table982) table983 = true := by decide +kernel

theorem check1118 : jetTableRefines 5 (table983.sub table203) table984 = true := by decide +kernel

theorem check1119 : jetTableRefines 5 (table968.mul table976) table985 = true := by decide +kernel

theorem check1120 : jetTableRefines 5 (table21.mul table956) table956 = true := by decide +kernel

theorem check1121 : jetTableRefines 5 (table956.mul table956) table986 = true := by decide +kernel

theorem check1122 : replayReciprocal 5 table986 table987 = true := by decide +kernel

theorem check1123 : jetTableRefines 5 (table986.mul table956) table988 = true := by decide +kernel

theorem check1124 : jetTableRefines 5 (table988.mul table956) table989 = true := by decide +kernel

theorem check1125 : replayReciprocal 5 table989 table990 = true := by decide +kernel

theorem check1126 : jetTableRefines 5 (table989.mul table956) table991 = true := by decide +kernel

theorem check1127 : jetTableRefines 5 (table991.mul table956) table992 = true := by decide +kernel

theorem check1128 : jetTableRefines 5 (table36.mul table992) table993 = true := by decide +kernel

theorem check1129 : jetTableRefines 5 (table21.sub table969) table994 = true := by decide +kernel

theorem check1130 : jetTableRefines 5 (table21.mul table994) table994 = true := by decide +kernel

theorem check1131 : jetTableRefines 5 (table994.mul table994) table995 = true := by decide +kernel

theorem check1132 : jetTableRefines 5 (table993.mul table995) table996 = true := by decide +kernel

theorem check1133 : jetTableRefines 5 (table12.mul table978) table12 = true := by decide +kernel

theorem check1134 : jetTableRefines 5 (table978.mul table969) table997 = true := by decide +kernel

theorem check1135 : jetTableRefines 5 (table248.mul table997) table250 = true := by decide +kernel

theorem check1136 : jetTableRefines 5 (table252.mul table978) table253 = true := by decide +kernel

theorem check1137 : jetTableRefines 5 (table256.mul table977) table257 = true := by decide +kernel

theorem check1138 : jetTableRefines 5 (table246.mul table969) table259 = true := by decide +kernel

theorem check1139 : jetTableRefines 5 (table247.mul table997) table998 = true := by decide +kernel

theorem check1140 : jetTableRefines 5 (table282.mul table977) table999 = true := by decide +kernel

theorem check1141 : jetTableRefines 5 (table285.mul table969) table1000 = true := by decide +kernel

theorem check1142 : jetTableRefines 5 (table248.mul table977) table289 = true := by decide +kernel

theorem check1143 : jetTableRefines 5 (table290.mul table969) table291 = true := by decide +kernel

theorem check1144 : jetTableRefines 5 (table247.mul table977) table1001 = true := by decide +kernel

theorem check1145 : jetTableRefines 5 (table304.mul table969) table1002 = true := by decide +kernel

theorem check1146 : jetTableRefines 5 (table995.mul table994) table1003 = true := by decide +kernel

theorem check1147 : jetTableRefines 5 (table991.mul table1003) table1004 = true := by decide +kernel

theorem check1148 : jetTableRefines 5 (table1001.sub table1002) table1005 = true := by decide +kernel

theorem check1149 : jetTableRefines 5 (table1005.add table203) table1006 = true := by decide +kernel

theorem check1150 : jetTableRefines 5 (table337.mul table977) table1007 = true := by decide +kernel

theorem check1151 : jetTableRefines 5 (table282.mul table969) table1008 = true := by decide +kernel

end NymanTaylor.SharedQuadrature
