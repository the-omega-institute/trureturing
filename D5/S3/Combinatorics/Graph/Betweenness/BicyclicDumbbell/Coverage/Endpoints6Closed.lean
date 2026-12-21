/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints6Closed
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify the complete endpoint enumeration on six vertices. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part00
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part01
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part02
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part03
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part04
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part05
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part06
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part07
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part08
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part09
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part10
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part11
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part12
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part13
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part14
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part15
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part16
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part17
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part18
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Endpoints.Six.Endpoint6Part19
namespace MostafaLeaf
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem allEndpoints6 :
    ∀ a ∈ coreEndpoints 6, EndpointClassified families6 a := by
  intro a ha
  obtain ⟨startPair, hp, hs⟩ := mem_endpoint_prefix (k := 6) (m := 5) ha
  rw [prefixes6_eq] at hp
  simp only [pairs6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact classify6_0 a hs
  · exact classify6_1 a hs
  · exact classify6_2 a hs
  · exact classify6_3 a hs
  · exact classify6_4 a hs
  · exact classify6_5 a hs
  · exact classify6_6 a hs
  · exact classify6_7 a hs
  · exact classify6_8 a hs
  · exact classify6_9 a hs
  · exact classify6_10 a hs
  · exact classify6_11 a hs
  · exact classify6_12 a hs
  · exact classify6_13 a hs
  · exact classify6_14 a hs
  · exact classify6_15 a hs
  · exact classify6_16 a hs
  · exact classify6_17 a hs
  · exact classify6_18 a hs
  · exact classify6_19 a hs
  · exact classify6_20 a hs
  · exact classify6_21 a hs
  · exact classify6_22 a hs
  · exact classify6_23 a hs
  · exact classify6_24 a hs
  · exact classify6_25 a hs
  · exact classify6_26 a hs
  · exact classify6_27 a hs
  · exact classify6_28 a hs
  · exact classify6_29 a hs
  · exact classify6_30 a hs
  · exact classify6_31 a hs
  · exact classify6_32 a hs
  · exact classify6_33 a hs
  · exact classify6_34 a hs
  · exact classify6_35 a hs
  · exact classify6_36 a hs
  · exact classify6_37 a hs
  · exact classify6_38 a hs
  · exact classify6_39 a hs
  · exact classify6_40 a hs
  · exact classify6_41 a hs
  · exact classify6_42 a hs
  · exact classify6_43 a hs
  · exact classify6_44 a hs
  · exact classify6_45 a hs
  · exact classify6_46 a hs
  · exact classify6_47 a hs
  · exact classify6_48 a hs
  · exact classify6_49 a hs
  · exact classify6_50 a hs
  · exact classify6_51 a hs
  · exact classify6_52 a hs
  · exact classify6_53 a hs
  · exact classify6_54 a hs
  · exact classify6_55 a hs
  · exact classify6_56 a hs
  · exact classify6_57 a hs
  · exact classify6_58 a hs
  · exact classify6_59 a hs
  · exact classify6_60 a hs
  · exact classify6_61 a hs
  · exact classify6_62 a hs
  · exact classify6_63 a hs
  · exact classify6_64 a hs
  · exact classify6_65 a hs
  · exact classify6_66 a hs
  · exact classify6_67 a hs
  · exact classify6_68 a hs
  · exact classify6_69 a hs
  · exact classify6_70 a hs
  · exact classify6_71 a hs
  · exact classify6_72 a hs
  · exact classify6_73 a hs
  · exact classify6_74 a hs
  · exact classify6_75 a hs
  · exact classify6_76 a hs
  · exact classify6_77 a hs
  · exact classify6_78 a hs
  · exact classify6_79 a hs
  · exact classify6_80 a hs
  · exact classify6_81 a hs
  · exact classify6_82 a hs
  · exact classify6_83 a hs
  · exact classify6_84 a hs
  · exact classify6_85 a hs
  · exact classify6_86 a hs
  · exact classify6_87 a hs
  · exact classify6_88 a hs
  · exact classify6_89 a hs
  · exact classify6_90 a hs
  · exact classify6_91 a hs
  · exact classify6_92 a hs
  · exact classify6_93 a hs
  · exact classify6_94 a hs
  · exact classify6_95 a hs
  · exact classify6_96 a hs
  · exact classify6_97 a hs
  · exact classify6_98 a hs
  · exact classify6_99 a hs
  · exact classify6_100 a hs
  · exact classify6_101 a hs
  · exact classify6_102 a hs
  · exact classify6_103 a hs
  · exact classify6_104 a hs
  · exact classify6_105 a hs
  · exact classify6_106 a hs
  · exact classify6_107 a hs
  · exact classify6_108 a hs
  · exact classify6_109 a hs
  · exact classify6_110 a hs
  · exact classify6_111 a hs
  · exact classify6_112 a hs
  · exact classify6_113 a hs
  · exact classify6_114 a hs
  · exact classify6_115 a hs
  · exact classify6_116 a hs
  · exact classify6_117 a hs
  · exact classify6_118 a hs
  · exact classify6_119 a hs
  · exact classify6_120 a hs
  · exact classify6_121 a hs
  · exact classify6_122 a hs
  · exact classify6_123 a hs
  · exact classify6_124 a hs
  · exact classify6_125 a hs
  · exact classify6_126 a hs
  · exact classify6_127 a hs
  · exact classify6_128 a hs
  · exact classify6_129 a hs
  · exact classify6_130 a hs
  · exact classify6_131 a hs
  · exact classify6_132 a hs
  · exact classify6_133 a hs
  · exact classify6_134 a hs
  · exact classify6_135 a hs
  · exact classify6_136 a hs
  · exact classify6_137 a hs
  · exact classify6_138 a hs
  · exact classify6_139 a hs
  · exact classify6_140 a hs
  · exact classify6_141 a hs
  · exact classify6_142 a hs
  · exact classify6_143 a hs
  · exact classify6_144 a hs
  · exact classify6_145 a hs
  · exact classify6_146 a hs
  · exact classify6_147 a hs
  · exact classify6_148 a hs
  · exact classify6_149 a hs
  · exact classify6_150 a hs
  · exact classify6_151 a hs
  · exact classify6_152 a hs
  · exact classify6_153 a hs
  · exact classify6_154 a hs
  · exact classify6_155 a hs
  · exact classify6_156 a hs
end MostafaLeaf
