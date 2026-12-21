/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints6Closed
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Replay the endpoint classification on six vertices. -/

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

macro "replayMostafaAllEndpoints6" : term =>
  `(show ∀ a ∈ coreEndpoints 6, EndpointClassified families6 a from by
      intro a ha
      obtain ⟨startPair, hp, hs⟩ := mem_endpoint_prefix (k := 6) (m := 5) ha
      rw [show firstPrefixes 6 = pairs6 from Eq.refl pairs6] at hp
      simp only [pairs6, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq | heq
      · subst startPair
        exact replayMostafaClassify6_0 a hs
      · subst startPair
        exact replayMostafaClassify6_1 a hs
      · subst startPair
        exact replayMostafaClassify6_2 a hs
      · subst startPair
        exact replayMostafaClassify6_3 a hs
      · subst startPair
        exact replayMostafaClassify6_4 a hs
      · subst startPair
        exact replayMostafaClassify6_5 a hs
      · subst startPair
        exact replayMostafaClassify6_6 a hs
      · subst startPair
        exact replayMostafaClassify6_7 a hs
      · subst startPair
        exact replayMostafaClassify6_8 a hs
      · subst startPair
        exact replayMostafaClassify6_9 a hs
      · subst startPair
        exact replayMostafaClassify6_10 a hs
      · subst startPair
        exact replayMostafaClassify6_11 a hs
      · subst startPair
        exact replayMostafaClassify6_12 a hs
      · subst startPair
        exact replayMostafaClassify6_13 a hs
      · subst startPair
        exact replayMostafaClassify6_14 a hs
      · subst startPair
        exact replayMostafaClassify6_15 a hs
      · subst startPair
        exact replayMostafaClassify6_16 a hs
      · subst startPair
        exact replayMostafaClassify6_17 a hs
      · subst startPair
        exact replayMostafaClassify6_18 a hs
      · subst startPair
        exact replayMostafaClassify6_19 a hs
      · subst startPair
        exact replayMostafaClassify6_20 a hs
      · subst startPair
        exact replayMostafaClassify6_21 a hs
      · subst startPair
        exact replayMostafaClassify6_22 a hs
      · subst startPair
        exact replayMostafaClassify6_23 a hs
      · subst startPair
        exact replayMostafaClassify6_24 a hs
      · subst startPair
        exact replayMostafaClassify6_25 a hs
      · subst startPair
        exact replayMostafaClassify6_26 a hs
      · subst startPair
        exact replayMostafaClassify6_27 a hs
      · subst startPair
        exact replayMostafaClassify6_28 a hs
      · subst startPair
        exact replayMostafaClassify6_29 a hs
      · subst startPair
        exact replayMostafaClassify6_30 a hs
      · subst startPair
        exact replayMostafaClassify6_31 a hs
      · subst startPair
        exact replayMostafaClassify6_32 a hs
      · subst startPair
        exact replayMostafaClassify6_33 a hs
      · subst startPair
        exact replayMostafaClassify6_34 a hs
      · subst startPair
        exact replayMostafaClassify6_35 a hs
      · subst startPair
        exact replayMostafaClassify6_36 a hs
      · subst startPair
        exact replayMostafaClassify6_37 a hs
      · subst startPair
        exact replayMostafaClassify6_38 a hs
      · subst startPair
        exact replayMostafaClassify6_39 a hs
      · subst startPair
        exact replayMostafaClassify6_40 a hs
      · subst startPair
        exact replayMostafaClassify6_41 a hs
      · subst startPair
        exact replayMostafaClassify6_42 a hs
      · subst startPair
        exact replayMostafaClassify6_43 a hs
      · subst startPair
        exact replayMostafaClassify6_44 a hs
      · subst startPair
        exact replayMostafaClassify6_45 a hs
      · subst startPair
        exact replayMostafaClassify6_46 a hs
      · subst startPair
        exact replayMostafaClassify6_47 a hs
      · subst startPair
        exact replayMostafaClassify6_48 a hs
      · subst startPair
        exact replayMostafaClassify6_49 a hs
      · subst startPair
        exact replayMostafaClassify6_50 a hs
      · subst startPair
        exact replayMostafaClassify6_51 a hs
      · subst startPair
        exact replayMostafaClassify6_52 a hs
      · subst startPair
        exact replayMostafaClassify6_53 a hs
      · subst startPair
        exact replayMostafaClassify6_54 a hs
      · subst startPair
        exact replayMostafaClassify6_55 a hs
      · subst startPair
        exact replayMostafaClassify6_56 a hs
      · subst startPair
        exact replayMostafaClassify6_57 a hs
      · subst startPair
        exact replayMostafaClassify6_58 a hs
      · subst startPair
        exact replayMostafaClassify6_59 a hs
      · subst startPair
        exact replayMostafaClassify6_60 a hs
      · subst startPair
        exact replayMostafaClassify6_61 a hs
      · subst startPair
        exact replayMostafaClassify6_62 a hs
      · subst startPair
        exact replayMostafaClassify6_63 a hs
      · subst startPair
        exact replayMostafaClassify6_64 a hs
      · subst startPair
        exact replayMostafaClassify6_65 a hs
      · subst startPair
        exact replayMostafaClassify6_66 a hs
      · subst startPair
        exact replayMostafaClassify6_67 a hs
      · subst startPair
        exact replayMostafaClassify6_68 a hs
      · subst startPair
        exact replayMostafaClassify6_69 a hs
      · subst startPair
        exact replayMostafaClassify6_70 a hs
      · subst startPair
        exact replayMostafaClassify6_71 a hs
      · subst startPair
        exact replayMostafaClassify6_72 a hs
      · subst startPair
        exact replayMostafaClassify6_73 a hs
      · subst startPair
        exact replayMostafaClassify6_74 a hs
      · subst startPair
        exact replayMostafaClassify6_75 a hs
      · subst startPair
        exact replayMostafaClassify6_76 a hs
      · subst startPair
        exact replayMostafaClassify6_77 a hs
      · subst startPair
        exact replayMostafaClassify6_78 a hs
      · subst startPair
        exact replayMostafaClassify6_79 a hs
      · subst startPair
        exact replayMostafaClassify6_80 a hs
      · subst startPair
        exact replayMostafaClassify6_81 a hs
      · subst startPair
        exact replayMostafaClassify6_82 a hs
      · subst startPair
        exact replayMostafaClassify6_83 a hs
      · subst startPair
        exact replayMostafaClassify6_84 a hs
      · subst startPair
        exact replayMostafaClassify6_85 a hs
      · subst startPair
        exact replayMostafaClassify6_86 a hs
      · subst startPair
        exact replayMostafaClassify6_87 a hs
      · subst startPair
        exact replayMostafaClassify6_88 a hs
      · subst startPair
        exact replayMostafaClassify6_89 a hs
      · subst startPair
        exact replayMostafaClassify6_90 a hs
      · subst startPair
        exact replayMostafaClassify6_91 a hs
      · subst startPair
        exact replayMostafaClassify6_92 a hs
      · subst startPair
        exact replayMostafaClassify6_93 a hs
      · subst startPair
        exact replayMostafaClassify6_94 a hs
      · subst startPair
        exact replayMostafaClassify6_95 a hs
      · subst startPair
        exact replayMostafaClassify6_96 a hs
      · subst startPair
        exact replayMostafaClassify6_97 a hs
      · subst startPair
        exact replayMostafaClassify6_98 a hs
      · subst startPair
        exact replayMostafaClassify6_99 a hs
      · subst startPair
        exact replayMostafaClassify6_100 a hs
      · subst startPair
        exact replayMostafaClassify6_101 a hs
      · subst startPair
        exact replayMostafaClassify6_102 a hs
      · subst startPair
        exact replayMostafaClassify6_103 a hs
      · subst startPair
        exact replayMostafaClassify6_104 a hs
      · subst startPair
        exact replayMostafaClassify6_105 a hs
      · subst startPair
        exact replayMostafaClassify6_106 a hs
      · subst startPair
        exact replayMostafaClassify6_107 a hs
      · subst startPair
        exact replayMostafaClassify6_108 a hs
      · subst startPair
        exact replayMostafaClassify6_109 a hs
      · subst startPair
        exact replayMostafaClassify6_110 a hs
      · subst startPair
        exact replayMostafaClassify6_111 a hs
      · subst startPair
        exact replayMostafaClassify6_112 a hs
      · subst startPair
        exact replayMostafaClassify6_113 a hs
      · subst startPair
        exact replayMostafaClassify6_114 a hs
      · subst startPair
        exact replayMostafaClassify6_115 a hs
      · subst startPair
        exact replayMostafaClassify6_116 a hs
      · subst startPair
        exact replayMostafaClassify6_117 a hs
      · subst startPair
        exact replayMostafaClassify6_118 a hs
      · subst startPair
        exact replayMostafaClassify6_119 a hs
      · subst startPair
        exact replayMostafaClassify6_120 a hs
      · subst startPair
        exact replayMostafaClassify6_121 a hs
      · subst startPair
        exact replayMostafaClassify6_122 a hs
      · subst startPair
        exact replayMostafaClassify6_123 a hs
      · subst startPair
        exact replayMostafaClassify6_124 a hs
      · subst startPair
        exact replayMostafaClassify6_125 a hs
      · subst startPair
        exact replayMostafaClassify6_126 a hs
      · subst startPair
        exact replayMostafaClassify6_127 a hs
      · subst startPair
        exact replayMostafaClassify6_128 a hs
      · subst startPair
        exact replayMostafaClassify6_129 a hs
      · subst startPair
        exact replayMostafaClassify6_130 a hs
      · subst startPair
        exact replayMostafaClassify6_131 a hs
      · subst startPair
        exact replayMostafaClassify6_132 a hs
      · subst startPair
        exact replayMostafaClassify6_133 a hs
      · subst startPair
        exact replayMostafaClassify6_134 a hs
      · subst startPair
        exact replayMostafaClassify6_135 a hs
      · subst startPair
        exact replayMostafaClassify6_136 a hs
      · subst startPair
        exact replayMostafaClassify6_137 a hs
      · subst startPair
        exact replayMostafaClassify6_138 a hs
      · subst startPair
        exact replayMostafaClassify6_139 a hs
      · subst startPair
        exact replayMostafaClassify6_140 a hs
      · subst startPair
        exact replayMostafaClassify6_141 a hs
      · subst startPair
        exact replayMostafaClassify6_142 a hs
      · subst startPair
        exact replayMostafaClassify6_143 a hs
      · subst startPair
        exact replayMostafaClassify6_144 a hs
      · subst startPair
        exact replayMostafaClassify6_145 a hs
      · subst startPair
        exact replayMostafaClassify6_146 a hs
      · subst startPair
        exact replayMostafaClassify6_147 a hs
      · subst startPair
        exact replayMostafaClassify6_148 a hs
      · subst startPair
        exact replayMostafaClassify6_149 a hs
      · subst startPair
        exact replayMostafaClassify6_150 a hs
      · subst startPair
        exact replayMostafaClassify6_151 a hs
      · subst startPair
        exact replayMostafaClassify6_152 a hs
      · subst startPair
        exact replayMostafaClassify6_153 a hs
      · subst startPair
        exact replayMostafaClassify6_154 a hs
      · subst startPair
        exact replayMostafaClassify6_155 a hs
      · subst startPair
        exact replayMostafaClassify6_156 a hs
  )
end MostafaLeaf
