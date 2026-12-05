/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Result
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Complete certificate yields the exact classical maximum on all ordered promised inputs. -/
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Orbit
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.RootCoverage
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.HypercubeRendezvousClassicalOptimum
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd63And960
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd63And961
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd63And963
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd63And972
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd79And956
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd95And884
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd95And980
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd95And996
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd95And1012
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest95
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd119And1008
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest127
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd127And1012
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest222
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest223
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksAnd231And760
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest239
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest254
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest255
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest504
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest505
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest507
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest511
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ChecksRest1023

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Result
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.HypercubeRendezvousClassicalOptimum
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Orbit D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.RootCoverage D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualChecks D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.ResidualCore
open private Mask Certificate representatives dense normal selected from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

private theorem verified_cases : Certificate := by
  intro a ha b hd hn
  have hb := root_covered a ha b hd hn
  simp only [representatives, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([960, 961, 963, 972] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_63_960
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_63_961
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_63_963
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_63_972
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([956] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_79_956
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([884, 980, 996, 1012, 1014, 1022] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_95_884
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_95_980
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_95_996
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_95_1012
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_95_1014
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_95_1022
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([1008] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_119_1008
  · change b ∈ ([981, 982, 983, 990, 991, 1012, 1013, 1015, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_981
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_982
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_983
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_990
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_991
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_1012
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_1013
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_1015
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_127_1023
  · change b ∈ ([1022] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_222_1022
  · change b ∈ ([510, 830, 878, 886, 894, 895, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_510
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_830
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_878
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_886
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_894
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_895
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_1022
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_223_1023
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([760] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_231_760
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([764, 765, 766, 767, 956, 957, 958, 959, 1004, 1005, 1006, 1007, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_764
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_765
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_766
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_767
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_956
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_957
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_958
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_959
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1004
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1005
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1006
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1007
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1013
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1014
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1015
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1016
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1017
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1018
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1019
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1020
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1021
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1022
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_239_1023
  · change b ∈ ([510, 511, 990, 991, 1006, 1007, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_510
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_511
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_990
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_991
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_1006
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_1007
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_1022
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_254_1023
  · change b ∈ ([494, 495, 506, 507, 510, 511, 878, 879, 886, 887, 894, 895, 974, 975, 990, 991, 998, 999, 1003, 1004, 1005, 1006, 1007, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_494
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_495
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_506
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_507
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_510
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_511
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_878
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_879
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_886
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_887
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_894
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_895
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_974
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_975
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_990
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_991
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_998
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_999
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_1003
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_1004
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_1005
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_1006
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_1007
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_1022
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_255_1023
  · change b ∈ ([511] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_504_511
  · change b ∈ ([507, 510, 511, 895, 1019, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_505_507
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_505_510
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_505_511
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_505_895
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_505_1019
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_505_1022
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_505_1023
  · change b ∈ ([507, 509, 511, 759, 766, 767, 955, 959, 1016, 1017, 1019, 1020, 1021, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_507
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_509
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_511
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_759
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_766
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_767
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_955
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_959
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_1016
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_1017
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_1019
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_1020
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_1021
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_507_1023
  · change b ∈ ([511, 767, 1016, 1017, 1019, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_511_511
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_511_767
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_511_1016
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_511_1017
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_511_1019
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_511_1023
  · change b ∈ ([1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb _ _ check_1023_1023

/-- Unconditional upper bound on an arbitrary pair of deterministic response tables in one parity class. -/
theorem fiberBound (f g : V → V)
    (hf : ∀ x, legal x (f x) = true) (hg : ∀ x, legal x (g x) = true) :
    (winPairs f g).card ≤ 36 :=
  fiberBound_of_certificate orbit_cover verified_cases f g hf hg

theorem deterministic_upper (f g : Strategy) : winCount f g ≤ 72 :=
  deterministic_upper_of_fiberBound fiberBound f g

theorem result : IsGreatest classicalValues (9 / 20 : ℝ) :=
  maximum_of_fiberBound fiberBound

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Result
