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
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private restrict from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
open private Mask Certificate representatives dense normal selected rows countBetween from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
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
      apply hintedCheck_sound _ _ f g hf hg ha hb false hint_63_960
      unfold hintedCheck
      have count_eq : countBetween 63 960 = 12 := by decide +kernel
      have initialRows_eq : rows 63 960 = HardCase.initialRows := by decide +kernel
      have choices_eq : admissibleChoice 960 = HardCase.choices := by
        funext x
        fin_cases x <;> decide +kernel
      rw [count_eq, initialRows_eq, choices_eq]
      dsimp only
      rw [show (36 : Nat) - 12 = 24 by decide, show decide (12 ≤ (36 : Nat)) = true by decide, Bool.true_and]
      simp only [Bool.false_eq_true, ite_false]
      unfold hint_63_960
      apply D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase.split_sound
      intro z hz
      have root_choices : HardCase.choices 3 = [1, 2, 5, 6, 7, 9, 10, 11, 15] := by decide +kernel
      rw [root_choices] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show restrict HardCase.initialRows 3 1 = HardCase.branchRows_1 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 2 = HardCase.branchRows_2 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 5 = HardCase.branchRows_5 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 6 = HardCase.branchRows_6 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 7 = HardCase.branchRows_7 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 9 = HardCase.branchRows_9 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 10 = HardCase.branchRows_10 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 11 = HardCase.branchRows_11 by decide +kernel]
        decide +kernel
      · rw [show restrict HardCase.initialRows 3 15 = HardCase.branchRows_15 by decide +kernel]
        decide +kernel
    · intro f g hf hg ha hb
      apply hintedCheck_sound _ _ f g hf hg ha hb false hint_63_961
      unfold hintedCheck
      have count_eq : countBetween 63 961 = 13 := by decide +kernel
      have initialRows_eq : rows 63 961 = Case63961.initialRows := by decide +kernel
      have choices_eq : admissibleChoice 961 = Case63961.choices := by
        funext x
        fin_cases x <;> decide +kernel
      rw [count_eq, initialRows_eq, choices_eq]
      dsimp only
      rw [show (36 : Nat) - 13 = 23 by decide, show decide (13 ≤ (36 : Nat)) = true by decide, Bool.true_and]
      simp only [Bool.false_eq_true, ite_false]
      unfold hint_63_961
      apply D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.HardCase.split_sound
      intro z hz
      have root_choices : Case63961.choices 3 = [1, 2, 5, 6, 7, 9, 10, 11, 15] := by decide +kernel
      rw [root_choices] at hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show restrict Case63961.initialRows 3 1 = Case63961.branchRows_1 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 2 = Case63961.branchRows_2 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 5 = Case63961.branchRows_5 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 6 = Case63961.branchRows_6 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 7 = Case63961.branchRows_7 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 9 = Case63961.branchRows_9 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 10 = Case63961.branchRows_10 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 11 = Case63961.branchRows_11 by decide +kernel]
        decide +kernel
      · rw [show restrict Case63961.initialRows 3 15 = Case63961.branchRows_15 by decide +kernel]
        decide +kernel
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_63_963 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_63_972 (by decide +kernel)
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([956] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb true hint_79_956 (by decide +kernel)
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([884, 980, 996, 1012, 1014, 1022] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_95_884 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_95_980 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_95_996 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_95_1012 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_95_1014 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_95_1022 (by decide +kernel)
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([1008] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb false hint_119_1008 (by decide +kernel)
  · change b ∈ ([981, 982, 983, 990, 991, 1012, 1013, 1015, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_127_981 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_127_982 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_127_983 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_127_990 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_127_991 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_127_1012 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_127_1013 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_127_1015 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_127_1023 (by decide +kernel)
  · change b ∈ ([1022] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb false hint_222_1022 (by decide +kernel)
  · change b ∈ ([510, 830, 878, 886, 894, 895, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_223_510 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_223_830 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_223_878 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_223_886 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_223_894 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_223_895 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_223_1022 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_223_1023 (by decide +kernel)
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([760] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb false hint_231_760 (by decide +kernel)
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · simp [caseList] at hb
  · change b ∈ ([764, 765, 766, 767, 956, 957, 958, 959, 1004, 1005, 1006, 1007, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_764 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_765 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_766 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_767 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_239_956 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_957 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_958 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_959 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1004 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1005 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1006 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1007 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1013 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1014 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1015 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1016 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1017 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1018 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1019 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_239_1020 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1021 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1022 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_239_1023 (by decide +kernel)
  · change b ∈ ([510, 511, 990, 991, 1006, 1007, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_510 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_511 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_990 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_991 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_1006 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_1007 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_1022 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_254_1023 (by decide +kernel)
  · change b ∈ ([494, 495, 506, 507, 510, 511, 878, 879, 886, 887, 894, 895, 974, 975, 990, 991, 998, 999, 1003, 1004, 1005, 1006, 1007, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_494 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_495 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_506 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_507 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_510 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_511 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_878 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_879 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_886 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_887 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_894 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_895 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_974 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_975 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_990 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_991 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_998 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_999 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_1003 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_1004 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_1005 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_1006 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_1007 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_1022 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_255_1023 (by decide +kernel)
  · change b ∈ ([511] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb false hint_504_511 (by decide +kernel)
  · change b ∈ ([507, 510, 511, 895, 1019, 1022, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_505_507 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_505_510 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_505_511 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_505_895 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_505_1019 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_505_1022 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_505_1023 (by decide +kernel)
  · change b ∈ ([507, 509, 511, 759, 766, 767, 955, 959, 1016, 1017, 1019, 1020, 1021, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_507 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_509 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_511 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_759 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_766 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_767 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_955 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_959 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_507_1016 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_1017 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_1019 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_1020 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_1021 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_507_1023 (by decide +kernel)
  · change b ∈ ([511, 767, 1016, 1017, 1019, 1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_511_511 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_511_767 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_511_1016 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb true hint_511_1017 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_511_1019 (by decide +kernel)
    · intro f g hf hg ha hb
      exact hintedCheck_sound _ _ f g hf hg ha hb false hint_511_1023 (by decide +kernel)
  · change b ∈ ([1023] : List Mask) at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst b
    intro f g hf hg ha hb
    exact hintedCheck_sound _ _ f g hf hg ha hb false hint_1023_1023 (by decide +kernel)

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
