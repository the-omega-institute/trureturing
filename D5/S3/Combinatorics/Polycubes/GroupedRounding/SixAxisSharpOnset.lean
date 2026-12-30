/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff; instance=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.coveredMasks; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/SixAxisSharpOnset.physical_step120_from_iff
   digest: For six bilateral axes, radius seven is the first uniform odd starting radius for step 120. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetDisjointPairs
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetComplementary
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetBinary
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnsetResidues
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix
import D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation
import D5.S3.Combinatorics.Polycubes.GroupedRounding.UniformOddRadiusPeriod

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnset

open SixAxisStationaryGap
open SixAxisCutoffSix (certificateData)
open private minimalRows decode
  from D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix

private def inventoryMasks : List (List ℕ) :=
  (certificateData.map minimalRows).filter (fun masks => !masks.isEmpty)

def coveredMasks : List (List ℕ) :=
  SixAxisOnsetDisjointPairs.masks ++ SixAxisOnsetDisjointGrid.masks ++
    SixAxisOnsetComplementary.masks ++ SixAxisOnsetBinary.masks ++
    SixAxisResidueCertificate.masks

private def routes : List ℕ := [
  605, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
  23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
  47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70,
  71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461,
  462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 606, 85,
  86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109,
  110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
  134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157,
  158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181,
  182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205,
  206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229,
  230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253,
  254, 255, 256, 257, 258, 259, 260, 261, 262, 484, 485, 486, 607, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273,
  274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297,
  298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321,
  322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345,
  346, 347, 348, 349, 350, 351, 352, 575, 576, 577, 487, 488, 489, 490, 928, 491, 492, 493, 494, 495, 496, 497, 498, 499,
  929, 930, 608, 931, 609, 500, 501, 502, 932, 503, 504, 505, 933, 934, 935, 936, 610, 937, 611, 353, 354, 355, 356, 357,
  358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381,
  382, 383, 384, 578, 579, 506, 580, 581, 507, 582, 583, 508, 584, 585, 509, 586, 587, 510, 511, 512, 938, 513, 514, 939,
  612, 515, 516, 940, 613, 588, 589, 517, 518, 519, 520, 941, 942, 521, 522, 943, 944, 523, 524, 945, 614, 946, 615, 525,
  526, 947, 948, 527, 528, 949, 950, 951, 952, 529, 530, 953, 954, 955, 956, 616, 957, 617, 958, 618, 531, 532, 959, 619,
  960, 620, 961, 621, 962, 622, 623, 624, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 590,
  533, 591, 534, 592, 535, 593, 536, 594, 537, 595, 538, 596, 539, 597, 540, 598, 541, 542, 963, 599, 543, 544, 600, 545,
  546, 601, 547, 548, 602, 549, 550, 603, 551, 552, 553, 964, 965, 554, 966, 967, 555, 968, 969, 625, 556, 970, 971, 626,
  557, 972, 973, 627, 604, 558, 559, 560, 561, 974, 975, 976, 562, 977, 978, 979, 563, 980, 981, 982, 564, 983, 984, 628,
  985, 629, 565, 986, 987, 630, 988, 631, 566, 989, 990, 632, 991, 633, 634, 567, 992, 993, 994, 568, 995, 996, 997, 998,
  999, 569, 1000, 1001, 1002, 1003, 570, 1004, 1005, 1006, 1007, 1008, 635, 1009, 636, 1010, 637, 1011, 638, 571, 1012, 1013, 639, 1014,
  640, 1015, 641, 572, 1016, 1017, 642, 1018, 643, 1019, 644, 1020, 645, 646, 647, 1021, 648, 649, 650, 573, 1022, 1023, 651, 1024,
  652, 653, 1025, 654, 655, 1026, 656, 657, 658, 659, 660, 574, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038,
  1039, 1040, 1041, 1042, 1043, 1044, 1045, 1046, 661, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414,
  662, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431, 432, 1047, 1048, 663, 664, 433,
  434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 1049, 1050, 1051, 1052, 1053, 1054, 665, 666, 667, 1055,
  1056, 1057, 668, 1058, 1059, 1060, 669, 1061, 1062, 1063, 670, 671, 672, 673, 674, 448, 449, 450, 451, 1064, 1065, 1066, 1067, 1068,
  1069, 1070, 1071, 1072, 1073, 1074, 1075, 675, 676, 677, 678, 1076, 1077, 1078, 679, 1079, 680, 1080, 1081, 1082, 681, 1083, 682, 683,
  684, 685, 686, 687, 688, 1084, 1085, 1086, 689, 1087, 690, 691, 692, 693, 694, 695, 696, 697, 698, 699, 700, 701, 702, 703,
  704, 705, 706, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 707,
  708, 709, 710, 711, 1108, 712, 1109, 713, 1110, 714, 1111, 715, 716, 717, 1112, 1113, 1114, 718, 1115, 719, 1116, 720, 1117, 1118,
  1119, 721, 1120, 722, 1121, 723, 724, 725, 726, 727, 728, 729, 730, 731, 1122, 732, 733, 734, 1123, 735, 736, 737, 738, 739,
  740, 741, 1124, 1125, 1126, 742, 1127, 743, 744, 1128, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 1129, 757,
  758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781,
  782, 783, 784, 785, 786, 787, 1130, 1131, 1132, 788, 1133, 789, 790, 1134, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800,
  801, 802, 803, 1135, 1136, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 1137, 1138, 1139, 1140, 817, 1141,
  1142, 818, 819, 820, 821, 822, 823, 824, 1143, 825, 826, 827, 1144, 828, 1145, 829, 830, 831, 832, 833, 1146, 1147, 834, 835,
  1148, 1149, 836, 837, 1150, 1151, 838, 839, 840, 841, 842, 843, 844, 1152, 845, 1153, 1154, 846, 847, 1155, 1156, 848, 1157, 849,
  850, 851, 852, 1158, 1159, 1160, 1161, 853, 854, 1162, 1163, 855, 856, 857, 858, 1164, 1165, 859, 860, 861, 862, 863, 864, 865,
  1166, 1167, 1168, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 880, 881, 882, 883, 884, 885, 886,
  887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910,
  1169, 1170, 1171, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927,
]

private def routedMask (i : ℕ) : List ℕ :=
  coveredMasks.toArray[i]?.getD []

private def routedMasks : List (List ℕ) :=
  routes.map routedMask

private theorem equal_chunks {α : Type} (width chunks : ℕ) (xs ys : List α)
    (tailX : xs.drop (width * chunks) = []) (tailY : ys.drop (width * chunks) = [])
    (passed : ∀ i < chunks, (xs.drop (width * i)).take width = (ys.drop (width * i)).take width) :
    xs = ys := by
  induction chunks generalizing xs ys with
  | zero =>
    have x : xs = [] := by simpa using tailX
    have y : ys = [] := by simpa using tailY
    exact x.trans y.symm
  | succ chunks ih =>
    have shift (zs : List α) (i : ℕ) : (zs.drop width).drop (width * i) = zs.drop (width * (i + 1)) := by
      rw [List.drop_drop, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have tail := ih (xs.drop width) (ys.drop width)
      (by rwa [shift]) (by rwa [shift]) (fun i hi => by
        rw [shift, shift]
        exact passed (i + 1) (by omega))
    have head : xs.take width = ys.take width := by simpa using passed 0 (by omega)
    calc
      xs = xs.take width ++ xs.drop width := (List.take_append_drop _ _).symm
      _ = ys.take width ++ ys.drop width := by rw [head, tail]
      _ = ys := List.take_append_drop _ _

private def Batch (i : ℕ) : Prop :=
  (inventoryMasks.drop (48 * i)).take 48 = (routedMasks.drop (48 * i)).take 48

section
set_option maxRecDepth 8192
set_option maxHeartbeats 80000000

private theorem batch_00 : Batch 0 := by
  unfold Batch
  decide +kernel

private theorem batch_01 : Batch 1 := by
  unfold Batch
  decide +kernel

private theorem batch_02 : Batch 2 := by
  unfold Batch
  decide +kernel

private theorem batch_03 : Batch 3 := by
  unfold Batch
  decide +kernel

private theorem batch_04 : Batch 4 := by
  unfold Batch
  decide +kernel

private theorem batch_05 : Batch 5 := by
  unfold Batch
  decide +kernel

private theorem batch_06 : Batch 6 := by
  unfold Batch
  decide +kernel

private theorem batch_07 : Batch 7 := by
  unfold Batch
  decide +kernel

private theorem batch_08 : Batch 8 := by
  unfold Batch
  decide +kernel

private theorem batch_09 : Batch 9 := by
  unfold Batch
  decide +kernel

private theorem batch_10 : Batch 10 := by
  unfold Batch
  decide +kernel

private theorem batch_11 : Batch 11 := by
  unfold Batch
  decide +kernel

private theorem batch_12 : Batch 12 := by
  unfold Batch
  decide +kernel

private theorem batch_13 : Batch 13 := by
  unfold Batch
  decide +kernel

private theorem batch_14 : Batch 14 := by
  unfold Batch
  decide +kernel

private theorem batch_15 : Batch 15 := by
  unfold Batch
  decide +kernel

private theorem batch_16 : Batch 16 := by
  unfold Batch
  decide +kernel

private theorem batch_17 : Batch 17 := by
  unfold Batch
  decide +kernel

private theorem batch_18 : Batch 18 := by
  unfold Batch
  decide +kernel

private theorem batch_19 : Batch 19 := by
  unfold Batch
  decide +kernel

private theorem batch_20 : Batch 20 := by
  unfold Batch
  decide +kernel

private theorem batch_21 : Batch 21 := by
  unfold Batch
  decide +kernel

private theorem batch_22 : Batch 22 := by
  unfold Batch
  decide +kernel

private theorem batch_23 : Batch 23 := by
  unfold Batch
  decide +kernel

private theorem batch_24 : Batch 24 := by
  unfold Batch
  decide +kernel

private theorem inventory_tail : inventoryMasks.drop (48 * 25) = [] := by
  decide +kernel

private theorem routed_tail : routedMasks.drop (48 * 25) = [] := by
  decide +kernel
end

private theorem all_batches (i : Fin 25) : Batch i.val := by
  fin_cases i
  · exact batch_00
  · exact batch_01
  · exact batch_02
  · exact batch_03
  · exact batch_04
  · exact batch_05
  · exact batch_06
  · exact batch_07
  · exact batch_08
  · exact batch_09
  · exact batch_10
  · exact batch_11
  · exact batch_12
  · exact batch_13
  · exact batch_14
  · exact batch_15
  · exact batch_16
  · exact batch_17
  · exact batch_18
  · exact batch_19
  · exact batch_20
  · exact batch_21
  · exact batch_22
  · exact batch_23
  · exact batch_24

private theorem inventory_eq : inventoryMasks = routedMasks :=
  equal_chunks 48 25 _ _ inventory_tail routed_tail (fun i hi => all_batches ⟨i, hi⟩)

private theorem mask_covered (family : List ℕ) (member : family ∈ certificateData)
    (notEmpty : minimalRows family ≠ []) : minimalRows family ∈ coveredMasks := by
  have original : minimalRows family ∈ inventoryMasks := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨family, member, rfl⟩, ?_⟩
    cases h : minimalRows family with
    | nil => exact (notEmpty h).elim
    | cons => rfl
  rw [inventory_eq] at original
  obtain ⟨i, _, value⟩ := List.mem_map.mp original
  unfold routedMask at value
  cases h : coveredMasks.toArray[i]? with
  | none => exact (notEmpty (by simpa [h] using value.symm)).elim
  | some masks =>
    simp only [h, Option.getD_some] at value
    rw [List.getElem?_toArray] at h
    obtain ⟨hi, same⟩ := List.getElem?_eq_some_iff.mp h
    rw [← value, ← same]
    exact List.getElem_mem _

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnset

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnset

open SixAxisStationaryGap
open SixAxisCutoffSix (certificateData)
open private minimalRows decode
  from D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix

private theorem covered : CertifiedMasks coveredMasks :=
  certifiedMasks_append
    (certifiedMasks_append
      (certifiedMasks_append
        (certifiedMasks_append
          SixAxisOnsetDisjointPairs.certifiedMasks
          SixAxisOnsetDisjointGrid.certifiedMasks)
        SixAxisOnsetComplementary.certifiedMasks)
      SixAxisOnsetBinary.certifiedMasks)
    SixAxisResidueCertificate.certifiedMasks

private theorem authoritative_inventory (family : List ℕ) (member : family ∈ certificateData)
    (inhabited : ((minimalRows family).map decode).toFinset.Nonempty) :
    HasStep120 ((minimalRows family).map decode).toFinset := by
  have notEmpty : minimalRows family ≠ [] := by
    intro empty
    simpa [empty] using inhabited
  have certified := covered (minimalRows family) (mask_covered family member notEmpty)
  have same : maskCover (minimalRows family) = ((minimalRows family).map decode).toFinset := by
    ext row
    simp only [maskCover, Finset.mem_image, List.mem_toFinset, List.mem_map]
    rfl
  rw [same] at certified
  exact certified

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisOnset

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpness

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber MembershipParityFill
open ParityScoreRounding FiniteOddRadiusOnset FourAxisOddRadiusOnset OddRadiusOneExceptionEventual
open OddRadiusOneExceptionCutoffLowerBound ConvexFillRate CooperativeFillTime
open private cover order listed complete threshold gap_five score_real_upper
  from D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffFiveRefutation

private theorem gap_at_125 : floorGap cover order 125 = 0 := by
  let labels : Fin 6 → ℤ := ![7, 3, 3, 3, 1, 1]
  have attainable : achieves (groupedBest cover 125 order) 0 := by
    apply grouped_grid_score_of_axis_labels cover 125 order complete.surjective 0 labels
    · intro i
      fin_cases i <;> norm_num [labels, parityOK]
    · intro S member
      obtain ⟨j, eq⟩ := complete.surjective ⟨S, member⟩
      have value : (order j).val = S := congrArg Subtype.val eq
      rw [← value]
      fin_cases j <;> norm_num [signedAxisScore, order, listed, labels, Fin.sum_univ_succ]
  obtain ⟨score, read, score_nonnegative⟩ := attainable
  have real_feasible := grid_threshold_real cover order 125 complete.surjective score
    ⟨score, read, le_rfl⟩
  have nonpositive : (score : ℝ) ≤ 0 := score_real_upper 125 _ real_feasible
  have zero : score = 0 := le_antisymm (by exact_mod_cast nonpositive) score_nonnegative
  have optimum : IsGreatest (realScores cover 125 order) (0 : ℝ) := by
    exact ⟨by simpa only [zero, Int.cast_zero] using real_feasible, fun z hz => score_real_upper 125 z hz⟩
  simp [floorGap, optimum.csSup_eq, read, zero]

private theorem reachable_counterexample_at_radius_five :
    ∃ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin 6 ≃ Axis L R) (first next : ℕ),
      (feasibleVectors L R D).Nonempty ∧ 6 ≤ D ∧ ExactCover L R D e cover ∧
      Function.Surjective order ∧
      IsLeast {t | AttainableBy L R 6 D t} first ∧
      IsLeast {t | AttainableBy L R 126 D t} next ∧
      physicalGap D cover order 5 first = 1 ∧
      physicalGap D cover order 125 next = 0 := by
  obtain ⟨d, L, R, D, e, reach, enough, exact⟩ :=
    (natural_threshold_iff_reachable_cover cover ⟨_, (order 0).property⟩).mp threshold
  have axes : (bilateralAxes L R).card = 6 := by
    simpa [Axis] using (Fintype.card_congr e).symm
  obtain ⟨_, _, _, _, ticks, least, _⟩ := optimal_fill_rate L R D (axes ▸ enough) reach
  have first := least 6 (by decide)
  have next := least 126 (by decide)
  have firstLeast : IsLeast {t | AttainableBy L R 6 D t} _ := ⟨first.1, first.2.1⟩
  have nextLeast : IsLeast {t | AttainableBy L R 126 D t} _ := ⟨next.1, next.2.1⟩
  refine ⟨d, L, R, D, e, _, _, reach, enough, exact, complete.surjective, firstLeast, nextLeast, ?_, ?_⟩
  · rw [Gap.physicalGap_eq_floorGap L R D e reach enough cover order complete.surjective exact
      5 _ firstLeast]
    exact gap_five
  · rw [Gap.physicalGap_eq_floorGap L R D e reach enough cover order complete.surjective exact
      125 _ nextLeast]
    exact gap_at_125


end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpness

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpOnset

open Finset CooperativeFillTime ConvexFillRate
open FiniteOddRadiusOnset UniformOddRadiusPeriod SixAxisOnset
open SmallOddRadiusOnset OddRadiusOneExceptionCutoffLowerBound
open SortedCoverCutoff.AxisRelabeling

open SixAxisCutoffSix (certificateData)
open private minimalRows decode sorted_cover_in_inventory
  from D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisCutoffSix

private theorem physical_onset_from_half_index_three :
    ∀ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin 6 ≃ Axis L R)
      (M : Finset (Finset (Fin 6))) (m : ℕ) (rows : Fin (m + 1) → ↥M),
    (feasibleVectors L R D).Nonempty → 6 ≤ D → ExactCover L R D e M →
    Function.Surjective rows → ∀ n ≥ 3, ∀ first next,
    IsLeast {t | AttainableBy L R (2 * n + 1 + 1) D t} first →
    IsLeast {t | AttainableBy L R (2 * (n + 60) + 1 + 1) D t} next →
    physicalGap D M rows (2 * (n + 60) + 1) next =
      physicalGap D M rows (2 * n + 1) first := by
  classical
  intro d L R D e M m rows reach distance cover full n hn first next firstLeast nextLeast
  rw [Gap.physicalGap_eq_floorGap L R D e reach distance M rows full cover _ _ firstLeast,
    Gap.physicalGap_eq_floorGap L R D e reach distance M rows full cover _ _ nextLeast]
  have inhabited : M.Nonempty := ⟨_, (rows 0).property⟩
  have threshold : NaturalThreshold M :=
    (natural_threshold_iff_reachable_cover M inhabited).mpr ⟨d, L, R, D, e, reach, distance, cover⟩
  let N := essentialRows M
  obtain ⟨subset, anti, thresholdN⟩ := ThresholdCoverReductions.essential_rows_threshold M threshold
  have generates : ∀ S ∈ M, ∃ T ∈ N, T ⊆ S := fun _ hS => essentialRows_cover M hS
  obtain ⟨T, hT, _⟩ := generates _ (rows 0).property
  obtain ⟨w, quota, represents⟩ := thresholdN
  let sort := (Fin.revPerm : Equiv.Perm (Fin 6)).trans (Tuple.sort w)
  let perm := sort.symm
  let P := relabel perm N
  have sorted : Antitone (w ∘ perm.symm) :=
    (Tuple.monotone_sort w).comp_antitone Fin.rev_anti
  have antiP : IsAntichain (· ⊆ ·) (↑P : Set (Finset (Fin 6))) :=
    ThresholdCoverReductions.relabel_antichain perm N anti
  have representsP (S : Finset (Fin 6)) :
      (∃ U ∈ P, U ⊆ S) ↔ IntervalThresholdObstruction.winning (w ∘ perm.symm) quota S := by
    obtain ⟨U, rfl⟩ := perm.finsetCongr.surjective S
    rw [winning_relabel, ← represents]
    exact ThresholdCoverReductions.relabel_generated_iff perm N U
  have inhabitedP : P.Nonempty := ⟨perm.finsetCongr T, mem_map_of_mem _ hT⟩
  obtain ⟨family, member, eq⟩ := sorted_cover_in_inventory P (w ∘ perm.symm) quota antiP sorted representsP
  have check := authoritative_inventory family member (eq ▸ inhabitedP)
  rw [← eq] at check
  have positive : 0 < P.card := Finset.card_pos.mpr inhabitedP
  let a := P.card - 1
  let eP : Fin (a + 1) ≃ ↥P :=
    (Finset.equivFinOfCardEq (by dsimp [a]; omega)).symm
  let orderP : Fin (a + 1) → ↥P := eP
  have bij : Function.Bijective orderP := eP.bijective
  let equiv := rowEquiv perm N
  let orderN : Fin (a + 1) → ↥N := equiv.symm ∘ orderP
  have bijN : Function.Bijective orderN := equiv.symm.bijective.comp bij
  have same_rows : equiv ∘ orderN = orderP := by
    funext i
    exact equiv.apply_symm_apply (orderP i)
  have transport (r : ℕ) : floorGap M rows r = floorGap P orderP r := by
    rw [MinimalCoverCutoff.Gap.score_transport M N r rows orderN full bijN.surjective
      subset generates threshold, ← same_rows]
    change floorGap N orderN r = floorGap (relabel perm N) (rowEquiv perm N ∘ orderN) r
    simp only [floorGap, real_relabel perm N orderN bijN.surjective, grid_relabel perm N orderN bijN.surjective]
  rw [transport, transport]
  exact check a orderP bij.surjective n hn

/-- The step-120 least-tick gap law at every odd radius at or above a cutoff. -/
def PhysicalStep120From (cutoff : ℕ) : Prop :=
  ∀ (d : ℕ) (L R : Fin d → ℕ) (D : ℕ) (e : Fin 6 ≃ Axis L R)
    (M : Finset (Finset (Fin 6))) (m : ℕ) (rows : Fin (m + 1) → ↥M),
    (feasibleVectors L R D).Nonempty → 6 ≤ D → ExactCover L R D e M →
    Function.Surjective rows → ∀ r ≥ cutoff, r % 2 = 1 → ∀ first next,
    IsLeast {t | AttainableBy L R (r + 1) D t} first →
    IsLeast {t | AttainableBy L R (r + 120 + 1) D t} next →
    physicalGap D M rows (r + 120) next = physicalGap D M rows r first

theorem physical_step120_from_iff (cutoff : ℕ) : PhysicalStep120From cutoff ↔ 6 ≤ cutoff := by
  constructor
  · intro uniform
    by_contra! small
    obtain ⟨d, L, R, D, e, first, next, reach, enough, cover, complete, leastFirst, leastNext,
      gapFirst, gapNext⟩ := SixAxisSharpness.reachable_counterexample_at_radius_five
    have eq := uniform d L R D e _ _ _ reach enough cover complete
      5 (by omega) (by decide) first next leastFirst leastNext
    change physicalGap D _ _ 125 next = physicalGap D _ _ 5 first at eq
    rw [gapNext, gapFirst] at eq
    norm_num at eq
  · intro cutoff_ge d L R D e M m rows reach distance cover complete r hr odd first next f g
    let n := r / 2
    have r_eq : r = 2 * n + 1 := by dsimp [n]; omega
    have n_ge : 3 ≤ n := by omega
    have shifted : r + 120 = 2 * (n + 60) + 1 := by omega
    rw [r_eq] at f
    rw [shifted] at g
    rw [shifted, r_eq]
    exact physical_onset_from_half_index_three d L R D e M m rows reach distance cover
      complete n n_ge first next f g

end D5.S3.Combinatorics.Polycubes.GroupedRounding.SixAxisSharpOnset
