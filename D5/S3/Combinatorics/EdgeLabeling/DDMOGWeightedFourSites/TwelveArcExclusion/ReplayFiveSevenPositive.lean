/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayFiveSevenPositive
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion.four_sites_thirteen_le; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayFiveSevenPositive.check_five_seven_positive
   digest: Signed-word exclusion for orbit sizes 5 and 7. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.Checker

/-! Kernel checks for the admissible multiplicity splits and their signed words. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites

open private allProfiles full survivors from D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites.TwelveArcExclusion.Checker

private def profileList : List (List ℕ × List ℕ) :=
  [([0, 0, 1, 2, 5], [2, 3, 4, 4, 6, 7, 7]),
   ([0, 0, 2, 2, 5], [1, 3, 4, 4, 6, 7, 7]),
   ([0, 0, 2, 2, 7], [1, 3, 4, 4, 5, 6, 7]),
   ([0, 0, 2, 3, 5], [1, 2, 4, 4, 6, 7, 7]),
   ([0, 0, 3, 4, 5], [1, 2, 2, 4, 6, 7, 7]),
   ([0, 0, 3, 6, 7], [1, 2, 2, 4, 4, 5, 7]),
   ([0, 0, 5, 6, 7], [1, 2, 2, 3, 4, 4, 7]),
   ([0, 1, 2, 2, 5], [0, 3, 4, 4, 6, 7, 7]),
   ([0, 1, 4, 4, 7], [0, 2, 2, 3, 5, 6, 7]),
   ([0, 2, 2, 3, 5], [0, 1, 4, 4, 6, 7, 7]),
   ([0, 2, 5, 6, 7], [0, 1, 2, 3, 4, 4, 7]),
   ([0, 3, 4, 4, 7], [0, 1, 2, 2, 5, 6, 7]),
   ([1, 2, 2, 4, 7], [0, 0, 3, 4, 5, 6, 7]),
   ([1, 2, 4, 4, 7], [0, 0, 2, 3, 5, 6, 7]),
   ([1, 3, 4, 4, 5], [0, 0, 2, 2, 6, 7, 7]),
   ([1, 3, 4, 4, 7], [0, 0, 2, 2, 5, 6, 7]),
   ([1, 3, 4, 6, 7], [0, 0, 2, 2, 4, 5, 7]),
   ([2, 2, 5, 6, 7], [0, 0, 1, 3, 4, 4, 7]),
   ([2, 3, 4, 4, 7], [0, 0, 1, 2, 5, 6, 7]),
   ([4, 4, 6, 7, 7], [0, 0, 1, 2, 2, 3, 5])]

private theorem profiles_eq : allProfiles false 5 = profileList := by decide +kernel

private theorem profile_01 :
    survivors false 5 [0, 0, 1, 2, 5] [2, 3, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_02 :
    survivors false 5 [0, 0, 2, 2, 5] [1, 3, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_03 :
    survivors false 5 [0, 0, 2, 2, 7] [1, 3, 4, 4, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_04 :
    survivors false 5 [0, 0, 2, 3, 5] [1, 2, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_05 :
    survivors false 5 [0, 0, 3, 4, 5] [1, 2, 2, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_06 :
    survivors false 5 [0, 0, 3, 6, 7] [1, 2, 2, 4, 4, 5, 7] = false := by
  decide +kernel

private theorem profile_07 :
    survivors false 5 [0, 0, 5, 6, 7] [1, 2, 2, 3, 4, 4, 7] = false := by
  decide +kernel

private theorem profile_08 :
    survivors false 5 [0, 1, 2, 2, 5] [0, 3, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_09 :
    survivors false 5 [0, 1, 4, 4, 7] [0, 2, 2, 3, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_10 :
    survivors false 5 [0, 2, 2, 3, 5] [0, 1, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_11 :
    survivors false 5 [0, 2, 5, 6, 7] [0, 1, 2, 3, 4, 4, 7] = false := by
  decide +kernel

private theorem profile_12 :
    survivors false 5 [0, 3, 4, 4, 7] [0, 1, 2, 2, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_13 :
    survivors false 5 [1, 2, 2, 4, 7] [0, 0, 3, 4, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_14 :
    survivors false 5 [1, 2, 4, 4, 7] [0, 0, 2, 3, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_15 :
    survivors false 5 [1, 3, 4, 4, 5] [0, 0, 2, 2, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_16 :
    survivors false 5 [1, 3, 4, 4, 7] [0, 0, 2, 2, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_17 :
    survivors false 5 [1, 3, 4, 6, 7] [0, 0, 2, 2, 4, 5, 7] = false := by
  decide +kernel

private theorem profile_18 :
    survivors false 5 [2, 2, 5, 6, 7] [0, 0, 1, 3, 4, 4, 7] = false := by
  decide +kernel

private theorem profile_19 :
    survivors false 5 [2, 3, 4, 4, 7] [0, 0, 1, 2, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_20 :
    survivors false 5 [4, 4, 6, 7, 7] [0, 0, 1, 2, 2, 3, 5] = false := by
  decide +kernel

private theorem check_five_seven_positive : full false 5 = false := by
  unfold full
  rw [profiles_eq]
  simp only [profileList, List.any_cons, List.any_nil, Bool.or_false,
    profile_01, profile_02, profile_03, profile_04, profile_05, profile_06, profile_07,
    profile_08, profile_09, profile_10, profile_11, profile_12, profile_13, profile_14,
    profile_15, profile_16, profile_17, profile_18, profile_19, profile_20]

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
