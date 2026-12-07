/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayTwelveMixed
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion.four_sites_thirteen_le; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayTwelveMixed.check_twelve_mixed
   digest: Signed-word exclusion for orbit sizes 6 and 6. -/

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
  [([0, 1, 1, 2, 2, 5], [3, 4, 4, 6, 7, 7]),
   ([0, 1, 1, 2, 4, 7], [2, 3, 4, 5, 6, 7]),
   ([0, 1, 2, 3, 4, 5], [1, 2, 4, 6, 7, 7]),
   ([0, 1, 2, 3, 6, 7], [1, 2, 4, 4, 5, 7]),
   ([0, 1, 3, 4, 4, 7], [1, 2, 2, 5, 6, 7]),
   ([0, 1, 4, 5, 6, 7], [1, 2, 2, 3, 4, 7]),
   ([0, 2, 2, 4, 5, 7], [1, 1, 3, 4, 6, 7]),
   ([0, 2, 2, 4, 7, 7], [1, 1, 3, 4, 5, 6]),
   ([0, 2, 2, 5, 6, 7], [1, 1, 3, 4, 4, 7]),
   ([0, 2, 2, 6, 7, 7], [1, 1, 3, 4, 4, 5]),
   ([0, 2, 4, 4, 7, 7], [1, 1, 2, 3, 5, 6]),
   ([1, 1, 2, 3, 5, 6], [0, 2, 4, 4, 7, 7]),
   ([1, 1, 3, 4, 4, 5], [0, 2, 2, 6, 7, 7]),
   ([1, 1, 3, 4, 4, 7], [0, 2, 2, 5, 6, 7]),
   ([1, 1, 3, 4, 5, 6], [0, 2, 2, 4, 7, 7]),
   ([1, 1, 3, 4, 6, 7], [0, 2, 2, 4, 5, 7]),
   ([1, 2, 2, 3, 4, 7], [0, 1, 4, 5, 6, 7]),
   ([1, 2, 2, 5, 6, 7], [0, 1, 3, 4, 4, 7]),
   ([1, 2, 4, 4, 5, 7], [0, 1, 2, 3, 6, 7]),
   ([1, 2, 4, 6, 7, 7], [0, 1, 2, 3, 4, 5]),
   ([2, 3, 4, 5, 6, 7], [0, 1, 1, 2, 4, 7]),
   ([3, 4, 4, 6, 7, 7], [0, 1, 1, 2, 2, 5])]

private theorem profiles_eq : allProfiles true 6 = profileList := by decide +kernel

private theorem profile_01 :
    survivors true 6 [0, 1, 1, 2, 2, 5] [3, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_02 :
    survivors true 6 [0, 1, 1, 2, 4, 7] [2, 3, 4, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_03 :
    survivors true 6 [0, 1, 2, 3, 4, 5] [1, 2, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_04 :
    survivors true 6 [0, 1, 2, 3, 6, 7] [1, 2, 4, 4, 5, 7] = false := by
  decide +kernel

private theorem profile_05 :
    survivors true 6 [0, 1, 3, 4, 4, 7] [1, 2, 2, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_06 :
    survivors true 6 [0, 1, 4, 5, 6, 7] [1, 2, 2, 3, 4, 7] = false := by
  decide +kernel

private theorem profile_07 :
    survivors true 6 [0, 2, 2, 4, 5, 7] [1, 1, 3, 4, 6, 7] = false := by
  decide +kernel

private theorem profile_08 :
    survivors true 6 [0, 2, 2, 4, 7, 7] [1, 1, 3, 4, 5, 6] = false := by
  decide +kernel

private theorem profile_09 :
    survivors true 6 [0, 2, 2, 5, 6, 7] [1, 1, 3, 4, 4, 7] = false := by
  decide +kernel

private theorem profile_10 :
    survivors true 6 [0, 2, 2, 6, 7, 7] [1, 1, 3, 4, 4, 5] = false := by
  decide +kernel

private theorem profile_11 :
    survivors true 6 [0, 2, 4, 4, 7, 7] [1, 1, 2, 3, 5, 6] = false := by
  decide +kernel

private theorem profile_12 :
    survivors true 6 [1, 1, 2, 3, 5, 6] [0, 2, 4, 4, 7, 7] = false := by
  decide +kernel

private theorem profile_13 :
    survivors true 6 [1, 1, 3, 4, 4, 5] [0, 2, 2, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_14 :
    survivors true 6 [1, 1, 3, 4, 4, 7] [0, 2, 2, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_15 :
    survivors true 6 [1, 1, 3, 4, 5, 6] [0, 2, 2, 4, 7, 7] = false := by
  decide +kernel

private theorem profile_16 :
    survivors true 6 [1, 1, 3, 4, 6, 7] [0, 2, 2, 4, 5, 7] = false := by
  decide +kernel

private theorem profile_17 :
    survivors true 6 [1, 2, 2, 3, 4, 7] [0, 1, 4, 5, 6, 7] = false := by
  decide +kernel

private theorem profile_18 :
    survivors true 6 [1, 2, 2, 5, 6, 7] [0, 1, 3, 4, 4, 7] = false := by
  decide +kernel

private theorem profile_19 :
    survivors true 6 [1, 2, 4, 4, 5, 7] [0, 1, 2, 3, 6, 7] = false := by
  decide +kernel

private theorem profile_20 :
    survivors true 6 [1, 2, 4, 6, 7, 7] [0, 1, 2, 3, 4, 5] = false := by
  decide +kernel

private theorem profile_21 :
    survivors true 6 [2, 3, 4, 5, 6, 7] [0, 1, 1, 2, 4, 7] = false := by
  decide +kernel

private theorem profile_22 :
    survivors true 6 [3, 4, 4, 6, 7, 7] [0, 1, 1, 2, 2, 5] = false := by
  decide +kernel

private theorem check_twelve_mixed : full true 6 = false := by
  unfold full
  rw [profiles_eq]
  simp only [profileList, List.any_cons, List.any_nil, Bool.or_false,
    profile_01, profile_02, profile_03, profile_04, profile_05, profile_06, profile_07,
    profile_08, profile_09, profile_10, profile_11, profile_12, profile_13, profile_14,
    profile_15, profile_16, profile_17, profile_18, profile_19, profile_20, profile_21,
    profile_22]

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
