/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayThreeNinePositive
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion.four_sites_thirteen_le; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayThreeNinePositive.check_three_nine_positive
   digest: Signed-word exclusion for orbit sizes 3 and 9. -/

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
  [([0, 0, 3], [1, 2, 2, 4, 4, 5, 6, 7, 7]),
   ([0, 0, 5], [1, 2, 2, 3, 4, 4, 6, 7, 7]),
   ([0, 2, 5], [0, 1, 2, 3, 4, 4, 6, 7, 7]),
   ([1, 3, 4], [0, 0, 2, 2, 4, 5, 6, 7, 7]),
   ([2, 2, 5], [0, 0, 1, 3, 4, 4, 6, 7, 7]),
   ([4, 4, 7], [0, 0, 1, 2, 2, 3, 5, 6, 7])]

private theorem profiles_eq : allProfiles false 3 = profileList := by decide +kernel

private theorem profile_01 :
    survivors false 3 [0, 0, 3] [1, 2, 2, 4, 4, 5, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_02 :
    survivors false 3 [0, 0, 5] [1, 2, 2, 3, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_03 :
    survivors false 3 [0, 2, 5] [0, 1, 2, 3, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_04 :
    survivors false 3 [1, 3, 4] [0, 0, 2, 2, 4, 5, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_05 :
    survivors false 3 [2, 2, 5] [0, 0, 1, 3, 4, 4, 6, 7, 7] = false := by
  decide +kernel

private theorem profile_06 :
    survivors false 3 [4, 4, 7] [0, 0, 1, 2, 2, 3, 5, 6, 7] = false := by
  decide +kernel

private theorem check_three_nine_positive : full false 3 = false := by
  unfold full
  rw [profiles_eq]
  simp only [profileList, List.any_cons, List.any_nil, Bool.or_false,
    profile_01, profile_02, profile_03, profile_04, profile_05, profile_06]

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
