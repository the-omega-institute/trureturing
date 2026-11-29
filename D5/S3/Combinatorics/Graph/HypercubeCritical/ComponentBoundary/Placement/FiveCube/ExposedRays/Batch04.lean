/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch04
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact weighted incidence inequalities exclude two normalized Q9 layouts. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9ProfileRows
import Mathlib.Tactic.LinearCombination

/-! Integer contradictions for two singleton-purity representatives. -/

-- The generated simp step normalizes the input rows for each certificate.
set_option linter.flexible false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
open Q9MonochromaticProfiles (Mask maskFlip)
open Q9SevenPureNumericalProfile (Admissible Counts)
open Q9ProfileRows
open Q9GeometricNumericalBridge (ProbeBounds)

private abbrev L031 (c : Bool) : Finset Mask := if c then {3, 5, 7, 9, 11, 13} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_9_11_13 {K : Counts}
    (h : Admissible K L031) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
  have r6 := edge_sum h false 3
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r22 := edge_target h false 0 3
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r27 := edge_source h false 1 0
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r40 := edge_target h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r76 := edge_target h false 3 3
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r112 := edge_target h false 5 3
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r176 := edge_target h false 9 1
  have r180 := edge_target h false 9 2
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r212 := edge_target h false 11 1
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r266 := edge_target h false 14 1
  have r270 := edge_target h false 14 2
  have r274 := edge_target h false 14 3
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r284 := edge_target h false 15 1
  have r288 := edge_target h false 15 2
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r302 := chosen_degree h true 0
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r375 := chosen_degree h true 4
  have r376 := opposite_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r412 := chosen_degree h true 6
  have r413 := opposite_degree h true 6
  have r430 := chosen_degree h true 7
  have r431 := opposite_degree h true 7
  have r449 := chosen_degree h true 8
  have r450 := opposite_degree h true 8
  have r467 := chosen_degree h true 9
  have r468 := opposite_degree h true 9
  have r486 := chosen_degree h true 10
  have r487 := opposite_degree h true 10
  have r504 := chosen_degree h true 11
  have r505 := opposite_degree h true 11
  have r523 := chosen_degree h true 12
  have r524 := opposite_degree h true 12
  have r541 := chosen_degree h true 13
  have r542 := opposite_degree h true 13
  have r560 := chosen_degree h true 14
  have r561 := opposite_degree h true 14
  have r578 := chosen_degree h true 15
  have r579 := opposite_degree h true 15
  have r596 := direction_sum h
  have r601 := mixed_one_hot h 1 (by decide)
  have r602 := mixed_chosen h false 1 (by decide)
  have r603 := mixed_chosen h true 1 (by decide)
  have r604 := mixed_opposite_cap h 1 (by decide)
  have r606 := mixed_one_hot h 2 (by decide)
  have r607 := mixed_chosen h false 2 (by decide)
  have r608 := mixed_chosen h true 2 (by decide)
  have r610 := total_cap h 3
  have r614 := mixed_one_hot h 4 (by decide)
  have r615 := mixed_chosen h false 4 (by decide)
  have r616 := mixed_chosen h true 4 (by decide)
  have r617 := mixed_opposite_cap h 4 (by decide)
  have r618 := total_cap h 5
  have r622 := mixed_one_hot h 6 (by decide)
  have r623 := mixed_chosen h false 6 (by decide)
  have r624 := mixed_chosen h true 6 (by decide)
  have r626 := total_cap h 7
  have r627 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r630 := mixed_one_hot h 8 (by decide)
  have r631 := mixed_chosen h false 8 (by decide)
  have r632 := mixed_chosen h true 8 (by decide)
  have r633 := mixed_opposite_cap h 8 (by decide)
  have r634 := total_cap h 9
  have r638 := mixed_one_hot h 10 (by decide)
  have r639 := mixed_chosen h false 10 (by decide)
  have r640 := mixed_chosen h true 10 (by decide)
  have r642 := total_cap h 11
  have r643 := exposed_joint_cap h true 11 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r646 := mixed_one_hot h 12 (by decide)
  have r647 := mixed_chosen h false 12 (by decide)
  have r648 := mixed_chosen h true 12 (by decide)
  have r650 := total_cap h 13
  have r651 := exposed_joint_cap h true 13 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r654 := mixed_one_hot h 14 (by decide)
  have r655 := mixed_chosen h false 14 (by decide)
  have r656 := mixed_chosen h true 14 (by decide)
  have r657 := mixed_opposite_cap h 14 (by decide)
  have r658 := total_cap h 15
  have r659 := mixed_one_hot h 15 (by decide)
  have r660 := mixed_chosen h false 15 (by decide)
  have r661 := mixed_chosen h true 15 (by decide)
  have r662 := mixed_opposite_cap h 15 (by decide)
  have r663 := exposure_link false 0 3 (pure := L031) (K := K) (by decide) (by decide)
  have r665 := exposure_link false 0 1 (pure := L031) (K := K) (by decide) (by decide)
  have r666 := exposure_link false 0 2 (pure := L031) (K := K) (by decide) (by decide)
  have r667 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r669 := exposure_link true 3 0 (pure := L031) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 5 0 (pure := L031) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 7 0 (pure := L031) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 0 (pure := L031) (K := K) (by decide) (by decide)
  have r680 := exposure_link true 11 0 (pure := L031) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 13 0 (pure := L031) (K := K) (by decide) (by decide)
  have r686 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 9), (true, 11), (true, 13)}
  have r687 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r690 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r698 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r792 := edge_overlap h true 7 1
  have r793 := edge_overlap h true 7 2
  have r808 := edge_overlap h true 11 1
  have r810 := edge_overlap h true 11 3
  have r817 := edge_overlap h true 13 2
  have r818 := edge_overlap h true 13 3
  have r834 := mixed_free_selector h true 6 (by decide)
  have r838 := mixed_free_selector h true 10 (by decide)
  have r840 := mixed_free_selector h true 12 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper260 := mix_upper (K := K) (pure := L031) 6 1 5
  have upper280 := mix_upper (K := K) (pure := L031) 10 1 5
  have upper290 := mix_upper (K := K) (pure := L031) 12 1 5
  have upper300 := mix_upper (K := K) (pure := L031) 14 1 5
  have lower17 := chosen_lower_mixed h true 1 (by decide)
  have lower31 := chosen_lower_mixed h true 15 (by decide)
  have lower48 := eval_nonneg (K := K) (pure := L031) (.opposite true 0)
  have lower71 := eval_nonneg (K := K) (pure := L031) (.free false 7)
  have lower104 := eval_nonneg (K := K) (pure := L031) (.edge false 2 0)
  have lower105 := eval_nonneg (K := K) (pure := L031) (.edge false 2 1)
  have lower109 := eval_nonneg (K := K) (pure := L031) (.edge false 3 1)
  have lower112 := eval_nonneg (K := K) (pure := L031) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L031) (.edge false 4 2)
  have lower118 := eval_nonneg (K := K) (pure := L031) (.edge false 5 2)
  have lower120 := eval_nonneg (K := K) (pure := L031) (.edge false 6 0)
  have lower127 := eval_nonneg (K := K) (pure := L031) (.edge false 7 3)
  have lower128 := eval_nonneg (K := K) (pure := L031) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L031) (.edge false 8 3)
  have lower135 := eval_nonneg (K := K) (pure := L031) (.edge false 9 3)
  have lower136 := eval_nonneg (K := K) (pure := L031) (.edge false 10 0)
  have lower142 := eval_nonneg (K := K) (pure := L031) (.edge false 11 2)
  have lower144 := eval_nonneg (K := K) (pure := L031) (.edge false 12 0)
  have lower149 := eval_nonneg (K := K) (pure := L031) (.edge false 13 1)
  have lower152 := eval_nonneg (K := K) (pure := L031) (.edge false 14 0)
  have lower160 := eval_nonneg (K := K) (pure := L031) (.edge true 0 0)
  have lower164 := eval_nonneg (K := K) (pure := L031) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L031) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L031) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L031) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L031) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L031) (.edge true 2 1)
  have lower176 := eval_nonneg (K := K) (pure := L031) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L031) (.edge true 4 2)
  have lower184 := eval_nonneg (K := K) (pure := L031) (.edge true 6 0)
  have lower192 := eval_nonneg (K := K) (pure := L031) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L031) (.edge true 8 3)
  have lower200 := eval_nonneg (K := K) (pure := L031) (.edge true 10 0)
  have lower208 := eval_nonneg (K := K) (pure := L031) (.edge true 12 0)
  have lower216 := eval_nonneg (K := K) (pure := L031) (.edge true 14 0)
  have lower220 := eval_nonneg (K := K) (pure := L031) (.edge true 15 0)
  have lower221 := eval_nonneg (K := K) (pure := L031) (.edge true 15 1)
  have lower222 := eval_nonneg (K := K) (pure := L031) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L031) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L031) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L031) (.mix 1 1 2)
  have lower231 := eval_nonneg (K := K) (pure := L031) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L031) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L031) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L031) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L031) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L031) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L031) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L031) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L031) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L031) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L031) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L031) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L031) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L031) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L031) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L031) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L031) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L031) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L031) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L031) (.mix 6 3 1)
  have lower264 := eval_nonneg (K := K) (pure := L031) (.mix 6 4 1)
  have lower266 := eval_nonneg (K := K) (pure := L031) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L031) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L031) (.mix 8 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L031) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L031) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L031) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L031) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L031) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L031) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L031) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L031) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L031) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L031) (.mix 10 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L031) (.mix 10 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L031) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L031) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L031) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L031) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L031) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L031) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L031) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L031) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L031) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L031) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L031) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L031) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L031) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L031) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L031) (.mix 14 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L031) (.mix 14 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L031) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L031) (.mix 15 1 2)
  have lower311 := eval_nonneg (K := K) (pure := L031) (.mix 15 2 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r6 r14 r18 r22 r25 r26 r27 r32 r36 r40 r43 r44 r61 r62 r63 r76 r79 r80 r97 r98 r99 r112 r115 r116 r121 r125 r133 r134 r135 r140 r144 r151 r152 r169 r170 r171 r176 r180 r187 r188 r193 r201 r205 r206 r207 r212 r220 r223 r224 r233 r237 r241 r242 r243 r252 r256 r259 r260 r266 r270 r274 r277 r278 r279 r284 r288 r292 r295 r296 r297 r298 r302 r320 r321 r338 r339 r356 r357 r375 r376 r393 r394 r412 r413 r430 r431 r449 r450 r467 r468 r486 r487 r504 r505 r523 r524 r541 r542 r560 r561 r578 r579 r596 r601 r602 r603 r604 r606 r607 r608 r610 r614 r615 r616 r617 r618 r622 r623 r624 r626 r627 r630 r631 r632 r633 r634 r638 r639 r640 r642 r643 r646 r647 r648 r650 r651 r654 r655 r656 r657 r658 r659 r660 r661 r662 r663 r665 r666 r667 r669 r672 r674 r677 r680 r683 r686 r687 r690 r692 r697 r698 r792 r793 r808 r810 r817 r818 r834 r838 r840 upper3 upper5 upper7 upper9 upper11 upper13 upper16 upper260 upper280 upper290 upper300 lower17 lower31 lower48 lower71 lower104 lower105 lower109 lower112 lower114 lower118 lower120 lower127 lower128 lower131 lower135 lower136 lower142 lower144 lower149 lower152 lower160 lower164 lower165 lower166 lower167 lower168 lower169 lower176 lower178 lower184 lower192 lower195 lower200 lower208 lower216 lower220 lower221 lower222 lower223 lower224 lower226 lower227 lower231 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower264 lower266 lower267 lower268 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower311
  have hbad : (0 : ℤ) ≤ -49562 := by
    linear_combination
      11145 * (-r0) + 2310 * (-r1)
      + 1449 * (-r3) + 231 * (-r4)
      + 231 * (-r5) + 231 * (-r6)
      + 1386 * r14 + 1386 * r18
      + 1386 * r22 + 1449 * r25
      + 1449 * (-r26) + 2898 * r27
      + 539 * r32 + 539 * r36
      + 539 * r40 + 1155 * (-r43)
      + 1155 * r44 + 1141 * r61
      + 1141 * (-r62) + 3745 * r63
      + 308 * r76 + 1155 * (-r79)
      + 1155 * r80 + 1141 * r97
      + 1141 * (-r98) + 3745 * r99
      + 308 * r112 + 924 * (-r115)
      + 924 * r116 + 462 * r121
      + 462 * r125 + 1064 * r133
      + 1372 * (-r134) + 3437 * r135
      + 154 * r140 + 154 * r144
      + 1155 * (-r151) + 1155 * r152
      + 1141 * r169 + 1141 * (-r170)
      + 3745 * r171 + 308 * r176
      + 308 * r180 + 924 * (-r187)
      + 924 * r188 + 462 * r193
      + 462 * r201 + 1064 * r205
      + 1064 * (-r206) + 3437 * r207
      + 154 * r212 + 154 * r220
      + 924 * (-r223) + 924 * r224
      + 462 * r233 + 462 * r237
      + 1064 * r241 + 1064 * (-r242)
      + 3437 * r243 + 154 * r252
      + 154 * r256 + 693 * (-r259)
      + 693 * r260 + 462 * r266
      + 462 * r270 + 462 * r274
      + 1372 * r277 + 1372 * (-r278)
      + 3514 * r279 + 539 * r284
      + 539 * r288 + 231 * r292
      + 14148 * (-r295) + 462 * (-r296)
      + 77 * (-r297) + 2142 * r298
      + 77 * (-r302) + 1988 * r320
      + 2065 * (-r321) + 154 * (-r338)
      + 77 * r339 + 2065 * r356
      + 2142 * (-r357) + 154 * (-r375)
      + 77 * r376 + 2065 * r393
      + 2142 * (-r394) + 77 * (-r412)
      + 154 * r413 + 1988 * r430
      + 2065 * (-r431) + 154 * (-r449)
      + 77 * r450 + 2065 * r467
      + 2142 * (-r468) + 77 * (-r486)
      + 154 * r487 + 1988 * r504
      + 2065 * (-r505) + 77 * (-r523)
      + 154 * r524 + 1988 * r541
      + 2065 * (-r542) + 154 * (-r560)
      + 77 * r561 + 1911 * r578
      + 1988 * (-r579) + 42073 * (-r596)
      + 58149 * r601 + 5538 * r602
      + 5538 * r603 + 2769 * r604
      + 70740 * r606 + 14148 * r607
      + 14148 * r608 + 6349 * r610
      + 75591 * r614 + 14610 * r615
      + 14610 * r616 + 231 * r617
      + 5207 * r618 + 74898 * r622
      + 14841 * r623 + 14841 * r624
      + 5438 * r626 + 1219 * r627
      + 75591 * r630 + 14610 * r631
      + 14610 * r632 + 231 * r633
      + 5874 * r634 + 74898 * r638
      + 14841 * r639 + 14841 * r640
      + 5438 * r642 + 1219 * r643
      + 74898 * r646 + 14841 * r647
      + 14841 * r648 + 5438 * r650
      + 1219 * r651 + 82809 * r654
      + 13224 * r655 + 14610 * r656
      + 231 * r657 + 2309 * r658
      + 86457 * r659 + 8234 * r660
      + 8234 * r661 + 4117 * r662
      + 14148 * r663 + 14148 * r665
      + 14148 * r666 + 4716 * r667
      + 14148 * r669 + 14148 * r672
      + 14148 * r674 + 14148 * r677
      + 14148 * r680 + 14148 * r683
      + 14148 * r686 + 1142 * r687
      + 231 * r690 + 1373 * r692
      + 667 * r697 + 706 * r698
      + 154 * r792 + 154 * r793
      + 154 * r808 + 154 * r810
      + 154 * r817 + 154 * r818
      + 154 * r834 + 154 * r838
      + 154 * r840 + 4656 * upper3
      + 3514 * upper5 + 3514 * upper7
      + 4181 * upper9 + 3514 * upper11
      + 3514 * upper13 + 9759 * upper16
      + 13686 * upper260 + 13686 * upper280
      + 13686 * upper290 + 5544 * upper300
      + 1512 * lower17 + 2128 * lower31
      + 1848 * lower48 + 308 * lower71
      + 847 * lower104 + 924 * lower105
      + 77 * lower109 + 847 * lower112
      + 924 * lower114 + 77 * lower118
      + 847 * lower120 + 77 * lower127
      + 847 * lower128 + 924 * lower131
      + 77 * lower135 + 539 * lower136
      + 77 * lower142 + 539 * lower144
      + 77 * lower149 + 616 * lower152
      + 4284 * lower160 + 154 * lower164
      + 154 * lower165 + 154 * lower166
      + 154 * lower167 + 4438 * lower168
      + 154 * lower169 + 4438 * lower176
      + 154 * lower178 + 4284 * lower184
      + 4438 * lower192 + 154 * lower195
      + 4284 * lower200 + 4284 * lower208
      + 4284 * lower216 + 154 * lower220
      + 154 * lower221 + 154 * lower222
      + 154 * lower223 + 434 * lower224
      + 5538 * lower226 + 2769 * lower227
      + 2769 * lower231 + 42444 * lower236
      + 28296 * lower237 + 14148 * lower238
      + 28296 * lower241 + 14148 * lower242
      + 14148 * lower243 + 42906 * lower246
      + 28527 * lower247 + 14148 * lower248
      + 28527 * lower251 + 14148 * lower252
      + 14148 * lower253 + 45216 * lower256
      + 30375 * lower257 + 15534 * lower258
      + 693 * lower259 + 30375 * lower261
      + 15534 * lower262 + 15534 * lower263
      + 693 * lower264 + 42906 * lower266
      + 28527 * lower267 + 14148 * lower268
      + 28527 * lower271 + 14148 * lower272
      + 14148 * lower273 + 45216 * lower276
      + 30375 * lower277 + 15534 * lower278
      + 693 * lower279 + 30375 * lower281
      + 15534 * lower282 + 15534 * lower283
      + 693 * lower284 + 45216 * lower286
      + 30375 * lower287 + 15534 * lower288
      + 693 * lower289 + 30375 * lower291
      + 15534 * lower292 + 15534 * lower293
      + 693 * lower294 + 51510 * lower296
      + 37131 * lower297 + 22752 * lower298
      + 8604 * lower299 + 38517 * lower301
      + 24138 * lower302 + 25524 * lower303
      + 12762 * lower304 + 8234 * lower306
      + 4117 * lower307 + 4117 * lower311
  omega

private abbrev L032 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 13, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_13_15 {K : Counts}
    (h : Admissible K L032) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
  have r7 := chosen_degree h false 0
  have r8 := opposite_degree h false 0
  have r10 := edge_target h false 0 0
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r22 := edge_target h false 0 3
  have r27 := edge_source h false 1 0
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r46 := edge_target h false 2 0
  have r54 := edge_target h false 2 2
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r82 := edge_target h false 4 0
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r118 := edge_target h false 6 0
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r153 := edge_source h false 8 0
  have r171 := edge_source h false 9 0
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r189 := edge_source h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r211 := edge_source h false 11 1
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r230 := edge_target h false 12 1
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r251 := edge_source h false 13 2
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r262 := edge_target h false 14 0
  have r266 := edge_target h false 14 1
  have r270 := edge_target h false 14 2
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r284 := edge_target h false 15 1
  have r287 := edge_source h false 15 2
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r308 := edge_source h true 0 1
  have r316 := edge_source h true 0 3
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r334 := edge_source h true 1 3
  have r339 := opposite_degree h true 2
  have r345 := edge_target h true 2 1
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r363 := edge_target h true 3 1
  have r371 := edge_target h true 3 3
  have r374 := chosen_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r404 := edge_target h true 5 2
  have r411 := chosen_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r449 := opposite_degree h true 8
  have r463 := edge_target h true 8 3
  have r466 := chosen_degree h true 9
  have r467 := opposite_degree h true 9
  have r485 := opposite_degree h true 10
  have r491 := edge_target h true 10 1
  have r499 := edge_target h true 10 3
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r508 := edge_source h true 11 1
  have r520 := chosen_degree h true 12
  have r538 := chosen_degree h true 13
  have r539 := opposite_degree h true 13
  have r550 := edge_target h true 13 2
  have r557 := chosen_degree h true 14
  have r575 := chosen_degree h true 15
  have r576 := opposite_degree h true 15
  have r587 := edge_target h true 15 2
  have r594 := direction_sum h
  have r599 := mixed_one_hot h 1 (by decide)
  have r600 := mixed_chosen h false 1 (by decide)
  have r601 := mixed_chosen h true 1 (by decide)
  have r602 := mixed_opposite_cap h 1 (by decide)
  have r604 := mixed_one_hot h 2 (by decide)
  have r605 := mixed_chosen h false 2 (by decide)
  have r606 := mixed_chosen h true 2 (by decide)
  have r607 := mixed_opposite_cap h 2 (by decide)
  have r608 := total_cap h 3
  have r612 := mixed_one_hot h 4 (by decide)
  have r613 := mixed_chosen h false 4 (by decide)
  have r614 := mixed_chosen h true 4 (by decide)
  have r615 := mixed_opposite_cap h 4 (by decide)
  have r616 := total_cap h 5
  have r620 := mixed_one_hot h 6 (by decide)
  have r621 := mixed_chosen h false 6 (by decide)
  have r622 := mixed_chosen h true 6 (by decide)
  have r623 := mixed_opposite_cap h 6 (by decide)
  have r624 := total_cap h 7
  have r625 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r628 := mixed_one_hot h 8 (by decide)
  have r629 := mixed_chosen h false 8 (by decide)
  have r630 := mixed_chosen h true 8 (by decide)
  have r631 := mixed_opposite_cap h 8 (by decide)
  have r633 := mixed_one_hot h 9 (by decide)
  have r634 := mixed_chosen h false 9 (by decide)
  have r635 := mixed_chosen h true 9 (by decide)
  have r636 := mixed_opposite_cap h 9 (by decide)
  have r637 := total_cap h 10
  have r641 := mixed_one_hot h 11 (by decide)
  have r642 := mixed_chosen h false 11 (by decide)
  have r643 := mixed_chosen h true 11 (by decide)
  have r644 := mixed_opposite_cap h 11 (by decide)
  have r646 := mixed_one_hot h 12 (by decide)
  have r647 := mixed_chosen h false 12 (by decide)
  have r648 := mixed_chosen h true 12 (by decide)
  have r649 := mixed_opposite_cap h 12 (by decide)
  have r650 := total_cap h 13
  have r654 := mixed_one_hot h 14 (by decide)
  have r655 := mixed_chosen h false 14 (by decide)
  have r656 := mixed_chosen h true 14 (by decide)
  have r657 := mixed_opposite_cap h 14 (by decide)
  have r658 := total_cap h 15
  have r661 := exposure_link false 0 3 (pure := L032) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 1 (pure := L032) (K := K) (by decide) (by decide)
  have r664 := exposure_link false 0 2 (pure := L032) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 3 0 (pure := L032) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 5 0 (pure := L032) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 7 0 (pure := L032) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 10 1 (pure := L032) (K := K) (by decide) (by decide)
  have r676 := exposure_link true 10 3 (pure := L032) (K := K) (by decide) (by decide)
  have r680 := exposure_link true 13 2 (pure := L032) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 13 0 (pure := L032) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 15 2 (pure := L032) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 15 0 (pure := L032) (K := K) (by decide) (by decide)
  have r686 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 10), (true, 13), (true, 15)}
  have r687 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r690 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r696 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r777 := edge_overlap h true 3 2
  have r803 := edge_overlap h true 10 0
  have r829 := mixed_free_selector h false 2 (by decide)
  have r830 := mixed_free_selector h true 2 (by decide)
  have r831 := mixed_free_selector h false 4 (by decide)
  have r836 := mixed_free_selector h true 8 (by decide)
  have r838 := mixed_free_selector h true 9 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper260 := mix_upper (K := K) (pure := L032) 6 1 5
  have upper310 := mix_upper (K := K) (pure := L032) 14 1 5
  have lower35 := eval_nonneg (K := K) (pure := L032) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L032) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L032) (.opposite false 7)
  have lower45 := eval_nonneg (K := K) (pure := L032) (.opposite false 13)
  have lower47 := eval_nonneg (K := K) (pure := L032) (.opposite false 15)
  have lower74 := eval_nonneg (K := K) (pure := L032) (.free false 10)
  have lower105 := eval_nonneg (K := K) (pure := L032) (.edge false 2 1)
  have lower114 := eval_nonneg (K := K) (pure := L032) (.edge false 4 2)
  have lower115 := eval_nonneg (K := K) (pure := L032) (.edge false 4 3)
  have lower131 := eval_nonneg (K := K) (pure := L032) (.edge false 8 3)
  have lower160 := eval_nonneg (K := K) (pure := L032) (.edge true 0 0)
  have lower162 := eval_nonneg (K := K) (pure := L032) (.edge true 0 2)
  have lower164 := eval_nonneg (K := K) (pure := L032) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L032) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L032) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L032) (.edge true 2 0)
  have lower174 := eval_nonneg (K := K) (pure := L032) (.edge true 3 2)
  have lower176 := eval_nonneg (K := K) (pure := L032) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L032) (.edge true 4 2)
  have lower184 := eval_nonneg (K := K) (pure := L032) (.edge true 6 0)
  have lower192 := eval_nonneg (K := K) (pure := L032) (.edge true 8 0)
  have lower196 := eval_nonneg (K := K) (pure := L032) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L032) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L032) (.edge true 9 2)
  have lower204 := eval_nonneg (K := K) (pure := L032) (.edge true 11 0)
  have lower206 := eval_nonneg (K := K) (pure := L032) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L032) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L032) (.edge true 12 0)
  have lower210 := eval_nonneg (K := K) (pure := L032) (.edge true 12 2)
  have lower216 := eval_nonneg (K := K) (pure := L032) (.edge true 14 0)
  have lower218 := eval_nonneg (K := K) (pure := L032) (.edge true 14 2)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L032) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L032) (.mix 1 1 2)
  have lower231 := eval_nonneg (K := K) (pure := L032) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L032) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L032) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L032) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L032) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L032) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L032) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L032) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L032) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L032) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L032) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L032) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L032) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L032) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L032) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L032) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L032) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L032) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L032) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L032) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L032) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L032) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L032) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L032) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L032) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L032) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L032) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L032) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L032) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L032) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L032) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L032) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L032) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L032) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L032) (.mix 9 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L032) (.mix 11 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L032) (.mix 11 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L032) (.mix 11 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L032) (.mix 11 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L032) (.mix 11 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L032) (.mix 11 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L032) (.mix 11 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L032) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L032) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L032) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L032) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L032) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L032) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L032) (.mix 12 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L032) (.mix 12 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L032) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L032) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L032) (.mix 14 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L032) (.mix 14 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L032) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L032) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L032) (.mix 14 3 1)
  have lower318 := eval_nonneg (K := K) (pure := L032) (.exposure true 5)
  have lower319 := eval_nonneg (K := K) (pure := L032) (.exposure true 7)
  have lower322 := eval_nonneg (K := K) (pure := L032) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r7 r8 r10 r14 r18 r22 r27 r43 r44 r46 r54 r61 r62 r63 r67 r79 r80 r82 r97 r98 r99 r107 r115 r116 r118 r121 r125 r133 r134 r135 r140 r144 r151 r152 r153 r171 r187 r188 r189 r193 r201 r205 r206 r208 r211 r223 r224 r226 r230 r233 r237 r241 r242 r243 r251 r259 r260 r262 r266 r270 r277 r278 r279 r284 r287 r295 r296 r297 r298 r299 r301 r302 r303 r308 r316 r320 r321 r334 r339 r345 r356 r357 r363 r371 r374 r392 r393 r404 r411 r429 r430 r449 r463 r466 r467 r485 r491 r499 r502 r503 r508 r520 r538 r539 r550 r557 r575 r576 r587 r594 r599 r600 r601 r602 r604 r605 r606 r607 r608 r612 r613 r614 r615 r616 r620 r621 r622 r623 r624 r625 r628 r629 r630 r631 r633 r634 r635 r636 r637 r641 r642 r643 r644 r646 r647 r648 r649 r650 r654 r655 r656 r657 r658 r661 r663 r664 r667 r671 r673 r675 r676 r680 r681 r683 r684 r686 r687 r690 r696 r777 r803 r829 r830 r831 r836 r838 upper3 upper5 upper7 upper10 upper13 upper15 upper16 upper260 upper310 lower35 lower37 lower39 lower45 lower47 lower74 lower105 lower114 lower115 lower131 lower160 lower162 lower164 lower165 lower166 lower168 lower174 lower176 lower178 lower184 lower192 lower196 lower197 lower198 lower204 lower206 lower207 lower208 lower210 lower216 lower218 lower224 lower226 lower227 lower231 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower318 lower319 lower322
  have hbad : (0 : ℤ) ≤ -51013345 := by
    linear_combination
      20232704 * (-r0) + 9611776 * (-r1)
      + 1527216 * (-r3) + 6376 * (-r4)
      + 233796 * (-r5) + 71440 * r7
      + 71440 * (-r8) + 1598656 * r10
      + 1242368 * r14 + 1240576 * r18
      + 829176 * r22 + 1455776 * r27
      + 751360 * (-r43) + 1164552 * r44
      + 769480 * r46 + 6376 * r54
      + 6376 * r61 + 6376 * (-r62)
      + 2698144 * r63 + 12752 * r67
      + 530316 * (-r79) + 935340 * r80
      + 763104 * r82 + 233796 * r97
      + 233796 * (-r98) + 2696352 * r99
      + 467592 * r107 + 523940 * (-r115)
      + 523940 * r116 + 763104 * r118
      + 417776 * r121 + 874408 * r125
      + 240172 * r133 + 240172 * (-r134)
      + 2291328 * r135 + 12752 * r140
      + 467592 * r144 + 757736 * (-r151)
      + 757736 * r152 + 769480 * r153
      + 2284952 * r171 + 757736 * (-r187)
      + 751360 * r188 + 763104 * r189
      + 6376 * r193 + 406816 * r201
      + 6376 * r205 + 6376 * (-r206)
      + 2284952 * r208 + 12752 * r211
      + 523940 * (-r223) + 523940 * r224
      + 769480 * r226 + 6376 * r230
      + 467592 * r233 + 411400 * r237
      + 233796 * r241 + 233796 * (-r242)
      + 2284952 * r243 + 467592 * r251
      + 523940 * (-r259) + 523940 * r260
      + 763104 * r262 + 6376 * r266
      + 461216 * r270 + 240172 * r277
      + 240172 * (-r278) + 2291328 * r279
      + 12752 * r284 + 467592 * r287
      + 19611296 * (-r295) + 8046332 * (-r296)
      + 685844 * (-r297) + 1584572 * r298
      + 685844 * (-r299) + 685844 * (-r301)
      + 277768 * (-r302) + 408076 * (-r303)
      + 1093920 * r308 + 690292 * r316
      + 690888 * (-r320) + 5044 * r321
      + 4520 * r334 + 685844 * r339
      + 277768 * r345 + 898728 * r356
      + 1584572 * (-r357) + 1589616 * r363
      + 737975 * r371 + 685844 * (-r374)
      + 1584572 * r392 + 2270416 * (-r393)
      + 1589616 * r404 + 685844 * (-r411)
      + 1584572 * r429 + 2270416 * (-r430)
      + 282216 * r449 + 277768 * r463
      + 690888 * (-r466) + 9564 * r467
      + 685844 * (-r485) + 968060 * r491
      + 1371688 * r499 + 160753 * r502
      + 846597 * (-r503) + 856161 * r508
      + 685844 * (-r520) + 1584572 * r538
      + 2270416 * (-r539) + 1594136 * r550
      + 685844 * (-r557) + 1584572 * r575
      + 2270416 * (-r576) + 737975 * r587
      + 86189220 * (-r594) + 227729040 * r599
      + 21688480 * r600 + 21688480 * r601
      + 10844240 * r602 + 141850675 * r604
      + 18226694 * r605 + 18226694 * r606
      + 4610655 * r607 + 10050215 * r608
      + 202333376 * r612 + 23038724 * r613
      + 21668828 * r614 + 8046332 * r615
      + 14857580 * r616 + 202565312 * r620
      + 23096708 * r621 + 21668828 * r622
      + 8046332 * r623 + 12859502 * r624
      + 999039 * r625 + 56860705 * r628
      + 9122866 * r629 + 8362950 * r630
      + 1091481 * r631 + 217497680 * r633
      + 22517656 * r634 + 21697520 * r635
      + 9611776 * r636 + 3027601 * r637
      + 206830454 * r641 + 20226328 * r642
      + 19985198 * r643 + 9630904 * r644
      + 203444644 * r646 + 22683516 * r647
      + 21668828 * r648 + 8046332 * r649
      + 14857580 * r650 + 197396576 * r654
      + 21804524 * r655 + 21668828 * r656
      + 8046332 * r657 + 14857580 * r658
      + 996060 * r661 + 4890320 * r663
      + 1466476 * r664 + 7352856 * r667
      + 5730988 * r671 + 7004044 * r673
      + 6939904 * r675 + 412952 * r676
      + 3294104 * r680 + 4058752 * r681
      + 964520 * r683 + 5711860 * r684
      + 7352856 * r686 + 366192 * r687
      + 2749833 * r690 + 7076263 * r696
      + 999039 * r777 + 2431169 * r803
      + 413192 * r829 + 1371688 * r830
      + 405024 * r831 + 968060 * r836
      + 4520 * r838 + 7374591 * upper3
      + 7837680 * upper5 + 6945936 * upper7
      + 6502081 * upper10 + 7426280 * upper13
      + 7413528 * upper15 + 2576620 * upper16
      + 1292524 * upper260 + 5169076 * upper310
      + 1932072 * lower35 + 3768560 * lower37
      + 2763145 * lower39 + 3762184 * lower45
      + 3762184 * lower47 + 6376 * lower74
      + 816424 * lower105 + 367960 * lower114
      + 6376 * lower115 + 829176 * lower131
      + 1857296 * lower160 + 277768 * lower162
      + 2683536 * lower164 + 1589616 * lower165
      + 2961304 * lower166 + 3169144 * lower168
      + 372649 * lower174 + 4540832 * lower176
      + 1093920 * lower178 + 4540832 * lower184
      + 1575008 * lower192 + 1993244 * lower196
      + 851641 * lower197 + 2961304 * lower198
      + 2109663 * lower204 + 2109663 * lower206
      + 737975 * lower207 + 4540832 * lower208
      + 403628 * lower210 + 4540832 * lower216
      + 1371688 * lower218 + 5111608 * lower224
      + 21688480 * lower226 + 10844240 * lower227
      + 10844240 * lower231 + 36237462 * lower236
      + 22621423 * lower237 + 9005384 * lower238
      + 22621423 * lower241 + 9005384 * lower242
      + 9005384 * lower243 + 36930844 * lower246
      + 23308348 * lower247 + 9685852 * lower248
      + 4109688 * lower249 + 21938452 * lower251
      + 8315956 * lower252 + 6946060 * lower253
      + 37104796 * lower256 + 23482300 * lower257
      + 9859804 * lower258 + 4283640 * lower259
      + 22054420 * lower261 + 8431924 * lower262
      + 7004044 * lower263 + 23002674 * lower266
      + 15731205 * lower267 + 8459736 * lower268
      + 2279748 * lower269 + 14971289 * lower271
      + 7699820 * lower272 + 6939904 * lower273
      + 29105864 * lower276 + 17020120 * lower277
      + 4934376 * lower278 + 2460408 * lower279
      + 16199984 * lower281 + 4114240 * lower282
      + 3294104 * lower283 + 22155368 * lower286
      + 11801074 * lower287 + 1446780 * lower288
      + 723390 * lower289 + 11559944 * lower291
      + 1205650 * lower292 + 964520 * lower293
      + 38397320 * lower296 + 24774824 * lower297
      + 11152328 * lower298 + 5576164 * lower299
      + 23760136 * lower301 + 10137640 * lower302
      + 9122952 * lower303 + 2532100 * lower304
      + 33228244 * lower306 + 19605748 * lower307
      + 5983252 * lower308 + 407088 * lower309
      + 19470052 * lower311 + 5847556 * lower312
      + 5711860 * lower313 + 1621868 * lower318
      + 348812 * lower319 + 676476 * lower322
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
