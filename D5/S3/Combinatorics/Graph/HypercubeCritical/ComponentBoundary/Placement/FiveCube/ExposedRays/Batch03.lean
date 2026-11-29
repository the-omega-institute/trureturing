/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch03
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

private abbrev L022 (c : Bool) : Finset Mask := if c then {3, 5, 11, 13, 14, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_11_13_14_15 {K : Counts}
    (h : Admissible K L022) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
  have r6 := edge_sum h false 3
  have r10 := edge_target h false 0 0
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r54 := edge_target h false 2 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r71 := edge_source h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r86 := edge_target h false 4 1
  have r99 := edge_source h false 5 0
  have r103 := edge_source h false 5 1
  have r107 := edge_source h false 5 2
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
  have r180 := edge_target h false 9 2
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r198 := edge_target h false 10 2
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r211 := edge_source h false 11 1
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r230 := edge_target h false 12 1
  have r233 := edge_source h false 12 2
  have r243 := edge_source h false 13 0
  have r251 := edge_source h false 13 2
  have r265 := edge_source h false 14 1
  have r269 := edge_source h false 14 2
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
  have r288 := edge_target h false 15 2
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r320 := chosen_degree h true 1
  have r338 := chosen_degree h true 2
  have r357 := opposite_degree h true 3
  have r374 := chosen_degree h true 4
  have r393 := opposite_degree h true 5
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r461 := edge_target h true 8 3
  have r464 := chosen_degree h true 9
  have r465 := opposite_degree h true 9
  have r482 := chosen_degree h true 10
  have r483 := opposite_degree h true 10
  have r500 := chosen_degree h true 11
  have r501 := opposite_degree h true 11
  have r519 := chosen_degree h true 12
  have r520 := opposite_degree h true 12
  have r537 := chosen_degree h true 13
  have r538 := opposite_degree h true 13
  have r556 := chosen_degree h true 14
  have r557 := opposite_degree h true 14
  have r571 := edge_target h true 14 3
  have r574 := chosen_degree h true 15
  have r575 := opposite_degree h true 15
  have r576 := opposite_zero_of_mixed_degree_le_two h true 15 (by decide) (by decide)
  have r589 := edge_source h true 15 3
  have r590 := edge_target h true 15 3
  have r593 := direction_sum h
  have r598 := mixed_one_hot h 1 (by decide)
  have r599 := mixed_chosen h false 1 (by decide)
  have r600 := mixed_chosen h true 1 (by decide)
  have r603 := mixed_one_hot h 2 (by decide)
  have r604 := mixed_chosen h false 2 (by decide)
  have r605 := mixed_chosen h true 2 (by decide)
  have r606 := mixed_opposite_cap h 2 (by decide)
  have r607 := total_cap h 3
  have r611 := mixed_one_hot h 4 (by decide)
  have r612 := mixed_chosen h false 4 (by decide)
  have r613 := mixed_chosen h true 4 (by decide)
  have r614 := mixed_opposite_cap h 4 (by decide)
  have r615 := total_cap h 5
  have r619 := mixed_one_hot h 6 (by decide)
  have r620 := mixed_chosen h false 6 (by decide)
  have r621 := mixed_chosen h true 6 (by decide)
  have r622 := mixed_opposite_cap h 6 (by decide)
  have r624 := mixed_one_hot h 7 (by decide)
  have r625 := mixed_chosen h false 7 (by decide)
  have r626 := mixed_chosen h true 7 (by decide)
  have r627 := mixed_opposite_cap h 7 (by decide)
  have r629 := mixed_one_hot h 8 (by decide)
  have r630 := mixed_chosen h false 8 (by decide)
  have r631 := mixed_chosen h true 8 (by decide)
  have r632 := mixed_opposite_cap h 8 (by decide)
  have r634 := mixed_one_hot h 9 (by decide)
  have r635 := mixed_chosen h false 9 (by decide)
  have r636 := mixed_chosen h true 9 (by decide)
  have r637 := mixed_opposite_cap h 9 (by decide)
  have r639 := mixed_one_hot h 10 (by decide)
  have r640 := mixed_chosen h false 10 (by decide)
  have r641 := mixed_chosen h true 10 (by decide)
  have r642 := mixed_opposite_cap h 10 (by decide)
  have r643 := total_cap h 11
  have r647 := mixed_one_hot h 12 (by decide)
  have r648 := mixed_chosen h false 12 (by decide)
  have r649 := mixed_chosen h true 12 (by decide)
  have r650 := mixed_opposite_cap h 12 (by decide)
  have r651 := total_cap h 13
  have r654 := total_cap h 14
  have r657 := total_cap h 15
  have r658 := exposed_joint_cap h true 15 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r661 := exposure_link false 0 0 (pure := L022) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 1 (pure := L022) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L022) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 1 (pure := L022) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L022) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 2 (pure := L022) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L022) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 11 1 (pure := L022) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 11 0 (pure := L022) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 13 0 (pure := L022) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 14 3 (pure := L022) (K := K) (by decide) (by decide)
  have r685 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 11), (true, 13), (true, 14), (true, 15)}
  have r687 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r689 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r691 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r804 := edge_overlap h true 11 2
  have r811 := edge_overlap h true 13 1
  have r814 := edge_overlap h true 14 0
  have r823 := mixed_free_selector h true 1 (by decide)
  have r825 := mixed_free_selector h true 2 (by decide)
  have r827 := mixed_free_selector h true 4 (by decide)
  have r829 := mixed_free_selector h true 6 (by decide)
  have r831 := mixed_free_selector h true 7 (by decide)
  have r832 := mixed_free_selector h false 8 (by decide)
  have r833 := mixed_free_selector h true 8 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper22 := chosen_upper_mixed h true 6 (by decide)
  have upper285 := mix_upper (K := K) (pure := L022) 8 5 1
  have lower6 := chosen_lower_mixed h false 6 (by decide)
  have lower7 := chosen_lower_mixed h false 7 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L022) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L022) (.opposite false 5)
  have lower43 := eval_nonneg (K := K) (pure := L022) (.opposite false 11)
  have lower45 := eval_nonneg (K := K) (pure := L022) (.opposite false 13)
  have lower46 := eval_nonneg (K := K) (pure := L022) (.opposite false 14)
  have lower75 := eval_nonneg (K := K) (pure := L022) (.free false 11)
  have lower103 := eval_nonneg (K := K) (pure := L022) (.edge false 1 3)
  have lower107 := eval_nonneg (K := K) (pure := L022) (.edge false 2 3)
  have lower111 := eval_nonneg (K := K) (pure := L022) (.edge false 3 3)
  have lower115 := eval_nonneg (K := K) (pure := L022) (.edge false 4 3)
  have lower119 := eval_nonneg (K := K) (pure := L022) (.edge false 5 3)
  have lower120 := eval_nonneg (K := K) (pure := L022) (.edge false 6 0)
  have lower123 := eval_nonneg (K := K) (pure := L022) (.edge false 6 3)
  have lower127 := eval_nonneg (K := K) (pure := L022) (.edge false 7 3)
  have lower131 := eval_nonneg (K := K) (pure := L022) (.edge false 8 3)
  have lower143 := eval_nonneg (K := K) (pure := L022) (.edge false 11 3)
  have lower151 := eval_nonneg (K := K) (pure := L022) (.edge false 13 3)
  have lower159 := eval_nonneg (K := K) (pure := L022) (.edge false 15 3)
  have lower160 := eval_nonneg (K := K) (pure := L022) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L022) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L022) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L022) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L022) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L022) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L022) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L022) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L022) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L022) (.edge true 2 3)
  have lower175 := eval_nonneg (K := K) (pure := L022) (.edge true 3 3)
  have lower176 := eval_nonneg (K := K) (pure := L022) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L022) (.edge true 4 2)
  have lower179 := eval_nonneg (K := K) (pure := L022) (.edge true 4 3)
  have lower183 := eval_nonneg (K := K) (pure := L022) (.edge true 5 3)
  have lower187 := eval_nonneg (K := K) (pure := L022) (.edge true 6 3)
  have lower189 := eval_nonneg (K := K) (pure := L022) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L022) (.edge true 7 2)
  have lower191 := eval_nonneg (K := K) (pure := L022) (.edge true 7 3)
  have lower196 := eval_nonneg (K := K) (pure := L022) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L022) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L022) (.edge true 9 2)
  have lower200 := eval_nonneg (K := K) (pure := L022) (.edge true 10 0)
  have lower201 := eval_nonneg (K := K) (pure := L022) (.edge true 10 1)
  have lower202 := eval_nonneg (K := K) (pure := L022) (.edge true 10 2)
  have lower208 := eval_nonneg (K := K) (pure := L022) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L022) (.edge true 12 1)
  have lower210 := eval_nonneg (K := K) (pure := L022) (.edge true 12 2)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L022) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L022) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L022) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L022) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L022) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L022) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L022) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L022) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L022) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L022) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L022) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L022) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L022) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L022) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L022) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L022) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L022) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L022) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L022) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L022) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L022) (.mix 6 1 3)
  have lower261 := eval_nonneg (K := K) (pure := L022) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L022) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L022) (.mix 6 3 1)
  have lower264 := eval_nonneg (K := K) (pure := L022) (.mix 6 4 1)
  have lower266 := eval_nonneg (K := K) (pure := L022) (.mix 7 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L022) (.mix 7 1 2)
  have lower270 := eval_nonneg (K := K) (pure := L022) (.mix 7 1 5)
  have lower271 := eval_nonneg (K := K) (pure := L022) (.mix 7 2 1)
  have lower276 := eval_nonneg (K := K) (pure := L022) (.mix 8 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L022) (.mix 8 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L022) (.mix 8 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L022) (.mix 8 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L022) (.mix 8 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L022) (.mix 8 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L022) (.mix 8 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L022) (.mix 8 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L022) (.mix 9 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L022) (.mix 9 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L022) (.mix 9 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L022) (.mix 9 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L022) (.mix 9 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L022) (.mix 9 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L022) (.mix 9 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L022) (.mix 10 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L022) (.mix 10 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L022) (.mix 10 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L022) (.mix 10 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L022) (.mix 10 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L022) (.mix 10 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L022) (.mix 10 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L022) (.mix 12 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L022) (.mix 12 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L022) (.mix 12 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L022) (.mix 12 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L022) (.mix 12 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L022) (.mix 12 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L022) (.mix 12 3 1)
  have lower319 := eval_nonneg (K := K) (pure := L022) (.exposure true 11)
  have lower320 := eval_nonneg (K := K) (pure := L022) (.exposure true 13)
  have lower322 := eval_nonneg (K := K) (pure := L022) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r6 r10 r14 r18 r25 r26 r43 r44 r54 r63 r67 r71 r79 r80 r86 r99 r103 r107 r115 r116 r121 r125 r133 r134 r135 r140 r144 r151 r152 r169 r170 r171 r180 r187 r188 r193 r198 r206 r207 r211 r223 r224 r226 r230 r233 r243 r251 r265 r269 r277 r278 r280 r284 r288 r295 r296 r297 r301 r302 r303 r320 r338 r357 r374 r393 r411 r428 r446 r447 r461 r464 r465 r482 r483 r500 r501 r519 r520 r537 r538 r556 r557 r571 r574 r575 r576 r589 r590 r593 r598 r599 r600 r603 r604 r605 r606 r607 r611 r612 r613 r614 r615 r619 r620 r621 r622 r624 r625 r626 r627 r629 r630 r631 r632 r634 r635 r636 r637 r639 r640 r641 r642 r643 r647 r648 r649 r650 r651 r654 r657 r658 r661 r662 r663 r665 r666 r669 r670 r673 r674 r677 r681 r685 r687 r689 r691 r804 r811 r814 r823 r825 r827 r829 r831 r832 r833 upper3 upper5 upper11 upper13 upper14 upper15 upper16 upper22 upper285 lower6 lower7 lower35 lower37 lower43 lower45 lower46 lower75 lower103 lower107 lower111 lower115 lower119 lower120 lower123 lower127 lower131 lower143 lower151 lower159 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower168 lower169 lower171 lower175 lower176 lower178 lower179 lower183 lower187 lower189 lower190 lower191 lower196 lower197 lower198 lower200 lower201 lower202 lower208 lower209 lower210 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower258 lower261 lower262 lower263 lower264 lower266 lower267 lower270 lower271 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower319 lower320 lower322
  have hbad : (0 : ℤ) ≤ -3776 := by
    linear_combination
      5952 * (-r0) + 2976 * (-r1)
      + 240 * (-r3) + 240 * (-r4)
      + 240 * (-r5) + 272 * r6
      + 480 * r10 + 480 * r14
      + 480 * r18 + 240 * (-r25)
      + 240 * r26 + 240 * (-r43)
      + 240 * r44 + 272 * r54
      + 480 * r63 + 480 * r67
      + 120 * r71 + 240 * (-r79)
      + 240 * r80 + 272 * r86
      + 480 * r99 + 120 * r103
      + 480 * r107 + 272 * (-r115)
      + 272 * r116 + 208 * r121
      + 208 * r125 + 120 * r133
      + 120 * (-r134) + 632 * r135
      + 360 * r140 + 360 * r144
      + 208 * (-r151) + 272 * r152
      + 32 * r169 + 32 * (-r170)
      + 544 * r171 + 272 * r180
      + 32 * r187 + 32 * (-r188)
      + 544 * r193 + 272 * r198
      + 272 * (-r206) + 208 * r207
      + 208 * r211 + 32 * r223
      + 32 * (-r224) + 272 * r226
      + 272 * r230 + 544 * r233
      + 208 * r243 + 208 * r251
      + 208 * r265 + 208 * r269
      + 240 * r277 + 240 * (-r278)
      + 480 * r280 + 480 * r284
      + 208 * r288 + 5448 * (-r295)
      + 2736 * (-r296) + 408 * (-r297)
      + 296 * (-r301) + 492 * (-r302)
      + 84 * r303 + 184 * (-r320)
      + 220 * (-r338) + 408 * (-r357)
      + 220 * (-r374) + 408 * (-r393)
      + 220 * r411 + 220 * (-r428)
      + 112 * r446 + 192 * r447
      + 492 * r461 + 296 * (-r464)
      + 112 * (-r465) + 296 * (-r482)
      + 112 * (-r483) + 112 * r500
      + 520 * (-r501) + 296 * (-r519)
      + 112 * (-r520) + 112 * r537
      + 520 * (-r538) + 112 * r556
      + 520 * (-r557) + 628 * r571
      + 520 * r574 + 928 * (-r575)
      + 624 * r576 + 216 * r589
      + 600 * r590 + 26888 * (-r593)
      + 6000 * r598 + 1200 * r599
      + 1200 * r600 + 58416 * r603
      + 6192 * r604 + 6192 * r605
      + 2496 * r606 + 2472 * r607
      + 63456 * r611 + 6672 * r612
      + 6672 * r613 + 2736 * r614
      + 2472 * r615 + 66183 * r619
      + 7271 * r620 + 7292 * r621
      + 2704 * r622 + 70056 * r624
      + 6672 * r625 + 6672 * r626
      + 3336 * r627 + 60312 * r629
      + 6768 * r630 + 7248 * r631
      + 2160 * r632 + 65728 * r634
      + 6400 * r635 + 6336 * r636
      + 3072 * r637 + 65728 * r639
      + 6400 * r640 + 6336 * r641
      + 3072 * r642 + 4296 * r643
      + 65728 * r647 + 6400 * r648
      + 6336 * r649 + 3072 * r650
      + 4296 * r651 + 4296 * r654
      + 2040 * r657 + 1032 * r658
      + 528 * r661 + 636 * r662
      + 636 * r663 + 600 * r665
      + 1200 * r666 + 600 * r669
      + 1200 * r670 + 256 * r673
      + 256 * r674 + 256 * r677
      + 1800 * r681 + 1800 * r685
      + 1248 * r687 + 240 * r689
      + 1488 * r691 + 816 * r804
      + 816 * r811 + 816 * r814
      + 224 * r823 + 188 * r825
      + 188 * r827 + 628 * r829
      + 188 * r831 + 64 * r832
      + 712 * r833 + 1584 * upper3
      + 1584 * upper5 + 2072 * upper11
      + 2072 * upper13 + 2072 * upper14
      + 1128 * upper15 + 972 * upper16
      + 40 * upper22 + 24 * upper285
      + 87 * lower6 + 448 * lower7
      + 624 * lower35 + 624 * lower37
      + 296 * lower43 + 296 * lower45
      + 296 * lower46 + 272 * lower75
      + 544 * lower103 + 544 * lower107
      + 544 * lower111 + 544 * lower115
      + 272 * lower119 + 152 * lower120
      + 544 * lower123 + 392 * lower127
      + 480 * lower131 + 272 * lower143
      + 272 * lower151 + 152 * lower159
      + 492 * lower160 + 492 * lower161
      + 492 * lower162 + 4 * lower163
      + 100 * lower164 + 592 * lower165
      + 592 * lower166 + 628 * lower168
      + 136 * lower169 + 36 * lower171
      + 224 * lower175 + 628 * lower176
      + 136 * lower178 + 36 * lower179
      + 224 * lower183 + 224 * lower187
      + 628 * lower189 + 628 * lower190
      + 852 * lower191 + 104 * lower196
      + 816 * lower197 + 816 * lower198
      + 816 * lower200 + 104 * lower201
      + 816 * lower202 + 816 * lower208
      + 816 * lower209 + 104 * lower210
      + 344 * lower224 + 3600 * lower226
      + 2400 * lower227 + 1200 * lower228
      + 2400 * lower231 + 1200 * lower232
      + 1200 * lower233 + 8592 * lower236
      + 4896 * lower237 + 1200 * lower238
      + 4896 * lower241 + 1200 * lower242
      + 1200 * lower243 + 9072 * lower246
      + 5136 * lower247 + 1200 * lower248
      + 5136 * lower251 + 1200 * lower252
      + 1200 * lower253 + 11060 * lower256
      + 6472 * lower257 + 1884 * lower258
      + 6493 * lower261 + 1905 * lower262
      + 1926 * lower263 + 63 * lower264
      + 6672 * lower266 + 3336 * lower267
      + 564 * lower270 + 3336 * lower271
      + 13896 * lower276 + 8808 * lower277
      + 3720 * lower278 + 792 * lower279
      + 9288 * lower281 + 4200 * lower282
      + 4680 * lower283 + 2232 * lower284
      + 6912 * lower286 + 3648 * lower287
      + 384 * lower288 + 192 * lower289
      + 3584 * lower291 + 320 * lower292
      + 256 * lower293 + 6912 * lower296
      + 3648 * lower297 + 384 * lower298
      + 192 * lower299 + 3584 * lower301
      + 320 * lower302 + 256 * lower303
      + 6912 * lower306 + 3648 * lower307
      + 384 * lower308 + 192 * lower309
      + 3584 * lower311 + 320 * lower312
      + 256 * lower313 + 1288 * lower319
      + 1544 * lower320 + 1800 * lower322
  omega

private abbrev L023 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 11, 12} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_11_12 {K : Counts}
    (h : Admissible K L023) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r7 := chosen_degree h false 0
  have r8 := opposite_degree h false 0
  have r10 := edge_target h false 0 0
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r22 := edge_target h false 0 3
  have r27 := edge_source h false 1 0
  have r49 := edge_source h false 2 1
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r82 := edge_target h false 4 0
  have r86 := edge_target h false 4 1
  have r99 := edge_source h false 5 0
  have r121 := edge_source h false 6 1
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r140 := edge_target h false 7 1
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r154 := edge_target h false 8 0
  have r158 := edge_target h false 8 1
  have r171 := edge_source h false 9 0
  have r193 := edge_source h false 10 1
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r211 := edge_source h false 11 1
  have r223 := chosen_degree h false 12
  have r225 := edge_source h false 12 0
  have r229 := edge_source h false 12 1
  have r244 := edge_target h false 13 0
  have r266 := edge_target h false 14 1
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r280 := edge_target h false 15 0
  have r283 := edge_source h false 15 1
  have r284 := edge_target h false 15 1
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r300 := edge_sum h true 2
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r360 := edge_target h true 3 0
  have r364 := edge_target h true 3 1
  have r375 := chosen_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r396 := edge_target h true 5 0
  have r404 := edge_target h true 5 2
  have r412 := opposite_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r433 := edge_target h true 7 0
  have r445 := edge_target h true 7 3
  have r448 := chosen_degree h true 8
  have r467 := opposite_degree h true 9
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r491 := edge_target h true 10 1
  have r499 := edge_target h true 10 3
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r510 := edge_target h true 11 1
  have r514 := edge_target h true 11 2
  have r521 := chosen_degree h true 12
  have r522 := opposite_degree h true 12
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r557 := chosen_degree h true 14
  have r558 := opposite_degree h true 14
  have r576 := opposite_degree h true 15
  have r593 := direction_sum h
  have r598 := mixed_one_hot h 1 (by decide)
  have r599 := mixed_chosen h false 1 (by decide)
  have r600 := mixed_chosen h true 1 (by decide)
  have r601 := mixed_opposite_cap h 1 (by decide)
  have r603 := mixed_one_hot h 2 (by decide)
  have r604 := mixed_chosen h false 2 (by decide)
  have r605 := mixed_chosen h true 2 (by decide)
  have r606 := mixed_opposite_cap h 2 (by decide)
  have r607 := total_cap h 3
  have r611 := mixed_one_hot h 4 (by decide)
  have r612 := mixed_chosen h false 4 (by decide)
  have r613 := mixed_chosen h true 4 (by decide)
  have r614 := mixed_opposite_cap h 4 (by decide)
  have r615 := total_cap h 5
  have r619 := mixed_one_hot h 6 (by decide)
  have r620 := mixed_chosen h false 6 (by decide)
  have r621 := mixed_chosen h true 6 (by decide)
  have r622 := mixed_opposite_cap h 6 (by decide)
  have r623 := total_cap h 7
  have r627 := mixed_one_hot h 8 (by decide)
  have r628 := mixed_chosen h false 8 (by decide)
  have r629 := mixed_chosen h true 8 (by decide)
  have r630 := mixed_opposite_cap h 8 (by decide)
  have r632 := mixed_one_hot h 9 (by decide)
  have r633 := mixed_chosen h false 9 (by decide)
  have r634 := mixed_chosen h true 9 (by decide)
  have r635 := mixed_opposite_cap h 9 (by decide)
  have r636 := total_cap h 10
  have r639 := total_cap h 11
  have r642 := total_cap h 12
  have r646 := mixed_one_hot h 13 (by decide)
  have r647 := mixed_chosen h false 13 (by decide)
  have r648 := mixed_chosen h true 13 (by decide)
  have r649 := mixed_opposite_cap h 13 (by decide)
  have r651 := mixed_one_hot h 14 (by decide)
  have r652 := mixed_chosen h false 14 (by decide)
  have r653 := mixed_chosen h true 14 (by decide)
  have r654 := mixed_opposite_cap h 14 (by decide)
  have r656 := mixed_one_hot h 15 (by decide)
  have r657 := mixed_chosen h false 15 (by decide)
  have r658 := mixed_chosen h true 15 (by decide)
  have r659 := mixed_opposite_cap h 15 (by decide)
  have r660 := exposure_link false 0 3 (pure := L023) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 0 (pure := L023) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L023) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 1 (pure := L023) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L023) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L023) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 3 (pure := L023) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 7 0 (pure := L023) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 7 3 (pure := L023) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 10 1 (pure := L023) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 10 2 (pure := L023) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 11 1 (pure := L023) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 12 2 (pure := L023) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 12 3 (pure := L023) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 10), (true, 11), (true, 12)}
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r693 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r698 := (midpoint_caps h 0 10 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r699 := (midpoint_caps h 0 10 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r701 := (midpoint_caps h 0 12 8 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r702 := (midpoint_caps h 0 12 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r782 := edge_overlap h true 3 2
  have r783 := edge_overlap h true 3 3
  have r789 := edge_overlap h true 5 1
  have r798 := edge_overlap h true 7 2
  have r808 := edge_overlap h true 10 0
  have r815 := edge_overlap h true 11 3
  have r833 := mixed_free_selector h true 1 (by decide)
  have r835 := mixed_free_selector h true 2 (by decide)
  have r837 := mixed_free_selector h true 4 (by decide)
  have r839 := mixed_free_selector h true 6 (by decide)
  have r841 := mixed_free_selector h true 8 (by decide)
  have r843 := mixed_free_selector h true 9 (by decide)
  have r845 := mixed_free_selector h true 13 (by decide)
  have r847 := mixed_free_selector h true 14 (by decide)
  have r849 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper12 := chosen_zero_of_other_pure h false 12 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower20 := chosen_lower_mixed h true 4 (by decide)
  have lower24 := chosen_lower_mixed h true 8 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L023) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L023) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L023) (.opposite false 7)
  have lower42 := eval_nonneg (K := K) (pure := L023) (.opposite false 10)
  have lower43 := eval_nonneg (K := K) (pure := L023) (.opposite false 11)
  have lower44 := eval_nonneg (K := K) (pure := L023) (.opposite false 12)
  have lower76 := eval_nonneg (K := K) (pure := L023) (.free false 12)
  have lower114 := eval_nonneg (K := K) (pure := L023) (.edge false 4 2)
  have lower115 := eval_nonneg (K := K) (pure := L023) (.edge false 4 3)
  have lower130 := eval_nonneg (K := K) (pure := L023) (.edge false 8 2)
  have lower131 := eval_nonneg (K := K) (pure := L023) (.edge false 8 3)
  have lower160 := eval_nonneg (K := K) (pure := L023) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L023) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L023) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L023) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L023) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L023) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L023) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L023) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L023) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L023) (.edge true 2 3)
  have lower174 := eval_nonneg (K := K) (pure := L023) (.edge true 3 2)
  have lower175 := eval_nonneg (K := K) (pure := L023) (.edge true 3 3)
  have lower176 := eval_nonneg (K := K) (pure := L023) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L023) (.edge true 4 2)
  have lower179 := eval_nonneg (K := K) (pure := L023) (.edge true 4 3)
  have lower184 := eval_nonneg (K := K) (pure := L023) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L023) (.edge true 6 3)
  have lower193 := eval_nonneg (K := K) (pure := L023) (.edge true 8 1)
  have lower194 := eval_nonneg (K := K) (pure := L023) (.edge true 8 2)
  have lower195 := eval_nonneg (K := K) (pure := L023) (.edge true 8 3)
  have lower197 := eval_nonneg (K := K) (pure := L023) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L023) (.edge true 9 2)
  have lower212 := eval_nonneg (K := K) (pure := L023) (.edge true 13 0)
  have lower215 := eval_nonneg (K := K) (pure := L023) (.edge true 13 3)
  have lower217 := eval_nonneg (K := K) (pure := L023) (.edge true 14 1)
  have lower218 := eval_nonneg (K := K) (pure := L023) (.edge true 14 2)
  have lower220 := eval_nonneg (K := K) (pure := L023) (.edge true 15 0)
  have lower221 := eval_nonneg (K := K) (pure := L023) (.edge true 15 1)
  have lower222 := eval_nonneg (K := K) (pure := L023) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L023) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L023) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L023) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L023) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L023) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L023) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L023) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L023) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L023) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L023) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L023) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L023) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L023) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L023) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L023) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L023) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L023) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L023) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L023) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L023) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L023) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L023) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L023) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L023) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L023) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L023) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L023) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L023) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L023) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L023) (.mix 8 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L023) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L023) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L023) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L023) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L023) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L023) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L023) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L023) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L023) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L023) (.mix 9 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L023) (.mix 13 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L023) (.mix 13 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L023) (.mix 13 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L023) (.mix 13 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L023) (.mix 13 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L023) (.mix 13 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L023) (.mix 13 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L023) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L023) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L023) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L023) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L023) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L023) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L023) (.mix 14 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L023) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L023) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L023) (.mix 15 1 3)
  have lower310 := eval_nonneg (K := K) (pure := L023) (.mix 15 1 5)
  have lower311 := eval_nonneg (K := K) (pure := L023) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L023) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L023) (.mix 15 3 1)
  have lower319 := eval_nonneg (K := K) (pure := L023) (.exposure true 7)
  have lower321 := eval_nonneg (K := K) (pure := L023) (.exposure true 11)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r7 r8 r10 r14 r18 r22 r27 r49 r61 r62 r63 r67 r79 r80 r82 r86 r99 r121 r133 r134 r135 r140 r151 r152 r154 r158 r171 r193 r205 r206 r208 r211 r223 r225 r229 r244 r266 r277 r278 r279 r280 r283 r284 r295 r296 r297 r300 r301 r302 r303 r320 r321 r338 r339 r356 r357 r360 r364 r375 r393 r394 r396 r404 r412 r429 r430 r433 r445 r448 r467 r484 r485 r491 r499 r502 r503 r510 r514 r521 r522 r539 r540 r557 r558 r576 r593 r598 r599 r600 r601 r603 r604 r605 r606 r607 r611 r612 r613 r614 r615 r619 r620 r621 r622 r623 r627 r628 r629 r630 r632 r633 r634 r635 r636 r639 r642 r646 r647 r648 r649 r651 r652 r653 r654 r656 r657 r658 r659 r660 r661 r663 r665 r666 r669 r670 r672 r673 r675 r677 r679 r682 r683 r687 r692 r693 r698 r699 r701 r702 r782 r783 r789 r798 r808 r815 r833 r835 r837 r839 r841 r843 r845 r847 r849 upper3 upper5 upper7 upper10 upper11 upper12 upper16 lower20 lower24 lower35 lower37 lower39 lower42 lower43 lower44 lower76 lower114 lower115 lower130 lower131 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower168 lower169 lower171 lower174 lower175 lower176 lower178 lower179 lower184 lower187 lower193 lower194 lower195 lower197 lower198 lower212 lower215 lower217 lower218 lower220 lower221 lower222 lower223 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower310 lower311 lower312 lower313 lower319 lower321
  have hbad : (0 : ℤ) ≤ -83382 := by
    linear_combination
      279348 * (-r0) + 110832 * (-r1)
      + 8958 * (-r3) + 8958 * (-r4)
      + 3846 * r7 + 3846 * (-r8)
      + 12804 * r10 + 12804 * r14
      + 5796 * r18 + 5796 * r22
      + 5112 * r27 + 5112 * r49
      + 8958 * r61 + 8958 * (-r62)
      + 17916 * r63 + 17916 * r67
      + 1950 * (-r79) + 1950 * r80
      + 7008 * r82 + 7008 * r86
      + 10908 * r99 + 10908 * r121
      + 8958 * r133 + 8958 * (-r134)
      + 17916 * r135 + 17916 * r140
      + 1950 * (-r151) + 1950 * r152
      + 7008 * r154 + 7008 * r158
      + 10908 * r171 + 10908 * r193
      + 8958 * r205 + 8958 * (-r206)
      + 17916 * r208 + 17916 * r211
      + 1950 * (-r223) + 7008 * r225
      + 7008 * r229 + 8958 * r244
      + 8958 * r266 + 8958 * r277
      + 8958 * (-r278) + 16200 * r279
      + 1716 * r280 + 16200 * r283
      + 1716 * r284 + 235896 * (-r295)
      + 107238 * (-r296) + 14418 * (-r297)
      + 1770 * r300 + 1770 * r301
      + 9374 * (-r302) + 5044 * (-r303)
      + 1908 * (-r320) + 1770 * r321
      + 1908 * (-r338) + 1770 * r339
      + 16398 * r356 + 30816 * (-r357)
      + 18168 * r360 + 18168 * r364
      + 3678 * (-r375) + 3540 * r393
      + 17958 * (-r394) + 3540 * r396
      + 3540 * r404 + 3678 * r412
      + 17958 * r429 + 32376 * (-r430)
      + 21636 * r433 + 18096 * r445
      + 3678 * (-r448) + 3678 * r467
      + 3540 * r484 + 17958 * (-r485)
      + 3540 * r491 + 3540 * r499
      + 17958 * r502 + 32376 * (-r503)
      + 21636 * r510 + 18096 * r514
      + 1770 * r521 + 16188 * (-r522)
      + 1908 * (-r539) + 1770 * (-r540)
      + 1908 * (-r557) + 1770 * (-r558)
      + 1908 * r576 + 1097952 * (-r593)
      + 2085648 * r598 + 222852 * r599
      + 222852 * r600 + 88308 * r601
      + 2068668 * r603 + 219456 * r604
      + 219456 * r605 + 88308 * r606
      + 170430 * r607 + 2469477 * r611
      + 285198 * r612 + 283047 * r613
      + 95058 * r614 + 130308 * r615
      + 2747448 * r619 + 290256 * r620
      + 290184 * r621 + 117840 * r622
      + 167394 * r623 + 1404204 * r627
      + 167070 * r628 + 167070 * r629
      + 51714 * r630 + 2747448 * r632
      + 290256 * r633 + 290184 * r634
      + 117840 * r635 + 128610 * r636
      + 167394 * r639 + 96738 * r642
      + 2629260 * r646 + 279348 * r647
      + 273840 * r648 + 112548 * r649
      + 2629260 * r651 + 279348 * r652
      + 273840 * r653 + 112548 * r654
      + 2939136 * r656 + 284874 * r657
      + 284874 * r658 + 137706 * r659
      + 31422 * r660 + 3396 * r661
      + 54258 * r663 + 46236 * r665
      + 42840 * r666 + 34824 * r669
      + 54252 * r670 + 54576 * r672
      + 9462 * r673 + 34824 * r675
      + 54252 * r677 + 54576 * r679
      + 28818 * r682 + 60258 * r683
      + 89076 * r687 + 4524 * r692
      + 30804 * r693 + 2826 * r698
      + 32502 * r699 + 59064 * r701
      + 15720 * r702 + 8136 * r782
      + 8136 * r783 + 28836 * r789
      + 14628 * r798 + 28836 * r808
      + 14628 * r815 + 14280 * r833
      + 14280 * r835 + 10740 * r837
      + 18096 * r839 + 10740 * r841
      + 18096 * r843 + 10740 * r845
      + 10740 * r847 + 16326 * r849
      + 117876 * upper3 + 98340 * upper5
      + 102996 * upper7 + 96642 * upper10
      + 102996 * upper11 + 84348 * upper12
      + 19278 * upper16 + 3897 * lower20
      + 6048 * lower24 + 32724 * lower35
      + 25356 * lower37 + 29688 * lower39
      + 25356 * lower42 + 29688 * lower43
      + 27054 * lower44 + 1950 * lower76
      + 5796 * lower114 + 1950 * lower115
      + 1950 * lower130 + 5796 * lower131
      + 7604 * lower160 + 7604 * lower161
      + 11144 * lower162 + 11144 * lower163
      + 6952 * lower164 + 32724 * lower165
      + 21636 * lower166 + 32724 * lower168
      + 6952 * lower169 + 21636 * lower171
      + 9612 * lower174 + 9612 * lower175
      + 21636 * lower176 + 10492 * lower178
      + 21636 * lower179 + 32376 * lower184
      + 3540 * lower187 + 21636 * lower193
      + 21636 * lower194 + 10492 * lower195
      + 32376 * lower197 + 3540 * lower198
      + 18096 * lower212 + 21636 * lower215
      + 18096 * lower217 + 21636 * lower218
      + 1770 * lower220 + 1770 * lower221
      + 34146 * lower222 + 34146 * lower223
      + 90504 * lower224 + 315324 * lower226
      + 180780 * lower227 + 46236 * lower228
      + 180780 * lower231 + 46236 * lower232
      + 46236 * lower233 + 305136 * lower236
      + 173988 * lower237 + 42840 * lower238
      + 173988 * lower241 + 42840 * lower242
      + 42840 * lower243 + 475362 * lower246
      + 287373 * lower247 + 99384 * lower248
      + 6453 * lower249 + 285222 * lower251
      + 97233 * lower252 + 95082 * lower253
      + 399408 * lower256 + 227064 * lower257
      + 54720 * lower258 + 216 * lower259
      + 226992 * lower261 + 54648 * lower262
      + 54576 * lower263 + 294354 * lower266
      + 178998 * lower267 + 63642 * lower268
      + 178998 * lower271 + 63642 * lower272
      + 63642 * lower273 + 399408 * lower276
      + 227064 * lower277 + 54720 * lower278
      + 216 * lower279 + 226992 * lower281
      + 54648 * lower282 + 54576 * lower283
      + 387852 * lower286 + 226560 * lower287
      + 65268 * lower288 + 16524 * lower289
      + 221052 * lower291 + 59760 * lower292
      + 54252 * lower293 + 387852 * lower296
      + 226560 * lower297 + 65268 * lower298
      + 16524 * lower299 + 221052 * lower301
      + 59760 * lower302 + 54252 * lower303
      + 303798 * lower306 + 156630 * lower307
      + 9462 * lower308 + 39516 * lower310
      + 156630 * lower311 + 9462 * lower312
      + 9462 * lower313 + 25038 * lower319
      + 34500 * lower321
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
