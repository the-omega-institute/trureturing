/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch01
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

private abbrev L011 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 12, 14} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_12_14 {K : Counts}
    (h : Admissible K L011) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r6 := edge_sum h false 3
  have r10 := edge_target h false 0 0
  have r22 := edge_target h false 0 3
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r39 := edge_source h false 1 3
  have r46 := edge_target h false 2 0
  have r58 := edge_target h false 2 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r75 := edge_source h false 3 3
  have r82 := edge_target h false 4 0
  have r94 := edge_target h false 4 3
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r111 := edge_source h false 5 3
  have r118 := edge_target h false 6 0
  have r130 := edge_target h false 6 3
  have r135 := edge_source h false 7 0
  have r147 := edge_source h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r165 := edge_source h false 8 3
  have r172 := edge_target h false 9 0
  have r184 := edge_target h false 9 3
  have r189 := edge_source h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r208 := edge_target h false 11 0
  have r220 := edge_target h false 11 3
  have r225 := edge_source h false 12 0
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r244 := edge_target h false 13 0
  have r256 := edge_target h false 13 3
  have r261 := edge_source h false 14 0
  have r273 := edge_source h false 14 3
  have r280 := edge_target h false 15 0
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r299 := edge_sum h true 1
  have r300 := edge_sum h true 2
  have r302 := chosen_degree h true 0
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r357 := opposite_degree h true 3
  have r363 := edge_target h true 3 1
  have r374 := chosen_degree h true 4
  have r393 := opposite_degree h true 5
  have r403 := edge_target h true 5 2
  have r410 := chosen_degree h true 6
  have r429 := opposite_degree h true 7
  have r448 := opposite_degree h true 8
  have r465 := chosen_degree h true 9
  have r484 := opposite_degree h true 10
  have r490 := edge_target h true 10 1
  have r501 := chosen_degree h true 11
  have r520 := opposite_degree h true 12
  have r530 := edge_target h true 12 2
  have r537 := chosen_degree h true 13
  have r556 := opposite_degree h true 14
  have r574 := chosen_degree h true 15
  have r592 := direction_sum h
  have r597 := mixed_one_hot h 1 (by decide)
  have r598 := mixed_chosen h false 1 (by decide)
  have r599 := mixed_chosen h true 1 (by decide)
  have r600 := mixed_opposite_cap h 1 (by decide)
  have r602 := mixed_one_hot h 2 (by decide)
  have r603 := mixed_chosen h false 2 (by decide)
  have r604 := mixed_chosen h true 2 (by decide)
  have r605 := mixed_opposite_cap h 2 (by decide)
  have r606 := total_cap h 3
  have r610 := mixed_one_hot h 4 (by decide)
  have r611 := mixed_chosen h false 4 (by decide)
  have r612 := mixed_chosen h true 4 (by decide)
  have r613 := mixed_opposite_cap h 4 (by decide)
  have r614 := total_cap h 5
  have r618 := mixed_one_hot h 6 (by decide)
  have r619 := mixed_chosen h false 6 (by decide)
  have r620 := mixed_chosen h true 6 (by decide)
  have r621 := mixed_opposite_cap h 6 (by decide)
  have r622 := total_cap h 7
  have r623 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r626 := mixed_one_hot h 8 (by decide)
  have r627 := mixed_chosen h false 8 (by decide)
  have r628 := mixed_chosen h true 8 (by decide)
  have r629 := mixed_opposite_cap h 8 (by decide)
  have r631 := mixed_one_hot h 9 (by decide)
  have r632 := mixed_chosen h false 9 (by decide)
  have r633 := mixed_chosen h true 9 (by decide)
  have r634 := mixed_opposite_cap h 9 (by decide)
  have r635 := total_cap h 10
  have r639 := mixed_one_hot h 11 (by decide)
  have r640 := mixed_chosen h false 11 (by decide)
  have r641 := mixed_chosen h true 11 (by decide)
  have r642 := mixed_opposite_cap h 11 (by decide)
  have r643 := total_cap h 12
  have r647 := mixed_one_hot h 13 (by decide)
  have r648 := mixed_chosen h false 13 (by decide)
  have r649 := mixed_chosen h true 13 (by decide)
  have r650 := mixed_opposite_cap h 13 (by decide)
  have r651 := total_cap h 14
  have r652 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r655 := mixed_one_hot h 15 (by decide)
  have r656 := mixed_chosen h false 15 (by decide)
  have r657 := mixed_chosen h true 15 (by decide)
  have r658 := mixed_opposite_cap h 15 (by decide)
  have r688 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r696 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r700 := (midpoint_caps h 0 12 8 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r832 := mixed_free_selector h true 1 (by decide)
  have r840 := mixed_free_selector h true 8 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper12 := chosen_zero_of_other_pure h false 12 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L011) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L011) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L011) (.opposite false 7)
  have lower42 := eval_nonneg (K := K) (pure := L011) (.opposite false 10)
  have lower44 := eval_nonneg (K := K) (pure := L011) (.opposite false 12)
  have lower46 := eval_nonneg (K := K) (pure := L011) (.opposite false 14)
  have lower101 := eval_nonneg (K := K) (pure := L011) (.edge false 1 1)
  have lower102 := eval_nonneg (K := K) (pure := L011) (.edge false 1 2)
  have lower129 := eval_nonneg (K := K) (pure := L011) (.edge false 8 1)
  have lower130 := eval_nonneg (K := K) (pure := L011) (.edge false 8 2)
  have lower160 := eval_nonneg (K := K) (pure := L011) (.edge true 0 0)
  have lower163 := eval_nonneg (K := K) (pure := L011) (.edge true 0 3)
  have lower168 := eval_nonneg (K := K) (pure := L011) (.edge true 2 0)
  have lower171 := eval_nonneg (K := K) (pure := L011) (.edge true 2 3)
  have lower176 := eval_nonneg (K := K) (pure := L011) (.edge true 4 0)
  have lower179 := eval_nonneg (K := K) (pure := L011) (.edge true 4 3)
  have lower184 := eval_nonneg (K := K) (pure := L011) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L011) (.edge true 6 3)
  have lower196 := eval_nonneg (K := K) (pure := L011) (.edge true 9 0)
  have lower199 := eval_nonneg (K := K) (pure := L011) (.edge true 9 3)
  have lower204 := eval_nonneg (K := K) (pure := L011) (.edge true 11 0)
  have lower207 := eval_nonneg (K := K) (pure := L011) (.edge true 11 3)
  have lower212 := eval_nonneg (K := K) (pure := L011) (.edge true 13 0)
  have lower215 := eval_nonneg (K := K) (pure := L011) (.edge true 13 3)
  have lower220 := eval_nonneg (K := K) (pure := L011) (.edge true 15 0)
  have lower223 := eval_nonneg (K := K) (pure := L011) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L011) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L011) (.mix 1 1 2)
  have lower230 := eval_nonneg (K := K) (pure := L011) (.mix 1 1 5)
  have lower231 := eval_nonneg (K := K) (pure := L011) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L011) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L011) (.mix 2 1 2)
  have lower241 := eval_nonneg (K := K) (pure := L011) (.mix 2 2 1)
  have lower246 := eval_nonneg (K := K) (pure := L011) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L011) (.mix 4 1 2)
  have lower251 := eval_nonneg (K := K) (pure := L011) (.mix 4 2 1)
  have lower256 := eval_nonneg (K := K) (pure := L011) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L011) (.mix 6 1 2)
  have lower261 := eval_nonneg (K := K) (pure := L011) (.mix 6 2 1)
  have lower266 := eval_nonneg (K := K) (pure := L011) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L011) (.mix 8 1 2)
  have lower270 := eval_nonneg (K := K) (pure := L011) (.mix 8 1 5)
  have lower271 := eval_nonneg (K := K) (pure := L011) (.mix 8 2 1)
  have lower276 := eval_nonneg (K := K) (pure := L011) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L011) (.mix 9 1 2)
  have lower281 := eval_nonneg (K := K) (pure := L011) (.mix 9 2 1)
  have lower286 := eval_nonneg (K := K) (pure := L011) (.mix 11 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L011) (.mix 11 1 2)
  have lower291 := eval_nonneg (K := K) (pure := L011) (.mix 11 2 1)
  have lower296 := eval_nonneg (K := K) (pure := L011) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L011) (.mix 13 1 2)
  have lower301 := eval_nonneg (K := K) (pure := L011) (.mix 13 2 1)
  have lower306 := eval_nonneg (K := K) (pure := L011) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L011) (.mix 15 1 2)
  have lower311 := eval_nonneg (K := K) (pure := L011) (.mix 15 2 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r6 r10 r22 r25 r26 r39 r46 r58 r63 r67 r75 r82 r94 r99 r107 r111 r118 r130 r135 r147 r151 r152 r165 r172 r184 r189 r193 r201 r208 r220 r225 r233 r237 r244 r256 r261 r273 r280 r292 r295 r296 r297 r299 r300 r302 r321 r338 r357 r363 r374 r393 r403 r410 r429 r448 r465 r484 r490 r501 r520 r530 r537 r556 r574 r592 r597 r598 r599 r600 r602 r603 r604 r605 r606 r610 r611 r612 r613 r614 r618 r619 r620 r621 r622 r623 r626 r627 r628 r629 r631 r632 r633 r634 r635 r639 r640 r641 r642 r643 r647 r648 r649 r650 r651 r652 r655 r656 r657 r658 r688 r692 r696 r700 r832 r840 upper3 upper5 upper7 upper10 upper12 upper14 lower35 lower37 lower39 lower42 lower44 lower46 lower101 lower102 lower129 lower130 lower160 lower163 lower168 lower171 lower176 lower179 lower184 lower187 lower196 lower199 lower204 lower207 lower212 lower215 lower220 lower223 lower224 lower226 lower227 lower230 lower231 lower236 lower237 lower241 lower246 lower247 lower251 lower256 lower257 lower261 lower266 lower267 lower270 lower271 lower276 lower277 lower281 lower286 lower287 lower291 lower296 lower297 lower301 lower306 lower307 lower311
  have hbad : (0 : ℤ) ≤ -77 := by
    linear_combination
      80 * (-r0) + 40 * (-r1)
      + 3 * (-r3) + 6 * (-r6)
      + 6 * r10 + 9 * r22
      + 3 * (-r25) + 3 * r26
      + 3 * r39 + 3 * r46
      + 6 * r58 + 3 * r63
      + 3 * r67 + 6 * r75
      + 3 * r82 + 6 * r94
      + 3 * r99 + 3 * r107
      + 6 * r111 + 3 * r118
      + 6 * r130 + 3 * r135
      + 6 * r147 + 3 * (-r151)
      + 3 * r152 + 3 * r165
      + 6 * r172 + 9 * r184
      + 3 * r189 + 3 * r193
      + 6 * r201 + 3 * r208
      + 6 * r220 + 3 * r225
      + 3 * r233 + 6 * r237
      + 3 * r244 + 6 * r256
      + 3 * r261 + 6 * r273
      + 3 * r280 + 6 * r292
      + 65 * (-r295) + 40 * (-r296)
      + 5 * (-r297) + 5 * (-r299)
      + 5 * (-r300) + 5 * (-r302)
      + 4 * r321 + 5 * (-r338)
      + 5 * (-r357) + 9 * r363
      + 5 * (-r374) + 5 * (-r393)
      + 9 * r403 + 5 * (-r410)
      + 5 * (-r429) + 4 * r448
      + 5 * (-r465) + 5 * (-r484)
      + 9 * r490 + 5 * (-r501)
      + 5 * (-r520) + 9 * r530
      + 5 * (-r537) + 5 * (-r556)
      + 5 * (-r574) + 350 * (-r592)
      + 546 * r597 + 52 * r598
      + 52 * r599 + 26 * r600
      + 840 * r602 + 80 * r603
      + 80 * r604 + 40 * r605
      + 45 * r606 + 840 * r610
      + 80 * r611 + 80 * r612
      + 40 * r613 + 45 * r614
      + 840 * r618 + 80 * r619
      + 80 * r620 + 40 * r621
      + 45 * r622 + 10 * r623
      + 546 * r626 + 52 * r627
      + 52 * r628 + 26 * r629
      + 840 * r631 + 80 * r632
      + 80 * r633 + 40 * r634
      + 45 * r635 + 840 * r639
      + 80 * r640 + 80 * r641
      + 40 * r642 + 45 * r643
      + 840 * r647 + 80 * r648
      + 80 * r649 + 40 * r650
      + 45 * r651 + 10 * r652
      + 840 * r655 + 80 * r656
      + 80 * r657 + 40 * r658
      + 10 * r688 + 10 * r692
      + 10 * r696 + 10 * r700
      + 9 * r832 + 9 * r840
      + 27 * upper3 + 27 * upper5
      + 24 * upper7 + 27 * upper10
      + 27 * upper12 + 24 * upper14
      + 6 * lower35 + 6 * lower37
      + 6 * lower39 + 6 * lower42
      + 6 * lower44 + 6 * lower46
      + 3 * lower101 + 3 * lower102
      + 3 * lower129 + 3 * lower130
      + 1 * lower160 + 1 * lower163
      + 10 * lower168 + 10 * lower171
      + 10 * lower176 + 10 * lower179
      + 10 * lower184 + 10 * lower187
      + 1 * lower196 + 1 * lower199
      + 10 * lower204 + 10 * lower207
      + 10 * lower212 + 10 * lower215
      + 10 * lower220 + 10 * lower223
      + 19 * lower224 + 52 * lower226
      + 26 * lower227 + 27 * lower230
      + 26 * lower231 + 80 * lower236
      + 40 * lower237 + 40 * lower241
      + 80 * lower246 + 40 * lower247
      + 40 * lower251 + 80 * lower256
      + 40 * lower257 + 40 * lower261
      + 52 * lower266 + 26 * lower267
      + 27 * lower270 + 26 * lower271
      + 80 * lower276 + 40 * lower277
      + 40 * lower281 + 80 * lower286
      + 40 * lower287 + 40 * lower291
      + 80 * lower296 + 40 * lower297
      + 40 * lower301 + 80 * lower306
      + 40 * lower307 + 40 * lower311
  omega

private abbrev L012 (c : Bool) : Finset Mask := if c then {3, 5, 6, 9, 10, 12} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_9_10_12 {K : Counts}
    (h : Admissible K L012) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r2 := free_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
  have r6 := edge_sum h false 3
  have r7 := chosen_degree h false 0
  have r8 := opposite_degree h false 0
  have r10 := edge_target h false 0 0
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r22 := edge_target h false 0 3
  have r26 := opposite_degree h false 1
  have r44 := opposite_degree h false 2
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r80 := opposite_degree h false 4
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r147 := edge_source h false 7 3
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r208 := edge_target h false 11 0
  have r212 := edge_target h false 11 1
  have r215 := edge_source h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r244 := edge_target h false 13 0
  have r247 := edge_source h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r261 := edge_source h false 14 0
  have r266 := edge_target h false 14 1
  have r270 := edge_target h false 14 2
  have r274 := edge_target h false 14 3
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
  have r288 := edge_target h false 15 2
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r357 := opposite_degree h true 3
  have r393 := opposite_degree h true 5
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r465 := opposite_degree h true 9
  have r483 := opposite_degree h true 10
  have r500 := chosen_degree h true 11
  have r519 := opposite_degree h true 12
  have r536 := chosen_degree h true 13
  have r554 := chosen_degree h true 14
  have r573 := opposite_degree h true 15
  have r590 := direction_sum h
  have r591 := total_cap h 0
  have r595 := mixed_one_hot h 1 (by decide)
  have r596 := mixed_chosen h false 1 (by decide)
  have r597 := mixed_chosen h true 1 (by decide)
  have r598 := mixed_opposite_cap h 1 (by decide)
  have r600 := mixed_one_hot h 2 (by decide)
  have r601 := mixed_chosen h false 2 (by decide)
  have r602 := mixed_chosen h true 2 (by decide)
  have r603 := mixed_opposite_cap h 2 (by decide)
  have r604 := total_cap h 3
  have r608 := mixed_one_hot h 4 (by decide)
  have r609 := mixed_chosen h false 4 (by decide)
  have r610 := mixed_chosen h true 4 (by decide)
  have r611 := mixed_opposite_cap h 4 (by decide)
  have r612 := total_cap h 5
  have r615 := total_cap h 6
  have r619 := mixed_one_hot h 7 (by decide)
  have r620 := mixed_chosen h false 7 (by decide)
  have r621 := mixed_chosen h true 7 (by decide)
  have r622 := mixed_opposite_cap h 7 (by decide)
  have r624 := mixed_one_hot h 8 (by decide)
  have r625 := mixed_chosen h false 8 (by decide)
  have r626 := mixed_chosen h true 8 (by decide)
  have r627 := mixed_opposite_cap h 8 (by decide)
  have r628 := total_cap h 9
  have r631 := total_cap h 10
  have r635 := mixed_one_hot h 11 (by decide)
  have r636 := mixed_chosen h false 11 (by decide)
  have r637 := mixed_chosen h true 11 (by decide)
  have r638 := mixed_opposite_cap h 11 (by decide)
  have r639 := total_cap h 12
  have r643 := mixed_one_hot h 13 (by decide)
  have r644 := mixed_chosen h false 13 (by decide)
  have r645 := mixed_chosen h true 13 (by decide)
  have r646 := mixed_opposite_cap h 13 (by decide)
  have r648 := mixed_one_hot h 14 (by decide)
  have r649 := mixed_chosen h false 14 (by decide)
  have r650 := mixed_chosen h true 14 (by decide)
  have r651 := mixed_opposite_cap h 14 (by decide)
  have r653 := mixed_one_hot h 15 (by decide)
  have r654 := mixed_chosen h false 15 (by decide)
  have r655 := mixed_chosen h true 15 (by decide)
  have r656 := mixed_opposite_cap h 15 (by decide)
  have r662 := exposure_link true 3 1 (pure := L012) (K := K) (by decide) (by decide)
  have r663 := exposure_link true 3 0 (pure := L012) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 0 (pure := L012) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 6 2 (pure := L012) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 9 3 (pure := L012) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 10 1 (pure := L012) (K := K) (by decide) (by decide)
  have r687 := exposure_link true 12 2 (pure := L012) (K := K) (by decide) (by decide)
  have r688 := exposure_link true 12 3 (pure := L012) (K := K) (by decide) (by decide)
  have r692 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 10), (true, 12)}
  have r694 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r698 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r702 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r706 := (midpoint_caps h 0 9 8 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r710 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r714 := (midpoint_caps h 0 12 8 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r846 := mixed_free_selector h true 1 (by decide)
  have r848 := mixed_free_selector h true 2 (by decide)
  have r850 := mixed_free_selector h true 4 (by decide)
  have r854 := mixed_free_selector h true 8 (by decide)
  have r862 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper12 := chosen_zero_of_other_pure h false 12 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower17 := chosen_lower_mixed h true 1 (by decide)
  have lower18 := chosen_lower_mixed h true 2 (by decide)
  have lower20 := chosen_lower_mixed h true 4 (by decide)
  have lower24 := chosen_lower_mixed h true 8 (by decide)
  have lower67 := eval_nonneg (K := K) (pure := L012) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L012) (.free false 5)
  have lower70 := eval_nonneg (K := K) (pure := L012) (.free false 6)
  have lower73 := eval_nonneg (K := K) (pure := L012) (.free false 9)
  have lower74 := eval_nonneg (K := K) (pure := L012) (.free false 10)
  have lower76 := eval_nonneg (K := K) (pure := L012) (.free false 12)
  have lower79 := eval_nonneg (K := K) (pure := L012) (.free false 15)
  have lower160 := eval_nonneg (K := K) (pure := L012) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L012) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L012) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L012) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L012) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L012) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L012) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L012) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L012) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L012) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L012) (.edge true 2 2)
  have lower171 := eval_nonneg (K := K) (pure := L012) (.edge true 2 3)
  have lower176 := eval_nonneg (K := K) (pure := L012) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L012) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L012) (.edge true 4 2)
  have lower179 := eval_nonneg (K := K) (pure := L012) (.edge true 4 3)
  have lower188 := eval_nonneg (K := K) (pure := L012) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L012) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L012) (.edge true 7 2)
  have lower192 := eval_nonneg (K := K) (pure := L012) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L012) (.edge true 8 1)
  have lower194 := eval_nonneg (K := K) (pure := L012) (.edge true 8 2)
  have lower195 := eval_nonneg (K := K) (pure := L012) (.edge true 8 3)
  have lower204 := eval_nonneg (K := K) (pure := L012) (.edge true 11 0)
  have lower205 := eval_nonneg (K := K) (pure := L012) (.edge true 11 1)
  have lower207 := eval_nonneg (K := K) (pure := L012) (.edge true 11 3)
  have lower212 := eval_nonneg (K := K) (pure := L012) (.edge true 13 0)
  have lower214 := eval_nonneg (K := K) (pure := L012) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L012) (.edge true 13 3)
  have lower217 := eval_nonneg (K := K) (pure := L012) (.edge true 14 1)
  have lower218 := eval_nonneg (K := K) (pure := L012) (.edge true 14 2)
  have lower219 := eval_nonneg (K := K) (pure := L012) (.edge true 14 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L012) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L012) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L012) (.mix 1 1 3)
  have lower230 := eval_nonneg (K := K) (pure := L012) (.mix 1 1 5)
  have lower231 := eval_nonneg (K := K) (pure := L012) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L012) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L012) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L012) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L012) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L012) (.mix 2 1 3)
  have lower240 := eval_nonneg (K := K) (pure := L012) (.mix 2 1 5)
  have lower241 := eval_nonneg (K := K) (pure := L012) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L012) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L012) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L012) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L012) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L012) (.mix 4 1 3)
  have lower250 := eval_nonneg (K := K) (pure := L012) (.mix 4 1 5)
  have lower251 := eval_nonneg (K := K) (pure := L012) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L012) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L012) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L012) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L012) (.mix 7 1 2)
  have lower261 := eval_nonneg (K := K) (pure := L012) (.mix 7 2 1)
  have lower266 := eval_nonneg (K := K) (pure := L012) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L012) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L012) (.mix 8 1 3)
  have lower270 := eval_nonneg (K := K) (pure := L012) (.mix 8 1 5)
  have lower271 := eval_nonneg (K := K) (pure := L012) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L012) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L012) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L012) (.mix 11 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L012) (.mix 11 1 2)
  have lower281 := eval_nonneg (K := K) (pure := L012) (.mix 11 2 1)
  have lower286 := eval_nonneg (K := K) (pure := L012) (.mix 13 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L012) (.mix 13 1 2)
  have lower291 := eval_nonneg (K := K) (pure := L012) (.mix 13 2 1)
  have lower296 := eval_nonneg (K := K) (pure := L012) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L012) (.mix 14 1 2)
  have lower301 := eval_nonneg (K := K) (pure := L012) (.mix 14 2 1)
  have lower306 := eval_nonneg (K := K) (pure := L012) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L012) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L012) (.mix 15 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L012) (.mix 15 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L012) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L012) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L012) (.mix 15 3 1)
  have lower314 := eval_nonneg (K := K) (pure := L012) (.mix 15 4 1)
  have lower316 := eval_nonneg (K := K) (pure := L012) (.exposure false 0)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r26 r44 r61 r62 r63 r67 r80 r97 r98 r99 r107 r115 r116 r121 r125 r133 r136 r140 r144 r147 r152 r169 r170 r171 r183 r187 r188 r193 r201 r205 r208 r212 r215 r220 r223 r224 r233 r237 r241 r244 r247 r252 r256 r259 r261 r266 r270 r274 r277 r278 r280 r284 r288 r292 r295 r296 r297 r302 r303 r357 r393 r411 r428 r465 r483 r500 r519 r536 r554 r573 r590 r591 r595 r596 r597 r598 r600 r601 r602 r603 r604 r608 r609 r610 r611 r612 r615 r619 r620 r621 r622 r624 r625 r626 r627 r628 r631 r635 r636 r637 r638 r639 r643 r644 r645 r646 r648 r649 r650 r651 r653 r654 r655 r656 r662 r663 r668 r672 r678 r682 r687 r688 r692 r694 r698 r702 r706 r710 r714 r846 r848 r850 r854 r862 upper3 upper5 upper6 upper9 upper10 upper12 upper16 lower17 lower18 lower20 lower24 lower67 lower69 lower70 lower73 lower74 lower76 lower79 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower167 lower168 lower169 lower170 lower171 lower176 lower177 lower178 lower179 lower188 lower189 lower190 lower192 lower193 lower194 lower195 lower204 lower205 lower207 lower212 lower214 lower215 lower217 lower218 lower219 lower224 lower226 lower227 lower228 lower230 lower231 lower232 lower233 lower236 lower237 lower238 lower240 lower241 lower242 lower243 lower246 lower247 lower248 lower250 lower251 lower252 lower253 lower256 lower257 lower261 lower266 lower267 lower268 lower270 lower271 lower272 lower273 lower276 lower277 lower281 lower286 lower287 lower291 lower296 lower297 lower301 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower314 lower316
  have hbad : (0 : ℤ) ≤ -78 := by
    linear_combination
      5592 * (-r0) + 2721 * (-r1)
      + 375 * r2 + 195 * (-r3)
      + 195 * (-r4) + 195 * (-r5)
      + 195 * (-r6) + 570 * r7
      + 195 * (-r8) + 1140 * r10
      + 1140 * r14 + 1140 * r18
      + 1140 * r22 + 375 * r26
      + 375 * r44 + 195 * (-r61)
      + 195 * (-r62) + 375 * r63
      + 375 * r67 + 375 * r80
      + 195 * (-r97) + 195 * (-r98)
      + 375 * r99 + 375 * r107
      + 195 * (-r115) + 195 * (-r116)
      + 375 * r121 + 375 * r125
      + 375 * r133 + 375 * r136
      + 375 * r140 + 375 * r144
      + 1005 * r147 + 375 * r152
      + 195 * (-r169) + 195 * (-r170)
      + 375 * r171 + 375 * r183
      + 195 * (-r187) + 195 * (-r188)
      + 375 * r193 + 375 * r201
      + 375 * r205 + 375 * r208
      + 375 * r212 + 1005 * r215
      + 375 * r220 + 195 * (-r223)
      + 195 * (-r224) + 375 * r233
      + 375 * r237 + 375 * r241
      + 375 * r244 + 1005 * r247
      + 375 * r252 + 375 * r256
      + 375 * r259 + 1005 * r261
      + 375 * r266 + 375 * r270
      + 375 * r274 + 180 * (-r277)
      + 435 * r278 + 15 * r280
      + 15 * r284 + 15 * r288
      + 15 * r292 + 4152 * (-r295)
      + 2736 * (-r296) + 440 * (-r297)
      + 250 * (-r302) + 190 * (-r303)
      + 440 * (-r357) + 440 * (-r393)
      + 440 * (-r411) + 440 * (-r428)
      + 440 * (-r465) + 440 * (-r483)
      + 440 * (-r500) + 440 * (-r519)
      + 440 * (-r536) + 440 * (-r554)
      + 440 * r573 + 22864 * (-r590)
      + 2730 * r591 + 54024 * r595
      + 5208 * r596 + 5208 * r597
      + 2544 * r598 + 56040 * r600
      + 5400 * r601 + 5400 * r602
      + 2640 * r603 + 3960 * r604
      + 58056 * r608 + 5592 * r609
      + 5592 * r610 + 2736 * r611
      + 3960 * r612 + 3960 * r615
      + 57456 * r619 + 5472 * r620
      + 5472 * r621 + 2736 * r622
      + 52008 * r624 + 5016 * r625
      + 5016 * r626 + 2448 * r627
      + 3960 * r628 + 3960 * r631
      + 57456 * r635 + 5472 * r636
      + 5472 * r637 + 2736 * r638
      + 3960 * r639 + 57456 * r643
      + 5472 * r644 + 5472 * r645
      + 2736 * r646 + 57456 * r648
      + 5472 * r649 + 5472 * r650
      + 2736 * r651 + 50196 * r653
      + 6132 * r654 + 6792 * r655
      + 1416 * r656 + 40 * r662
      + 40 * r663 + 80 * r668
      + 80 * r672 + 80 * r678
      + 80 * r682 + 40 * r687
      + 40 * r688 + 80 * r692
      + 96 * r694 + 96 * r698
      + 96 * r702 + 96 * r706
      + 96 * r710 + 96 * r714
      + 440 * r846 + 440 * r848
      + 440 * r850 + 440 * r854
      + 880 * r862 + 2775 * upper3
      + 2775 * upper5 + 2775 * upper6
      + 2775 * upper9 + 2775 * upper10
      + 2775 * upper12 + 1020 * upper16
      + 120 * lower17 + 120 * lower18
      + 120 * lower20 + 120 * lower24
      + 765 * lower67 + 765 * lower69
      + 765 * lower70 + 765 * lower73
      + 765 * lower74 + 765 * lower76
      + 120 * lower79 + 250 * lower160
      + 250 * lower161 + 250 * lower162
      + 250 * lower163 + 190 * lower164
      + 440 * lower165 + 440 * lower166
      + 440 * lower167 + 440 * lower168
      + 190 * lower169 + 440 * lower170
      + 440 * lower171 + 440 * lower176
      + 440 * lower177 + 190 * lower178
      + 440 * lower179 + 880 * lower188
      + 880 * lower189 + 880 * lower190
      + 440 * lower192 + 440 * lower193
      + 440 * lower194 + 190 * lower195
      + 880 * lower204 + 880 * lower205
      + 880 * lower207 + 880 * lower212
      + 880 * lower214 + 880 * lower215
      + 880 * lower217 + 880 * lower218
      + 880 * lower219 + 980 * lower224
      + 5448 * lower226 + 2784 * lower227
      + 120 * lower228 + 1200 * lower230
      + 2784 * lower231 + 120 * lower232
      + 120 * lower233 + 5640 * lower236
      + 2880 * lower237 + 120 * lower238
      + 1200 * lower240 + 2880 * lower241
      + 120 * lower242 + 120 * lower243
      + 5832 * lower246 + 2976 * lower247
      + 120 * lower248 + 1200 * lower250
      + 2976 * lower251 + 120 * lower252
      + 120 * lower253 + 5472 * lower256
      + 2736 * lower257 + 2736 * lower261
      + 5256 * lower266 + 2688 * lower267
      + 120 * lower268 + 1200 * lower270
      + 2688 * lower271 + 120 * lower272
      + 120 * lower273 + 5472 * lower276
      + 2736 * lower277 + 2736 * lower281
      + 5472 * lower286 + 2736 * lower287
      + 2736 * lower291 + 5472 * lower296
      + 2736 * lower297 + 2736 * lower301
      + 16032 * lower306 + 10656 * lower307
      + 5280 * lower308 + 1320 * lower309
      + 11316 * lower311 + 5940 * lower312
      + 6600 * lower313 + 3300 * lower314
      + 80 * lower316
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
