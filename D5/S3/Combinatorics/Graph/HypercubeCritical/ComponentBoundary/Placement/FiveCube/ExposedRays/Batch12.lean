/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch12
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

private abbrev L082 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 13, 14} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_13_14 {K : Counts}
    (h : Admissible K L082) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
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
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r27 := edge_source h false 1 0
  have r39 := edge_source h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r46 := edge_target h false 2 0
  have r54 := edge_target h false 2 2
  have r58 := edge_target h false 2 3
  have r61 := chosen_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r82 := edge_target h false 4 0
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r112 := edge_target h false 5 3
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
  have r154 := edge_target h false 8 0
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r187 := chosen_degree h false 10
  have r189 := edge_source h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r208 := edge_target h false 11 0
  have r211 := edge_source h false 11 1
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r243 := edge_source h false 13 0
  have r251 := edge_source h false 13 2
  have r256 := edge_target h false 13 3
  have r261 := edge_source h false 14 0
  have r270 := edge_target h false 14 2
  have r273 := edge_source h false 14 3
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
  have r287 := edge_source h false 15 2
  have r288 := edge_target h false 15 2
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r300 := edge_sum h true 2
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r312 := edge_source h true 0 2
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r357 := opposite_degree h true 3
  have r363 := edge_target h true 3 1
  have r375 := opposite_degree h true 4
  have r385 := edge_target h true 4 2
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r396 := edge_target h true 5 0
  have r404 := edge_target h true 5 2
  have r411 := chosen_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r448 := chosen_degree h true 8
  have r449 := opposite_degree h true 8
  have r466 := chosen_degree h true 9
  have r467 := opposite_degree h true 9
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r491 := edge_target h true 10 1
  have r499 := edge_target h true 10 3
  have r502 := chosen_degree h true 11
  have r520 := chosen_degree h true 12
  have r538 := chosen_degree h true 13
  have r539 := opposite_degree h true 13
  have r549 := edge_target h true 13 2
  have r557 := opposite_degree h true 14
  have r574 := chosen_degree h true 15
  have r575 := opposite_degree h true 15
  have r592 := direction_sum h
  have r597 := mixed_one_hot h 1 (by decide)
  have r598 := mixed_chosen h false 1 (by decide)
  have r599 := mixed_chosen h true 1 (by decide)
  have r600 := mixed_opposite_cap h 1 (by decide)
  have r602 := mixed_one_hot h 2 (by decide)
  have r603 := mixed_chosen h false 2 (by decide)
  have r604 := mixed_chosen h true 2 (by decide)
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
  have r644 := mixed_one_hot h 12 (by decide)
  have r645 := mixed_chosen h false 12 (by decide)
  have r646 := mixed_chosen h true 12 (by decide)
  have r647 := mixed_opposite_cap h 12 (by decide)
  have r648 := total_cap h 13
  have r649 := exposed_joint_cap h true 13 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r651 := total_cap h 14
  have r652 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r655 := mixed_one_hot h 15 (by decide)
  have r656 := mixed_chosen h false 15 (by decide)
  have r657 := mixed_chosen h true 15 (by decide)
  have r658 := mixed_opposite_cap h 15 (by decide)
  have r659 := exposure_link false 0 3 (pure := L082) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 1 (pure := L082) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 2 (pure := L082) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 0 (pure := L082) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 3 (pure := L082) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 2 (pure := L082) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L082) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 7 0 (pure := L082) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 7 3 (pure := L082) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 10 1 (pure := L082) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 10 3 (pure := L082) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 13 2 (pure := L082) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 13 0 (pure := L082) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 14 1 (pure := L082) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 14 0 (pure := L082) (K := K) (by decide) (by decide)
  have r686 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 10), (true, 13), (true, 14)}
  have r687 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r690 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r696 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r698 := (midpoint_caps h 0 10 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r792 := edge_overlap h true 7 1
  have r818 := edge_overlap h true 13 3
  have r819 := edge_overlap h true 14 0
  have r821 := edge_overlap h true 14 2
  have r828 := mixed_free_selector h true 1 (by decide)
  have r829 := mixed_free_selector h false 2 (by decide)
  have r830 := mixed_free_selector h true 2 (by decide)
  have r831 := mixed_free_selector h false 4 (by decide)
  have r832 := mixed_free_selector h true 4 (by decide)
  have r836 := mixed_free_selector h true 8 (by decide)
  have r838 := mixed_free_selector h true 9 (by decide)
  have r840 := mixed_free_selector h true 11 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L082) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L082) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L082) (.opposite false 7)
  have lower42 := eval_nonneg (K := K) (pure := L082) (.opposite false 10)
  have lower45 := eval_nonneg (K := K) (pure := L082) (.opposite false 13)
  have lower46 := eval_nonneg (K := K) (pure := L082) (.opposite false 14)
  have lower67 := eval_nonneg (K := K) (pure := L082) (.free false 3)
  have lower74 := eval_nonneg (K := K) (pure := L082) (.free false 10)
  have lower101 := eval_nonneg (K := K) (pure := L082) (.edge false 1 1)
  have lower102 := eval_nonneg (K := K) (pure := L082) (.edge false 1 2)
  have lower105 := eval_nonneg (K := K) (pure := L082) (.edge false 2 1)
  have lower114 := eval_nonneg (K := K) (pure := L082) (.edge false 4 2)
  have lower115 := eval_nonneg (K := K) (pure := L082) (.edge false 4 3)
  have lower117 := eval_nonneg (K := K) (pure := L082) (.edge false 5 1)
  have lower123 := eval_nonneg (K := K) (pure := L082) (.edge false 6 3)
  have lower129 := eval_nonneg (K := K) (pure := L082) (.edge false 8 1)
  have lower130 := eval_nonneg (K := K) (pure := L082) (.edge false 8 2)
  have lower131 := eval_nonneg (K := K) (pure := L082) (.edge false 8 3)
  have lower133 := eval_nonneg (K := K) (pure := L082) (.edge false 9 1)
  have lower134 := eval_nonneg (K := K) (pure := L082) (.edge false 9 2)
  have lower145 := eval_nonneg (K := K) (pure := L082) (.edge false 12 1)
  have lower149 := eval_nonneg (K := K) (pure := L082) (.edge false 13 1)
  have lower153 := eval_nonneg (K := K) (pure := L082) (.edge false 14 1)
  have lower160 := eval_nonneg (K := K) (pure := L082) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L082) (.edge true 0 1)
  have lower163 := eval_nonneg (K := K) (pure := L082) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L082) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L082) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L082) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L082) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L082) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L082) (.edge true 2 3)
  have lower174 := eval_nonneg (K := K) (pure := L082) (.edge true 3 2)
  have lower176 := eval_nonneg (K := K) (pure := L082) (.edge true 4 0)
  have lower184 := eval_nonneg (K := K) (pure := L082) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L082) (.edge true 6 3)
  have lower192 := eval_nonneg (K := K) (pure := L082) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L082) (.edge true 8 1)
  have lower195 := eval_nonneg (K := K) (pure := L082) (.edge true 8 3)
  have lower196 := eval_nonneg (K := K) (pure := L082) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L082) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L082) (.edge true 9 2)
  have lower204 := eval_nonneg (K := K) (pure := L082) (.edge true 11 0)
  have lower207 := eval_nonneg (K := K) (pure := L082) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L082) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L082) (.edge true 12 1)
  have lower220 := eval_nonneg (K := K) (pure := L082) (.edge true 15 0)
  have lower221 := eval_nonneg (K := K) (pure := L082) (.edge true 15 1)
  have lower223 := eval_nonneg (K := K) (pure := L082) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L082) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L082) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L082) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L082) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L082) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L082) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L082) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L082) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L082) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L082) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L082) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L082) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L082) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L082) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L082) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L082) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L082) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L082) (.mix 4 3 1)
  have lower254 := eval_nonneg (K := K) (pure := L082) (.mix 4 4 1)
  have lower256 := eval_nonneg (K := K) (pure := L082) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L082) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L082) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L082) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L082) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L082) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L082) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L082) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L082) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L082) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L082) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L082) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L082) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L082) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L082) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L082) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L082) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L082) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L082) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L082) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L082) (.mix 9 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L082) (.mix 11 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L082) (.mix 11 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L082) (.mix 11 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L082) (.mix 11 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L082) (.mix 11 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L082) (.mix 11 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L082) (.mix 11 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L082) (.mix 11 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L082) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L082) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L082) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L082) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L082) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L082) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L082) (.mix 12 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L082) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L082) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L082) (.mix 15 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L082) (.mix 15 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L082) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L082) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L082) (.mix 15 3 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r27 r39 r43 r44 r46 r54 r58 r61 r63 r67 r79 r80 r82 r99 r107 r112 r115 r116 r118 r121 r125 r133 r134 r135 r140 r144 r151 r152 r153 r154 r169 r170 r171 r187 r189 r193 r201 r208 r211 r220 r223 r224 r226 r233 r237 r243 r251 r256 r261 r270 r273 r277 r278 r280 r284 r287 r288 r292 r295 r296 r297 r298 r300 r302 r303 r312 r320 r321 r338 r339 r357 r363 r375 r385 r392 r393 r396 r404 r411 r429 r430 r448 r449 r466 r467 r484 r485 r491 r499 r502 r520 r538 r539 r549 r557 r574 r575 r592 r597 r598 r599 r600 r602 r603 r604 r606 r610 r611 r612 r613 r614 r618 r619 r620 r621 r622 r623 r626 r627 r628 r629 r631 r632 r633 r634 r635 r639 r640 r641 r642 r644 r645 r646 r647 r648 r649 r651 r652 r655 r656 r657 r658 r659 r661 r662 r665 r666 r668 r669 r671 r672 r674 r675 r678 r679 r682 r684 r686 r687 r690 r692 r696 r698 r792 r818 r819 r821 r828 r829 r830 r831 r832 r836 r838 r840 upper3 upper5 upper7 upper10 upper13 upper14 upper16 lower35 lower37 lower39 lower42 lower45 lower46 lower67 lower74 lower101 lower102 lower105 lower114 lower115 lower117 lower123 lower129 lower130 lower131 lower133 lower134 lower145 lower149 lower153 lower160 lower161 lower163 lower164 lower165 lower166 lower168 lower169 lower171 lower174 lower176 lower184 lower187 lower192 lower193 lower195 lower196 lower197 lower198 lower204 lower207 lower208 lower209 lower220 lower221 lower223 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower254 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower309 lower311 lower312 lower313
  have hbad : (0 : ℤ) ≤ -671729378 := by
    linear_combination
      1027735326 * (-r0) + 418618446 * (-r1)
      + 84466286 * (-r3) + 554124 * r4
      + 5213380 * (-r5) + 2497564 * (-r6)
      + 16805860 * r7 + 16805860 * (-r8)
      + 106976244 * r10 + 31587420 * r14
      + 61966020 * r18 + 36164952 * r22
      + 5704098 * (-r25) + 5704098 * r26
      + 61956328 * r27 + 4995128 * r39
      + 4145102 * r43 + 15335684 * r44
      + 88611388 * r46 + 13732596 * r54
      + 6642666 * r58 + 2497564 * (-r61)
      + 97304406 * r63 + 2652410 * r67
      + 3819990 * (-r79) + 39946780 * r80
      + 80646296 * r82 + 124413066 * r99
      + 10917478 * r107 + 2497564 * r112
      + 4374114 * (-r115) + 4374114 * r116
      + 77376356 * r118 + 35018542 * r121
      + 16174950 * r125 + 2715816 * r133
      + 2715816 * (-r134) + 91556216 * r135
      + 2161692 * r140 + 7929196 * r144
      + 16861528 * (-r151) + 16861528 * r152
      + 48956210 * r153 + 26850210 * r154
      + 8201662 * (-r169) + 8201662 * r170
      + 93126152 * r171 + 5213380 * (-r187)
      + 79252906 * r189 + 11094024 * r193
      + 12619868 * r201 + 84466286 * r208
      + 7647538 * r211 + 2497564 * r220
      + 203418 * r223 + 203418 * (-r224)
      + 84669704 * r226 + 22278326 * r233
      + 42647762 * r237 + 84262868 * r243
      + 13415042 * r251 + 2497564 * r256
      + 79252906 * r261 + 5213380 * r270
      + 6871678 * r273 + 5213380 * r277
      + 5213380 * (-r278) + 89679666 * r280
      + 4659256 * r284 + 9816506 * r287
      + 610254 * r288 + 4995128 * r292
      + 853198998 * (-r295) + 419228700 * (-r296)
      + 58484574 * (-r297) + 15029886 * r298
      + 43454688 * (-r300) + 55308255 * (-r302)
      + 3176319 * (-r303) + 46631007 * r312
      + 28424802 * (-r320) + 27715452 * r321
      + 43454688 * (-r338) + 15029886 * r339
      + 58484574 * (-r357) + 27715452 * r363
      + 58484574 * r375 + 40278369 * r385
      + 73514460 * r392 + 131999034 * (-r393)
      + 116969148 * r396 + 144684600 * r404
      + 58484574 * (-r411) + 15029886 * r429
      + 73514460 * (-r430) + 43454688 * (-r448)
      + 15029886 * r449 + 27715452 * (-r466)
      + 28424802 * r467 + 15029886 * r484
      + 73514460 * (-r485) + 30059772 * r491
      + 30059772 * r499 + 28424802 * (-r502)
      + 58484574 * (-r520) + 15029886 * r538
      + 73514460 * (-r539) + 86909376 * r549
      + 58484574 * (-r557) + 43454688 * (-r574)
      + 15029886 * (-r575) + 4138130766 * (-r592)
      + 9641868750 * r597 + 1009062852 * r598
      + 1009062852 * r599 + 417868590 * r600
      + 1326723750 * r602 + 265344750 * r603
      + 265344750 * r604 + 375411540 * r606
      + 9932186820 * r610 + 1147575666 * r611
      + 1204106442 * r612 + 360744126 * r613
      + 529919394 * r614 + 10008373060 * r618
      + 1092051160 * r619 + 1028652720 * r620
      + 419228700 * r621 + 588403968 * r622
      + 51368112 * r623 + 9746182712 * r626
      + 1100337920 * r627 + 1046804178 * r628
      + 390729714 * r629 + 10325293352 * r631
      + 1145466464 * r632 + 1113927126 * r633
      + 420863670 * r634 + 411315276 * r635
      + 9861525448 * r639 + 1035382864 * r640
      + 1028652720 * r641 + 419228700 * r642
      + 10008373060 * r644 + 1092051160 * r645
      + 1028652720 * r646 + 419228700 * r647
      + 588403968 * r648 + 51368112 * r649
      + 396285390 * r651 + 198397032 * r652
      + 9848054276 * r655 + 1021911692 * r656
      + 983563062 * r657 + 434258586 * r658
      + 14564208 * r659 + 175165434 * r661
      + 131710746 * r662 + 204340496 * r665
      + 117099892 * r666 + 173325672 * r668
      + 148114716 * r669 + 253593760 * r671
      + 67846628 * r672 + 318878492 * r674
      + 2561896 * r675 + 303739124 * r678
      + 17701264 * r679 + 235892496 * r682
      + 85547892 * r684 + 321440388 * r686
      + 39245694 * r687 + 219270882 * r690
      + 51368112 * r692 + 13469100 * r696
      + 184927932 * r698 + 116969148 * r792
      + 116969148 * r818 + 30059772 * r819
      + 30059772 * r821 + 57775224 * r828
      + 19480786 * r829 + 30059772 * r830
      + 36126790 * r831 + 116969148 * r832
      + 30059772 * r836 + 59193924 * r838
      + 30059772 * r840 + 321231530 * upper3
      + 530410252 * upper5 + 420003902 * upper7
      + 338232924 * upper10 + 434273044 * upper13
      + 320780456 * upper14 + 127682718 * upper16
      + 77025828 * lower35 + 77363508 * lower37
      + 130634702 * lower39 + 94771530 * lower42
      + 129327110 * lower45 + 86384310 * lower46
      + 2497564 * lower67 + 5213380 * lower74
      + 6258222 * lower101 + 490718 * lower102
      + 13214882 * lower105 + 15412470 * lower114
      + 1525844 * lower115 + 3269940 * lower117
      + 1876550 * lower123 + 17415652 * lower129
      + 11851566 * lower130 + 31169824 * lower131
      + 8755786 * lower133 + 2988282 * lower134
      + 350706 * lower145 + 5767504 * lower149
      + 757542 * lower153 + 42622689 * lower160
      + 40278369 * lower161 + 40278369 * lower163
      + 46631007 * lower164 + 86909376 * lower165
      + 116969148 * lower166 + 116969148 * lower168
      + 46631007 * lower169 + 116969148 * lower171
      + 30059772 * lower174 + 147028920 * lower176
      + 147028920 * lower184 + 116969148 * lower187
      + 30059772 * lower192 + 116969148 * lower193
      + 46631007 * lower195 + 27715452 * lower196
      + 27715452 * lower197 + 57775224 * lower198
      + 116969148 * lower204 + 86909376 * lower207
      + 147028920 * lower208 + 116969148 * lower209
      + 116969148 * lower220 + 116969148 * lower221
      + 116969148 * lower223 + 292553656 * lower224
      + 1355714196 * lower226 + 764519934 * lower227
      + 173325672 * lower228 + 764519934 * lower231
      + 173325672 * lower232 + 173325672 * lower233
      + 796034250 * lower236 + 530689500 * lower237
      + 265344750 * lower238 + 530689500 * lower241
      + 265344750 * lower242 + 265344750 * lower243
      + 2169342822 * lower246 + 1325980506 * lower247
      + 482618190 * lower248 + 1382511282 * lower251
      + 539148966 * lower252 + 595679742 * lower253
      + 169592328 * lower254 + 1599238680 * lower256
      + 989814660 * lower257 + 380390640 * lower258
      + 190195320 * lower259 + 926416220 * lower261
      + 316992200 * lower262 + 253593760 * lower263
      + 1738094904 * lower266 + 1082020440 * lower267
      + 425945976 * lower268 + 160601226 * lower269
      + 1028486698 * lower271 + 372412234 * lower272
      + 318878492 * lower273 + 1752944712 * lower276
      + 1059881256 * lower277 + 366817800 * lower278
      + 94618014 * lower279 + 1028341918 * lower281
      + 335278462 * lower282 + 303739124 * lower283
      + 1509059364 * lower286 + 899635344 * lower287
      + 290211324 * lower288 + 100016004 * lower289
      + 892905200 * lower291 + 283481180 * lower292
      + 276751036 * lower293 + 79825572 * lower294
      + 1599238680 * lower296 + 989814660 * lower297
      + 380390640 * lower298 + 190195320 * lower299
      + 926416220 * lower301 + 316992200 * lower302
      + 253593760 * lower303 + 1328700732 * lower306
      + 779396256 * lower307 + 230091780 * lower308
      + 115045890 * lower309 + 741047626 * lower311
      + 191743150 * lower312 + 153394520 * lower313
  omega

private abbrev L083 (c : Bool) : Finset Mask := if c then {3, 5, 6, 9, 11, 14} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_9_11_14 {K : Counts}
    (h : Admissible K L083) (hb : ProbeBounds K) : False := by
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
  have r36 := edge_target h false 1 2
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r46 := edge_target h false 2 0
  have r54 := edge_target h false 2 2
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r71 := edge_source h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r117 := edge_source h false 6 0
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r154 := edge_target h false 8 0
  have r162 := edge_target h false 8 2
  have r171 := edge_source h false 9 0
  have r179 := edge_source h false 9 2
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r190 := edge_target h false 10 0
  have r193 := edge_source h false 10 1
  have r198 := edge_target h false 10 2
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r212 := edge_target h false 11 1
  have r215 := edge_source h false 11 2
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r233 := edge_source h false 12 2
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r252 := edge_target h false 13 2
  have r261 := edge_source h false 14 0
  have r265 := edge_source h false 14 1
  have r269 := edge_source h false 14 2
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r283 := edge_source h false 15 1
  have r288 := edge_target h false 15 2
  have r291 := edge_source h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
  have r300 := edge_sum h true 2
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r316 := edge_source h true 0 3
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r352 := edge_source h true 2 3
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r359 := edge_target h true 3 0
  have r363 := edge_target h true 3 1
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r407 := edge_target h true 5 3
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r417 := edge_target h true 6 1
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r447 := opposite_degree h true 8
  have r461 := edge_target h true 8 3
  have r464 := chosen_degree h true 9
  have r465 := opposite_degree h true 9
  have r479 := edge_target h true 9 3
  have r482 := chosen_degree h true 10
  have r483 := opposite_degree h true 10
  have r500 := chosen_degree h true 11
  have r501 := opposite_degree h true 11
  have r504 := edge_target h true 11 0
  have r519 := chosen_degree h true 12
  have r520 := opposite_degree h true 12
  have r537 := chosen_degree h true 13
  have r538 := opposite_degree h true 13
  have r555 := chosen_degree h true 14
  have r556 := opposite_degree h true 14
  have r562 := edge_target h true 14 1
  have r566 := edge_target h true 14 2
  have r573 := chosen_degree h true 15
  have r574 := opposite_degree h true 15
  have r591 := direction_sum h
  have r596 := mixed_one_hot h 1 (by decide)
  have r597 := mixed_chosen h false 1 (by decide)
  have r598 := mixed_chosen h true 1 (by decide)
  have r599 := mixed_opposite_cap h 1 (by decide)
  have r601 := mixed_one_hot h 2 (by decide)
  have r602 := mixed_chosen h false 2 (by decide)
  have r603 := mixed_chosen h true 2 (by decide)
  have r604 := mixed_opposite_cap h 2 (by decide)
  have r605 := total_cap h 3
  have r609 := mixed_one_hot h 4 (by decide)
  have r610 := mixed_chosen h false 4 (by decide)
  have r611 := mixed_chosen h true 4 (by decide)
  have r612 := mixed_opposite_cap h 4 (by decide)
  have r613 := total_cap h 5
  have r616 := total_cap h 6
  have r620 := mixed_one_hot h 7 (by decide)
  have r621 := mixed_chosen h false 7 (by decide)
  have r622 := mixed_chosen h true 7 (by decide)
  have r623 := mixed_opposite_cap h 7 (by decide)
  have r625 := mixed_one_hot h 8 (by decide)
  have r626 := mixed_chosen h false 8 (by decide)
  have r627 := mixed_chosen h true 8 (by decide)
  have r628 := mixed_opposite_cap h 8 (by decide)
  have r629 := total_cap h 9
  have r633 := mixed_one_hot h 10 (by decide)
  have r634 := mixed_chosen h false 10 (by decide)
  have r635 := mixed_chosen h true 10 (by decide)
  have r636 := mixed_opposite_cap h 10 (by decide)
  have r637 := total_cap h 11
  have r638 := exposed_joint_cap h true 11 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r641 := mixed_one_hot h 12 (by decide)
  have r642 := mixed_chosen h false 12 (by decide)
  have r643 := mixed_chosen h true 12 (by decide)
  have r644 := mixed_opposite_cap h 12 (by decide)
  have r646 := mixed_one_hot h 13 (by decide)
  have r647 := mixed_chosen h false 13 (by decide)
  have r648 := mixed_chosen h true 13 (by decide)
  have r649 := mixed_opposite_cap h 13 (by decide)
  have r650 := total_cap h 14
  have r651 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r654 := mixed_one_hot h 15 (by decide)
  have r655 := mixed_chosen h false 15 (by decide)
  have r656 := mixed_chosen h true 15 (by decide)
  have r657 := mixed_opposite_cap h 15 (by decide)
  have r658 := exposure_link false 0 3 (pure := L083) (K := K) (by decide) (by decide)
  have r660 := exposure_link false 0 1 (pure := L083) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 2 (pure := L083) (K := K) (by decide) (by decide)
  have r663 := exposure_link true 3 1 (pure := L083) (K := K) (by decide) (by decide)
  have r664 := exposure_link true 3 0 (pure := L083) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 2 (pure := L083) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 5 2 (pure := L083) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 0 (pure := L083) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 3 (pure := L083) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 1 (pure := L083) (K := K) (by decide) (by decide)
  have r676 := exposure_link true 9 0 (pure := L083) (K := K) (by decide) (by decide)
  have r680 := exposure_link true 11 0 (pure := L083) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 11 2 (pure := L083) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 14 1 (pure := L083) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 11), (true, 14)}
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r693 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r701 := (midpoint_caps h 0 9 8 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r789 := edge_overlap h true 5 1
  have r790 := edge_overlap h true 5 2
  have r805 := edge_overlap h true 9 1
  have r815 := edge_overlap h true 11 3
  have r824 := edge_overlap h true 14 0
  have r827 := edge_overlap h true 14 3
  have r833 := mixed_free_selector h true 1 (by decide)
  have r837 := mixed_free_selector h true 4 (by decide)
  have r839 := mixed_free_selector h true 7 (by decide)
  have r841 := mixed_free_selector h true 8 (by decide)
  have r843 := mixed_free_selector h true 10 (by decide)
  have r847 := mixed_free_selector h true 13 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper260 := mix_upper (K := K) (pure := L083) 7 1 5
  have upper310 := mix_upper (K := K) (pure := L083) 15 1 5
  have lower35 := eval_nonneg (K := K) (pure := L083) (.opposite false 3)
  have lower38 := eval_nonneg (K := K) (pure := L083) (.opposite false 6)
  have lower41 := eval_nonneg (K := K) (pure := L083) (.opposite false 9)
  have lower43 := eval_nonneg (K := K) (pure := L083) (.opposite false 11)
  have lower46 := eval_nonneg (K := K) (pure := L083) (.opposite false 14)
  have lower67 := eval_nonneg (K := K) (pure := L083) (.free false 3)
  have lower111 := eval_nonneg (K := K) (pure := L083) (.edge false 3 3)
  have lower113 := eval_nonneg (K := K) (pure := L083) (.edge false 4 1)
  have lower117 := eval_nonneg (K := K) (pure := L083) (.edge false 5 1)
  have lower127 := eval_nonneg (K := K) (pure := L083) (.edge false 7 3)
  have lower129 := eval_nonneg (K := K) (pure := L083) (.edge false 8 1)
  have lower131 := eval_nonneg (K := K) (pure := L083) (.edge false 8 3)
  have lower145 := eval_nonneg (K := K) (pure := L083) (.edge false 12 1)
  have lower149 := eval_nonneg (K := K) (pure := L083) (.edge false 13 1)
  have lower160 := eval_nonneg (K := K) (pure := L083) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L083) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L083) (.edge true 0 2)
  have lower164 := eval_nonneg (K := K) (pure := L083) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L083) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L083) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L083) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L083) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L083) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L083) (.edge true 2 2)
  have lower175 := eval_nonneg (K := K) (pure := L083) (.edge true 3 3)
  have lower176 := eval_nonneg (K := K) (pure := L083) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L083) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L083) (.edge true 4 2)
  have lower188 := eval_nonneg (K := K) (pure := L083) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L083) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L083) (.edge true 7 2)
  have lower192 := eval_nonneg (K := K) (pure := L083) (.edge true 8 0)
  have lower197 := eval_nonneg (K := K) (pure := L083) (.edge true 9 1)
  have lower200 := eval_nonneg (K := K) (pure := L083) (.edge true 10 0)
  have lower202 := eval_nonneg (K := K) (pure := L083) (.edge true 10 2)
  have lower208 := eval_nonneg (K := K) (pure := L083) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L083) (.edge true 12 1)
  have lower210 := eval_nonneg (K := K) (pure := L083) (.edge true 12 2)
  have lower213 := eval_nonneg (K := K) (pure := L083) (.edge true 13 1)
  have lower214 := eval_nonneg (K := K) (pure := L083) (.edge true 13 2)
  have lower220 := eval_nonneg (K := K) (pure := L083) (.edge true 15 0)
  have lower222 := eval_nonneg (K := K) (pure := L083) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L083) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L083) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L083) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L083) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L083) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L083) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L083) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L083) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L083) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L083) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L083) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L083) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L083) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L083) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L083) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L083) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L083) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L083) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L083) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L083) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L083) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L083) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L083) (.mix 7 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L083) (.mix 7 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L083) (.mix 7 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L083) (.mix 7 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L083) (.mix 7 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L083) (.mix 7 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L083) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L083) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L083) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L083) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L083) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L083) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L083) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L083) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L083) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L083) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L083) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L083) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L083) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L083) (.mix 10 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L083) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L083) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L083) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L083) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L083) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L083) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L083) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L083) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L083) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L083) (.mix 13 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L083) (.mix 13 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L083) (.mix 13 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L083) (.mix 13 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L083) (.mix 13 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L083) (.mix 13 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L083) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L083) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L083) (.mix 15 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L083) (.mix 15 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L083) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L083) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L083) (.mix 15 3 1)
  have lower321 := eval_nonneg (K := K) (pure := L083) (.exposure true 11)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r7 r8 r10 r14 r18 r22 r27 r36 r43 r44 r46 r54 r62 r63 r67 r71 r79 r80 r97 r98 r99 r107 r117 r121 r125 r133 r134 r136 r140 r144 r151 r152 r154 r162 r171 r179 r187 r188 r190 r193 r198 r205 r206 r207 r212 r215 r223 r224 r233 r241 r242 r243 r244 r252 r261 r265 r269 r277 r278 r280 r283 r288 r291 r295 r296 r297 r298 r299 r300 r301 r302 r316 r320 r321 r338 r339 r352 r356 r357 r359 r363 r374 r375 r392 r393 r407 r410 r411 r417 r428 r429 r447 r461 r464 r465 r479 r482 r483 r500 r501 r504 r519 r520 r537 r538 r555 r556 r562 r566 r573 r574 r591 r596 r597 r598 r599 r601 r602 r603 r604 r605 r609 r610 r611 r612 r613 r616 r620 r621 r622 r623 r625 r626 r627 r628 r629 r633 r634 r635 r636 r637 r638 r641 r642 r643 r644 r646 r647 r648 r649 r650 r651 r654 r655 r656 r657 r658 r660 r661 r663 r664 r665 r667 r668 r669 r673 r676 r680 r681 r684 r687 r692 r693 r697 r701 r789 r790 r805 r815 r824 r827 r833 r837 r839 r841 r843 r847 upper3 upper5 upper6 upper9 upper11 upper14 upper16 upper260 upper310 lower35 lower38 lower41 lower43 lower46 lower67 lower111 lower113 lower117 lower127 lower129 lower131 lower145 lower149 lower160 lower161 lower162 lower164 lower165 lower166 lower167 lower168 lower169 lower170 lower175 lower176 lower177 lower178 lower188 lower189 lower190 lower192 lower197 lower200 lower202 lower208 lower209 lower210 lower213 lower214 lower220 lower222 lower223 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower321
  have hbad : (0 : ℤ) ≤ -16756200 := by
    linear_combination
      20813282 * (-r0) + 8316427 * (-r1)
      + 1384068 * (-r3) + 115216 * (-r4)
      + 1738396 * (-r5) + 314388 * r7
      + 314388 * (-r8) + 1698456 * r10
      + 230432 * r14 + 3476792 * r18
      + 1006956 * r22 + 1069680 * r27
      + 1778336 * r36 + 199172 * r43
      + 199172 * (-r44) + 1468024 * r46
      + 1937568 * r54 + 115216 * (-r62)
      + 1184896 * r63 + 115216 * r67
      + 1540712 * r71 + 1424008 * (-r79)
      + 1424008 * r80 + 39940 * (-r97)
      + 39940 * r98 + 2768136 * r99
      + 1698456 * r107 + 1186384 * r117
      + 1539224 * r121 + 1539224 * r125
      + 197684 * r133 + 197684 * (-r134)
      + 1581752 * r136 + 352840 * r140
      + 1820864 * r144 + 692568 * (-r151)
      + 692568 * r152 + 691500 * r154
      + 2469836 * r162 + 2076636 * r171
      + 1778336 * r179 + 199172 * r187
      + 199172 * (-r188) + 1468024 * r190
      + 1006956 * r193 + 1937568 * r198
      + 115216 * r205 + 115216 * (-r206)
      + 1300112 * r207 + 230432 * r212
      + 1592136 * r215 + 1424008 * (-r223)
      + 1424008 * r224 + 1006956 * r233
      + 39940 * (-r241) + 39940 * r242
      + 1732724 * r243 + 1035412 * r244
      + 1698456 * r252 + 1122592 * r261
      + 1539224 * r265 + 1539224 * r269
      + 261476 * r277 + 261476 * (-r278)
      + 1645544 * r280 + 416632 * r283
      + 1884656 * r288 + 63792 * r291
      + 18596111 * (-r295) + 8689507 * (-r296)
      + 598540 * (-r297) + 1176216 * r298
      + 46820 * r299 + 1200208 * r300
      + 570084 * (-r301) + 598540 * (-r302)
      + 452820 * r316 + 422739 * r320
      + 497077 * r321 + 462912 * (-r338)
      + 135628 * (-r339) + 153992 * r352
      + 1359828 * r356 + 1958368 * (-r357)
      + 47984 * r359 + 1810085 * r363
      + 1770292 * (-r374) + 1228664 * r375
      + 52448 * (-r392) + 546092 * (-r393)
      + 1022904 * r407 + 1335836 * r410
      + 1934376 * (-r411) + 2517680 * r417
      + 429992 * (-r428) + 159620 * (-r429)
      + 481276 * r447 + 570084 * r461
      + 694940 * r464 + 1293480 * (-r465)
      + 1762101 * r479 + 434456 * (-r482)
      + 46820 * r483 + 1340300 * r500
      + 1938840 * (-r501) + 210904 * r504
      + 1798748 * (-r519) + 1200208 * r520
      + 23992 * (-r537) + 505268 * r538
      + 1307380 * r555 + 1905920 * (-r556)
      + 2460768 * r562 + 153992 * r566
      + 458448 * (-r573) + 140092 * (-r574)
      + 82996394 * (-r591) + 77452578 * r596
      + 9762424 * r597 + 9762424 * r598
      + 2603678 * r599 + 198379548 * r601
      + 19910006 * r602 + 19833079 * r603
      + 8991495 * r604 + 14516627 * r605
      + 207152092 * r609 + 25085306 * r610
      + 24077723 * r611 + 7521195 * r612
      + 4267514 * r613 + 14282843 * r616
      + 198798060 * r620 + 20220230 * r621
      + 19912871 * r622 + 8909479 * r623
      + 129126690 * r625 + 16798102 * r626
      + 15742675 * r627 + 4199237 * r628
      + 9523505 * r629 + 203476452 * r633
      + 21222722 * r634 + 20532191 * r635
      + 8913943 * r636 + 12695023 * r637
      + 916102 * r638 + 214000896 * r641
      + 26092262 * r642 + 23992355 * r643
      + 7549651 * r644 + 202733516 * r646
      + 22665826 * r647 + 21907535 * r648
      + 8196607 * r649 + 14206403 * r650
      + 200864 * r651 + 202117972 * r654
      + 20509278 * r655 + 19971455 * r656
      + 9100855 * r657 + 938472 * r658
      + 1619308 * r660 + 5841848 * r661
      + 4071340 * r663 + 1927016 * r664
      + 2401272 * r665 + 483728 * r667
      + 1643288 * r668 + 6272612 * r669
      + 8399628 * r673 + 8399628 * r676
      + 3394836 * r680 + 2307568 * r681
      + 8399628 * r684 + 8399628 * r687
      + 1350936 * r692 + 6060269 * r693
      + 152880 * r697 + 3046442 * r701
      + 258888 * r789 + 755579 * r790
      + 894902 * r805 + 47984 * r815
      + 8928 * r824 + 56912 * r827
      + 1518356 * r833 + 56912 * r837
      + 8928 * r839 + 1079816 * r841
      + 210904 * r843 + 1079816 * r847
      + 9137479 * upper3 + 9011642 * upper5
      + 10489511 * upper6 + 9051865 * upper9
      + 8832655 * upper11 + 10406191 * upper14
      + 2325369 * upper16 + 1145052 * upper260
      + 156276 * upper310 + 2565664 * lower35
      + 2599976 * lower38 + 1633132 * lower41
      + 1596370 * lower43 + 2507728 * lower46
      + 115216 * lower67 + 115216 * lower111
      + 1308792 * lower113 + 122408 * lower117
      + 63792 * lower127 + 776524 * lower129
      + 1006956 * lower131 + 1308792 * lower145
      + 186200 * lower149 + 1277679 * lower160
      + 780988 * lower161 + 570084 * lower162
      + 753477 * lower164 + 1582449 * lower165
      + 1323561 * lower166 + 300657 * lower167
      + 3597496 * lower168 + 509732 * lower169
      + 3597496 * lower170 + 8928 * lower175
      + 3492600 * lower176 + 3751488 * lower177
      + 2970500 * lower178 + 3540584 * lower188
      + 1022904 * lower189 + 3588568 * lower190
      + 2469696 * lower192 + 395818 * lower197
      + 3549512 * lower200 + 3540584 * lower202
      + 2469696 * lower208 + 3751488 * lower209
      + 2517680 * lower210 + 210904 * lower213
      + 2517680 * lower214 + 3540584 * lower220
      + 3597496 * lower222 + 47984 * lower223
      + 7630413 * lower224 + 18872560 * lower226
      + 11713814 * lower227 + 4555068 * lower228
      + 11713814 * lower231 + 4555068 * lower232
      + 4555068 * lower233 + 23764038 * lower236
      + 12922454 * lower237 + 2080870 * lower238
      + 230781 * lower239 + 12845527 * lower241
      + 2003943 * lower242 + 1927016 * lower243
      + 45171138 * lower246 + 28614610 * lower247
      + 12058082 * lower248 + 3022749 * lower249
      + 27607027 * lower251 + 11050499 * lower252
      + 10042916 * lower253 + 25022774 * lower256
      + 14019382 * lower257 + 3015990 * lower258
      + 922077 * lower259 + 13712023 * lower261
      + 2708631 * lower262 + 2401272 * lower263
      + 33597358 * lower266 + 22053920 * lower267
      + 10510482 * lower268 + 3166281 * lower269
      + 20998493 * lower271 + 9455055 * lower272
      + 8399628 * lower273 + 28012394 * lower276
      + 16394146 * lower277 + 4775898 * lower278
      + 2071593 * lower279 + 15703615 * lower281
      + 4085367 * lower282 + 3394836 * lower283
      + 50671514 * lower286 + 34228810 * lower287
      + 17786106 * lower288 + 8893053 * lower289
      + 32128903 * lower291 + 15686199 * lower292
      + 13586292 * lower293 + 2593332 * lower294
      + 35211050 * lower296 + 21500122 * lower297
      + 7789194 * lower298 + 2274873 * lower299
      + 20741831 * lower301 + 7030903 * lower302
      + 6272612 * lower303 + 25124414 * lower306
      + 14253814 * lower307 + 3383214 * lower308
      + 1613469 * lower309 + 13715991 * lower311
      + 2845391 * lower312 + 2307568 * lower313
      + 2697224 * lower321
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
