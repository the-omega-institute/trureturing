/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch11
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

private abbrev L073 (c : Bool) : Finset Mask := if c then {3, 5, 6, 9, 10, 13} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_9_10_13 {K : Counts}
    (h : Admissible K L073) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r2 := free_sum h false
  have r3 := edge_sum h false 0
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
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r40 := edge_target h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r54 := edge_target h false 2 2
  have r58 := edge_target h false 2 3
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r103 := edge_source h false 5 1
  have r112 := edge_target h false 5 3
  have r115 := chosen_degree h false 6
  have r117 := edge_source h false 6 0
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r147 := edge_source h false 7 3
  have r148 := edge_target h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r175 := edge_source h false 9 1
  have r180 := edge_target h false 9 2
  have r187 := chosen_degree h false 10
  have r189 := edge_source h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r208 := edge_target h false 11 0
  have r212 := edge_target h false 11 1
  have r215 := edge_source h false 11 2
  have r216 := edge_target h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r243 := edge_source h false 13 0
  have r247 := edge_source h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r261 := edge_source h false 14 0
  have r265 := edge_source h false 14 1
  have r266 := edge_target h false 14 1
  have r270 := edge_target h false 14 2
  have r274 := edge_target h false 14 3
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r320 := chosen_degree h true 1
  have r323 := edge_target h true 1 0
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r345 := edge_target h true 2 1
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r395 := edge_target h true 5 0
  have r403 := edge_target h true 5 2
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r464 := chosen_degree h true 9
  have r465 := opposite_degree h true 9
  have r467 := edge_target h true 9 0
  have r479 := edge_target h true 9 3
  have r482 := chosen_degree h true 10
  have r483 := opposite_degree h true 10
  have r500 := chosen_degree h true 11
  have r501 := opposite_degree h true 11
  have r518 := chosen_degree h true 12
  have r519 := opposite_degree h true 12
  have r536 := chosen_degree h true 13
  have r537 := opposite_degree h true 13
  have r540 := edge_target h true 13 0
  have r544 := edge_target h true 13 1
  have r555 := chosen_degree h true 14
  have r556 := opposite_degree h true 14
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
  have r606 := exposed_joint_cap h true 3 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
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
  have r632 := total_cap h 10
  have r636 := mixed_one_hot h 11 (by decide)
  have r637 := mixed_chosen h false 11 (by decide)
  have r638 := mixed_chosen h true 11 (by decide)
  have r639 := mixed_opposite_cap h 11 (by decide)
  have r641 := mixed_one_hot h 12 (by decide)
  have r642 := mixed_chosen h false 12 (by decide)
  have r643 := mixed_chosen h true 12 (by decide)
  have r644 := mixed_opposite_cap h 12 (by decide)
  have r645 := total_cap h 13
  have r649 := mixed_one_hot h 14 (by decide)
  have r650 := mixed_chosen h false 14 (by decide)
  have r651 := mixed_chosen h true 14 (by decide)
  have r652 := mixed_opposite_cap h 14 (by decide)
  have r654 := mixed_one_hot h 15 (by decide)
  have r655 := mixed_chosen h false 15 (by decide)
  have r656 := mixed_chosen h true 15 (by decide)
  have r657 := mixed_opposite_cap h 15 (by decide)
  have r658 := exposure_link false 0 3 (pure := L073) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 2 (pure := L073) (K := K) (by decide) (by decide)
  have r663 := exposure_link true 3 1 (pure := L073) (K := K) (by decide) (by decide)
  have r664 := exposure_link true 3 0 (pure := L073) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 3 (pure := L073) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 2 (pure := L073) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 2 (pure := L073) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L073) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 6 2 (pure := L073) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 0 (pure := L073) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 9 3 (pure := L073) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 10 1 (pure := L073) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 10 2 (pure := L073) (K := K) (by decide) (by decide)
  have r686 := exposure_link true 13 0 (pure := L073) (K := K) (by decide) (by decide)
  have r687 := exposure_link true 13 1 (pure := L073) (K := K) (by decide) (by decide)
  have r689 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 10), (true, 13)}
  have r690 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r691 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r698 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r700 := (midpoint_caps h 0 6 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r701 := (midpoint_caps h 0 6 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r707 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r797 := edge_overlap h true 5 3
  have r798 := edge_overlap h true 6 0
  have r812 := edge_overlap h true 9 2
  have r814 := edge_overlap h true 10 0
  have r839 := mixed_free_selector h true 1 (by decide)
  have r841 := mixed_free_selector h true 2 (by decide)
  have r843 := mixed_free_selector h true 4 (by decide)
  have r847 := mixed_free_selector h true 8 (by decide)
  have r851 := mixed_free_selector h true 12 (by decide)
  have r853 := mixed_free_selector h true 14 (by decide)
  have r855 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper28 := chosen_upper_mixed h true 12 (by decide)
  have upper290 := mix_upper (K := K) (pure := L073) 12 1 5
  have upper309 := mix_upper (K := K) (pure := L073) 15 1 4
  have lower35 := eval_nonneg (K := K) (pure := L073) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L073) (.opposite false 5)
  have lower38 := eval_nonneg (K := K) (pure := L073) (.opposite false 6)
  have lower41 := eval_nonneg (K := K) (pure := L073) (.opposite false 9)
  have lower42 := eval_nonneg (K := K) (pure := L073) (.opposite false 10)
  have lower45 := eval_nonneg (K := K) (pure := L073) (.opposite false 13)
  have lower67 := eval_nonneg (K := K) (pure := L073) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L073) (.free false 5)
  have lower70 := eval_nonneg (K := K) (pure := L073) (.free false 6)
  have lower73 := eval_nonneg (K := K) (pure := L073) (.free false 9)
  have lower74 := eval_nonneg (K := K) (pure := L073) (.free false 10)
  have lower76 := eval_nonneg (K := K) (pure := L073) (.free false 12)
  have lower77 := eval_nonneg (K := K) (pure := L073) (.free false 13)
  have lower109 := eval_nonneg (K := K) (pure := L073) (.edge false 3 1)
  have lower113 := eval_nonneg (K := K) (pure := L073) (.edge false 4 1)
  have lower129 := eval_nonneg (K := K) (pure := L073) (.edge false 8 1)
  have lower157 := eval_nonneg (K := K) (pure := L073) (.edge false 15 1)
  have lower160 := eval_nonneg (K := K) (pure := L073) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L073) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L073) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L073) (.edge true 0 3)
  have lower165 := eval_nonneg (K := K) (pure := L073) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L073) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L073) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L073) (.edge true 2 0)
  have lower176 := eval_nonneg (K := K) (pure := L073) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L073) (.edge true 4 1)
  have lower188 := eval_nonneg (K := K) (pure := L073) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L073) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L073) (.edge true 7 2)
  have lower192 := eval_nonneg (K := K) (pure := L073) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L073) (.edge true 8 1)
  have lower204 := eval_nonneg (K := K) (pure := L073) (.edge true 11 0)
  have lower205 := eval_nonneg (K := K) (pure := L073) (.edge true 11 1)
  have lower207 := eval_nonneg (K := K) (pure := L073) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L073) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L073) (.edge true 12 1)
  have lower218 := eval_nonneg (K := K) (pure := L073) (.edge true 14 2)
  have lower219 := eval_nonneg (K := K) (pure := L073) (.edge true 14 3)
  have lower221 := eval_nonneg (K := K) (pure := L073) (.edge true 15 1)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L073) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L073) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L073) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L073) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L073) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L073) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L073) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L073) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L073) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L073) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L073) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L073) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L073) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L073) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L073) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L073) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L073) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L073) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L073) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L073) (.mix 7 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L073) (.mix 7 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L073) (.mix 7 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L073) (.mix 7 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L073) (.mix 7 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L073) (.mix 7 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L073) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L073) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L073) (.mix 8 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L073) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L073) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L073) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L073) (.mix 11 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L073) (.mix 11 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L073) (.mix 11 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L073) (.mix 11 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L073) (.mix 11 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L073) (.mix 11 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L073) (.mix 11 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L073) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L073) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L073) (.mix 12 1 3)
  have lower291 := eval_nonneg (K := K) (pure := L073) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L073) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L073) (.mix 12 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L073) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L073) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L073) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L073) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L073) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L073) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L073) (.mix 14 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L073) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L073) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L073) (.mix 15 1 3)
  have lower311 := eval_nonneg (K := K) (pure := L073) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L073) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L073) (.mix 15 3 1)
  have lower314 := eval_nonneg (K := K) (pure := L073) (.mix 15 4 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r27 r32 r36 r40 r43 r44 r54 r58 r61 r62 r63 r79 r80 r97 r98 r99 r103 r112 r115 r117 r121 r125 r133 r136 r140 r144 r147 r148 r151 r152 r169 r170 r171 r175 r180 r187 r189 r193 r201 r205 r208 r212 r215 r216 r220 r223 r224 r226 r233 r237 r243 r247 r252 r256 r259 r260 r261 r265 r266 r270 r274 r277 r278 r279 r295 r296 r297 r298 r299 r302 r303 r320 r323 r338 r339 r345 r356 r357 r374 r375 r392 r393 r395 r403 r410 r411 r428 r429 r446 r447 r464 r465 r467 r479 r482 r483 r500 r501 r518 r519 r536 r537 r540 r544 r555 r556 r573 r574 r591 r596 r597 r598 r599 r601 r602 r603 r604 r605 r606 r609 r610 r611 r612 r613 r616 r620 r621 r622 r623 r625 r626 r627 r628 r629 r632 r636 r637 r638 r639 r641 r642 r643 r644 r645 r649 r650 r651 r652 r654 r655 r656 r657 r658 r661 r663 r664 r665 r666 r668 r669 r672 r677 r678 r681 r684 r686 r687 r689 r690 r691 r698 r700 r701 r707 r797 r798 r812 r814 r839 r841 r843 r847 r851 r853 r855 upper3 upper5 upper6 upper9 upper10 upper13 upper16 upper28 upper290 upper309 lower35 lower37 lower38 lower41 lower42 lower45 lower67 lower69 lower70 lower73 lower74 lower76 lower77 lower109 lower113 lower129 lower157 lower160 lower161 lower162 lower163 lower165 lower166 lower167 lower168 lower176 lower177 lower188 lower189 lower190 lower192 lower193 lower204 lower205 lower207 lower208 lower209 lower218 lower219 lower221 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower311 lower312 lower313 lower314
  have hbad : (0 : ℤ) ≤ -325200 := by
    linear_combination
      2129063 * (-r0) + 901129 * (-r1)
      + 23856 * r2 + 43006 * (-r3)
      + 21503 * (-r5) + 21503 * (-r6)
      + 17967 * r7 + 5889 * r8
      + 39185 * r10 + 47712 * r14
      + 90718 * r18 + 90718 * r22
      + 45644 * r25 + 21788 * (-r26)
      + 94539 * r27 + 8527 * r32
      + 51533 * r36 + 51533 * r40
      + 5889 * (-r43) + 29745 * r44
      + 15614 * r54 + 15614 * r58
      + 21503 * (-r61) + 37117 * (-r62)
      + 51248 * r63 + 27392 * (-r79)
      + 51248 * r80 + 285 * r97
      + 15614 * (-r98) + 94539 * r99
      + 285 * r103 + 21788 * r112
      + 35344 * (-r115) + 7662 * r117
      + 15904 * r121 + 15904 * r125
      + 23856 * r133 + 66862 * r136
      + 8242 * r140 + 8242 * r144
      + 37967 * r147 + 52751 * r148
      + 27392 * (-r151) + 51248 * r152
      + 285 * r169 + 15614 * (-r170)
      + 94539 * r171 + 285 * r175
      + 21788 * r180 + 35344 * (-r187)
      + 7662 * r189 + 15904 * r193
      + 15904 * r201 + 23856 * r205
      + 66862 * r208 + 8242 * r212
      + 37967 * r215 + 52751 * r216
      + 8242 * r220 + 13841 * (-r223)
      + 5889 * r224 + 29165 * r226
      + 58910 * r233 + 58910 * r237
      + 48895 * r243 + 45359 * r247
      + 5889 * r252 + 5889 * r256
      + 10015 * r259 + 13841 * r260
      + 98380 * r261 + 8792 * r265
      + 7112 * r266 + 31518 * r270
      + 31518 * r274 + 21503 * (-r277)
      + 45359 * r278 + 35344 * r279
      + 1745807 * (-r295) + 919666 * (-r296)
      + 113621 * (-r297) + 41523 * r298
      + 21503 * r299 + 185719 * (-r302)
      + 72098 * r303 + 5319 * r320
      + 35894 * r323 + 93601 * r338
      + 20020 * r339 + 144196 * r345
      + 21503 * r356 + 135124 * (-r357)
      + 72098 * (-r374) + 41523 * r375
      + 43006 * r392 + 156627 * (-r393)
      + 43006 * r395 + 43006 * r403
      + 20020 * (-r410) + 93601 * (-r411)
      + 92118 * (-r428) + 21503 * (-r429)
      + 72098 * (-r446) + 41523 * r447
      + 43006 * r464 + 156627 * (-r465)
      + 43006 * r467 + 43006 * r479
      + 20020 * (-r482) + 93601 * (-r483)
      + 92118 * (-r500) + 21503 * (-r501)
      + 41523 * (-r518) + 72098 * r519
      + 156627 * r536 + 270248 * (-r537)
      + 187202 * r540 + 227242 * r544
      + 50595 * (-r555) + 20020 * r556
      + 21503 * r573 + 92118 * r574
      + 8501498 * (-r591) + 19816422 * r596
      + 2074184 * r597 + 2074184 * r598
      + 858682 * r599 + 18791172 * r601
      + 2146730 * r602 + 2146730 * r603
      + 732502 * r604 + 1109531 * r605
      + 209264 * r606 + 12378930 * r609
      + 1501505 * r610 + 1501505 * r611
      + 442855 * r612 + 1389547 * r613
      + 845602 * r616 + 20316428 * r620
      + 2095462 * r621 + 2022161 * r622
      + 901129 * r623 + 9305936 * r625
      + 1166535 * r626 + 1166535 * r627
      + 315751 * r628 + 1389547 * r629
      + 678117 * r632 + 20316428 * r636
      + 2095462 * r637 + 2022161 * r638
      + 901129 * r639 + 21238344 * r641
      + 2288406 * r642 + 2288406 * r643
      + 890574 * r644 + 1275926 * r645
      + 20427156 * r649 + 2206190 * r650
      + 2146730 * r651 + 859606 * r652
      + 21197296 * r654 + 2228916 * r655
      + 2363024 * r656 + 870554 * r657
      + 285895 * r658 + 366657 * r661
      + 36970 * r663 + 29174 * r664
      + 293204 * r665 + 293204 * r666
      + 36757 * r668 + 615795 * r669
      + 652552 * r672 + 369459 * r677
      + 283093 * r678 + 165574 * r681
      + 486978 * r684 + 507258 * r686
      + 145294 * r687 + 652552 * r689
      + 140753 * r690 + 6243 * r691
      + 127104 * r698 + 40381 * r700
      + 354867 * r701 + 522352 * r707
      + 227242 * r797 + 83046 * r798
      + 227242 * r812 + 83046 * r814
      + 118940 * r839 + 227242 * r841
      + 83046 * r843 + 83046 * r847
      + 144196 * r851 + 83046 * r853
      + 227242 * r855 + 704275 * upper3
      + 833485 * upper5 + 719229 * upper6
      + 833485 * upper9 + 551744 * upper10
      + 947391 * upper13 + 536040 * upper16
      + 14558 * upper28 + 74670 * upper290
      + 59810 * upper309 + 287547 * lower35
      + 375912 * lower37 + 185346 * lower38
      + 375912 * lower41 + 185346 * lower42
      + 302056 * lower45 + 82476 * lower67
      + 39185 * lower69 + 59200 * lower70
      + 39185 * lower73 + 59200 * lower74
      + 31808 * lower76 + 23856 * lower77
      + 43291 * lower109 + 27392 * lower113
      + 27392 * lower129 + 21503 * lower157
      + 227242 * lower160 + 187202 * lower161
      + 144196 * lower162 + 144196 * lower163
      + 151308 * lower165 + 151308 * lower166
      + 151308 * lower167 + 83046 * lower168
      + 270248 * lower176 + 187202 * lower177
      + 227242 * lower188 + 270248 * lower189
      + 227242 * lower190 + 270248 * lower192
      + 187202 * lower193 + 227242 * lower204
      + 270248 * lower205 + 227242 * lower207
      + 353294 * lower208 + 43006 * lower209
      + 144196 * lower218 + 144196 * lower219
      + 270248 * lower221 + 555810 * lower224
      + 2787824 * lower226 + 1572322 * lower227
      + 356820 * lower228 + 1572322 * lower231
      + 356820 * lower232 + 356820 * lower233
      + 3510182 * lower236 + 2095954 * lower237
      + 681726 * lower238 + 2095954 * lower241
      + 681726 * lower242 + 681726 * lower243
      + 2733095 * lower246 + 1674445 * lower247
      + 615795 * lower248 + 1674445 * lower251
      + 615795 * lower252 + 615795 * lower253
      + 2681870 * lower256 + 1560838 * lower257
      + 439806 * lower258 + 219903 * lower259
      + 1487537 * lower261 + 366505 * lower262
      + 293204 * lower263 + 2236601 * lower266
      + 1385817 * lower267 + 535033 * lower268
      + 1385817 * lower271 + 535033 * lower272
      + 535033 * lower273 + 2681870 * lower276
      + 1560838 * lower277 + 439806 * lower278
      + 219903 * lower279 + 1487537 * lower281
      + 366505 * lower282 + 293204 * lower283
      + 3302922 * lower286 + 1905090 * lower287
      + 507258 * lower288 + 1905090 * lower291
      + 507258 * lower292 + 507258 * lower293
      + 3180146 * lower296 + 1893022 * lower297
      + 605898 * lower298 + 178380 * lower299
      + 1833562 * lower301 + 546438 * lower302
      + 486978 * lower303 + 3547046 * lower306
      + 2054576 * lower307 + 562106 * lower308
      + 2188684 * lower311 + 696214 * lower312
      + 830322 * lower313 + 342514 * lower314
  omega

private abbrev L081 (c : Bool) : Finset Mask := if c then {3, 5, 7, 9, 14, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_9_14_15 {K : Counts}
    (h : Admissible K L081) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r2 := free_sum h false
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
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r40 := edge_target h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r72 := edge_target h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r99 := edge_source h false 5 0
  have r104 := edge_target h false 5 1
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r130 := edge_target h false 6 3
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r148 := edge_target h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r171 := edge_source h false 9 0
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r208 := edge_target h false 11 0
  have r212 := edge_target h false 11 1
  have r216 := edge_target h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r248 := edge_target h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r265 := edge_source h false 14 1
  have r269 := edge_source h false 14 2
  have r273 := edge_source h false 14 3
  have r277 := chosen_degree h false 15
  have r280 := edge_target h false 15 0
  have r283 := edge_source h false 15 1
  have r287 := edge_source h false 15 2
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r299 := edge_sum h true 1
  have r300 := edge_sum h true 2
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r323 := edge_target h true 1 0
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r359 := edge_target h true 3 0
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r395 := edge_target h true 5 0
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r432 := edge_target h true 7 0
  have r447 := chosen_degree h true 8
  have r448 := opposite_degree h true 8
  have r465 := chosen_degree h true 9
  have r466 := opposite_degree h true 9
  have r468 := edge_target h true 9 0
  have r483 := chosen_degree h true 10
  have r484 := opposite_degree h true 10
  have r501 := chosen_degree h true 11
  have r502 := opposite_degree h true 11
  have r519 := chosen_degree h true 12
  have r520 := opposite_degree h true 12
  have r537 := chosen_degree h true 13
  have r538 := opposite_degree h true 13
  have r555 := chosen_degree h true 14
  have r556 := opposite_degree h true 14
  have r562 := edge_target h true 14 1
  have r566 := edge_target h true 14 2
  have r570 := edge_target h true 14 3
  have r573 := chosen_degree h true 15
  have r574 := opposite_degree h true 15
  have r581 := edge_target h true 15 1
  have r585 := edge_target h true 15 2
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
  have r626 := mixed_one_hot h 8 (by decide)
  have r627 := mixed_chosen h false 8 (by decide)
  have r628 := mixed_chosen h true 8 (by decide)
  have r629 := mixed_opposite_cap h 8 (by decide)
  have r630 := total_cap h 9
  have r634 := mixed_one_hot h 10 (by decide)
  have r635 := mixed_chosen h false 10 (by decide)
  have r636 := mixed_chosen h true 10 (by decide)
  have r637 := mixed_opposite_cap h 10 (by decide)
  have r639 := mixed_one_hot h 11 (by decide)
  have r640 := mixed_chosen h false 11 (by decide)
  have r641 := mixed_chosen h true 11 (by decide)
  have r642 := mixed_opposite_cap h 11 (by decide)
  have r644 := mixed_one_hot h 12 (by decide)
  have r645 := mixed_chosen h false 12 (by decide)
  have r646 := mixed_chosen h true 12 (by decide)
  have r647 := mixed_opposite_cap h 12 (by decide)
  have r649 := mixed_one_hot h 13 (by decide)
  have r650 := mixed_chosen h false 13 (by decide)
  have r651 := mixed_chosen h true 13 (by decide)
  have r652 := mixed_opposite_cap h 13 (by decide)
  have r653 := total_cap h 14
  have r654 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r656 := total_cap h 15
  have r659 := exposure_link false 0 3 (pure := L081) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 1 (pure := L081) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 2 (pure := L081) (K := K) (by decide) (by decide)
  have r663 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r664 := exposure_link true 3 1 (pure := L081) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 0 (pure := L081) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 2 (pure := L081) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L081) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 7 0 (pure := L081) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 9 0 (pure := L081) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 14 2 (pure := L081) (K := K) (by decide) (by decide)
  have r680 := exposure_link true 14 1 (pure := L081) (K := K) (by decide) (by decide)
  have r682 := exposure_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r686 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 9), (true, 14), (true, 15)}
  have r690 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r698 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r777 := edge_overlap h true 3 2
  have r784 := edge_overlap h true 5 1
  have r794 := edge_overlap h true 7 3
  have r800 := edge_overlap h true 9 1
  have r801 := edge_overlap h true 9 2
  have r819 := edge_overlap h true 14 0
  have r826 := edge_overlap h true 15 3
  have r828 := mixed_free_selector h true 1 (by decide)
  have r830 := mixed_free_selector h true 2 (by decide)
  have r832 := mixed_free_selector h true 4 (by decide)
  have r834 := mixed_free_selector h true 6 (by decide)
  have r836 := mixed_free_selector h true 8 (by decide)
  have r838 := mixed_free_selector h true 10 (by decide)
  have r842 := mixed_free_selector h true 12 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L081) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L081) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L081) (.opposite false 7)
  have lower41 := eval_nonneg (K := K) (pure := L081) (.opposite false 9)
  have lower46 := eval_nonneg (K := K) (pure := L081) (.opposite false 14)
  have lower47 := eval_nonneg (K := K) (pure := L081) (.opposite false 15)
  have lower67 := eval_nonneg (K := K) (pure := L081) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L081) (.free false 5)
  have lower73 := eval_nonneg (K := K) (pure := L081) (.free false 9)
  have lower78 := eval_nonneg (K := K) (pure := L081) (.free false 14)
  have lower79 := eval_nonneg (K := K) (pure := L081) (.free false 15)
  have lower104 := eval_nonneg (K := K) (pure := L081) (.edge false 2 0)
  have lower105 := eval_nonneg (K := K) (pure := L081) (.edge false 2 1)
  have lower106 := eval_nonneg (K := K) (pure := L081) (.edge false 2 2)
  have lower112 := eval_nonneg (K := K) (pure := L081) (.edge false 4 0)
  have lower113 := eval_nonneg (K := K) (pure := L081) (.edge false 4 1)
  have lower114 := eval_nonneg (K := K) (pure := L081) (.edge false 4 2)
  have lower128 := eval_nonneg (K := K) (pure := L081) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L081) (.edge false 8 3)
  have lower136 := eval_nonneg (K := K) (pure := L081) (.edge false 10 0)
  have lower138 := eval_nonneg (K := K) (pure := L081) (.edge false 10 2)
  have lower144 := eval_nonneg (K := K) (pure := L081) (.edge false 12 0)
  have lower145 := eval_nonneg (K := K) (pure := L081) (.edge false 12 1)
  have lower160 := eval_nonneg (K := K) (pure := L081) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L081) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L081) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L081) (.edge true 0 3)
  have lower165 := eval_nonneg (K := K) (pure := L081) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L081) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L081) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L081) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L081) (.edge true 2 2)
  have lower174 := eval_nonneg (K := K) (pure := L081) (.edge true 3 2)
  have lower176 := eval_nonneg (K := K) (pure := L081) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L081) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L081) (.edge true 4 2)
  have lower184 := eval_nonneg (K := K) (pure := L081) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L081) (.edge true 6 3)
  have lower192 := eval_nonneg (K := K) (pure := L081) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L081) (.edge true 8 3)
  have lower200 := eval_nonneg (K := K) (pure := L081) (.edge true 10 0)
  have lower202 := eval_nonneg (K := K) (pure := L081) (.edge true 10 2)
  have lower205 := eval_nonneg (K := K) (pure := L081) (.edge true 11 1)
  have lower206 := eval_nonneg (K := K) (pure := L081) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L081) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L081) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L081) (.edge true 12 1)
  have lower213 := eval_nonneg (K := K) (pure := L081) (.edge true 13 1)
  have lower214 := eval_nonneg (K := K) (pure := L081) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L081) (.edge true 13 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L081) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L081) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L081) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L081) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L081) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L081) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L081) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L081) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L081) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L081) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L081) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L081) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L081) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L081) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L081) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L081) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L081) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L081) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L081) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L081) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L081) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L081) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L081) (.mix 6 1 3)
  have lower261 := eval_nonneg (K := K) (pure := L081) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L081) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L081) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L081) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L081) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L081) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L081) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L081) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L081) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L081) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L081) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L081) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L081) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L081) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L081) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L081) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L081) (.mix 10 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L081) (.mix 11 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L081) (.mix 11 1 2)
  have lower291 := eval_nonneg (K := K) (pure := L081) (.mix 11 2 1)
  have lower296 := eval_nonneg (K := K) (pure := L081) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L081) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L081) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L081) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L081) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L081) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L081) (.mix 12 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L081) (.mix 13 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L081) (.mix 13 1 2)
  have lower311 := eval_nonneg (K := K) (pure := L081) (.mix 13 2 1)
  have lower319 := eval_nonneg (K := K) (pure := L081) (.exposure true 7)
  have lower322 := eval_nonneg (K := K) (pure := L081) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r32 r36 r40 r43 r44 r63 r67 r72 r79 r80 r99 r104 r107 r115 r116 r121 r125 r130 r133 r134 r135 r140 r144 r148 r151 r152 r169 r171 r183 r187 r188 r193 r201 r205 r206 r207 r208 r212 r216 r220 r223 r224 r233 r237 r241 r242 r243 r244 r248 r252 r256 r265 r269 r273 r277 r280 r283 r287 r295 r296 r297 r299 r300 r301 r302 r320 r321 r323 r338 r339 r356 r357 r359 r374 r375 r392 r393 r395 r410 r411 r428 r429 r432 r447 r448 r465 r466 r468 r483 r484 r501 r502 r519 r520 r537 r538 r555 r556 r562 r566 r570 r573 r574 r581 r585 r592 r597 r598 r599 r600 r602 r603 r604 r605 r606 r610 r611 r612 r613 r614 r618 r619 r620 r621 r622 r626 r627 r628 r629 r630 r634 r635 r636 r637 r639 r640 r641 r642 r644 r645 r646 r647 r649 r650 r651 r652 r653 r654 r656 r659 r661 r662 r663 r664 r665 r668 r669 r672 r674 r679 r680 r682 r686 r690 r692 r697 r698 r777 r784 r794 r800 r801 r819 r826 r828 r830 r832 r834 r836 r838 r842 upper3 upper5 upper7 upper9 upper14 upper15 upper16 lower35 lower37 lower39 lower41 lower46 lower47 lower67 lower69 lower73 lower78 lower79 lower104 lower105 lower106 lower112 lower113 lower114 lower128 lower131 lower136 lower138 lower144 lower145 lower160 lower161 lower162 lower163 lower165 lower166 lower168 lower169 lower170 lower174 lower176 lower177 lower178 lower184 lower187 lower192 lower195 lower200 lower202 lower205 lower206 lower207 lower208 lower209 lower213 lower214 lower215 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower291 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower311 lower319 lower322
  have hbad : (0 : ℤ) ≤ -130332026 := by
    linear_combination
      176227008 * (-r0) + 82380450 * (-r1)
      + 1736838 * r2 + 3778674 * (-r4)
      + 3778674 * (-r5) + 1060062 * (-r6)
      + 720138 * r7 + 1016700 * r8
      + 3473676 * r10 + 15628338 * r14
      + 15628338 * r18 + 15628338 * r22
      + 1016700 * (-r25) + 2753538 * r26
      + 2761974 * r32 + 2761974 * r36
      + 43362 * r40 + 9392688 * (-r43)
      + 11129526 * r44 + 11129526 * r63
      + 6532212 * r67 + 1245315 * r72
      + 9392688 * (-r79) + 11129526 * r80
      + 11129526 * r99 + 1245315 * r104
      + 6532212 * r107 + 2533359 * r115
      + 796521 * (-r116) + 17441559 * r121
      + 17441559 * r125 + 3593421 * r130
      + 4270197 * r133 + 2533359 * (-r134)
      + 3473676 * r135 + 8048871 * r140
      + 8048871 * r144 + 5330259 * r148
      + 12111300 * (-r151) + 13848138 * r152
      + 2718612 * (-r169) + 11129526 * r171
      + 1094988 * r183 + 6595788 * (-r187)
      + 8332626 * r188 + 11031024 * r193
      + 5593800 * r201 + 2796900 * r205
      + 1060062 * (-r206) + 3284964 * r207
      + 7844562 * r208 + 6575574 * r212
      + 6575574 * r216 + 3856962 * r220
      + 6595788 * (-r223) + 8332626 * r224
      + 11031024 * r233 + 5593800 * r237
      + 2796900 * r241 + 1060062 * (-r242)
      + 3284964 * r243 + 7844562 * r244
      + 6575574 * r248 + 6575574 * r252
      + 3856962 * r256 + 12111300 * r265
      + 12111300 * r269 + 263541 * r273
      + 1473297 * r277 + 1473297 * r280
      + 4191909 * r283 + 4191909 * r287
      + 162483270 * (-r295) + 68616624 * (-r296)
      + 8590242 * (-r297) + 2284206 * r299
      + 2284206 * r300 + 434406 * (-r301)
      + 8590242 * (-r302) + 10713726 * r320
      + 2992296 * (-r321) + 10713726 * r323
      + 3313740 * (-r338) + 4636458 * r339
      + 5276502 * r356 + 13866744 * (-r357)
      + 9912960 * r359 + 3313740 * (-r374)
      + 4636458 * r375 + 5276502 * r392
      + 13866744 * (-r393) + 9912960 * r395
      + 2352252 * (-r410) + 5085351 * r411
      + 16150950 * r428 + 24741192 * (-r429)
      + 21236301 * r432 + 595128 * (-r447)
      + 7355070 * r448 + 2557890 * r465
      + 11148132 * (-r466) + 9912960 * r468
      + 5070864 * (-r483) + 2879334 * r484
      + 2879334 * (-r501) + 5710908 * (-r502)
      + 5070864 * (-r519) + 2879334 * r520
      + 2879334 * (-r537) + 5710908 * (-r538)
      + 4653384 * r555 + 13243626 * (-r556)
      + 5248512 * r562 + 5248512 * r566
      + 10173141 * r570 + 13243626 * r573
      + 21833868 * (-r574) + 5248512 * r581
      + 5248512 * r585 + 732116886 * (-r592)
      + 686333808 * r597 + 90997752 * r598
      + 90997752 * r599 + 21031368 * r600
      + 991601856 * r602 + 134023728 * r603
      + 131782026 * r604 + 29429538 * r605
      + 75026184 * r606 + 1730605968 * r610
      + 204405072 * r611 + 202163370 * r612
      + 64620210 * r613 + 95528844 * r614
      + 1950020388 * r618 + 203510049 * r619
      + 203510049 * r620 + 84770013 * r621
      + 108781908 * r622 + 1681670952 * r626
      + 212560908 * r627 + 210319206 * r628
      + 56464374 * r629 + 72609354 * r630
      + 1764947256 * r634 + 212639196 * r635
      + 196891998 * r636 + 65227134 * r637
      + 1796773356 * r639 + 171121272 * r640
      + 171121272 * r641 + 85560636 * r642
      + 1764947256 * r644 + 212639196 * r645
      + 196891998 * r646 + 65227134 * r647
      + 1796773356 * r649 + 171121272 * r650
      + 171121272 * r651 + 85560636 * r652
      + 96141986 * r653 + 12205516 * r654
      + 111689232 * r656 + 44614800 * r659
      + 36458964 * r661 + 36458964 * r662
      + 2983428 * r663 + 24467508 * r664
      + 75164652 * r665 + 24467508 * r668
      + 75164652 * r669 + 33970023 * r672
      + 99632160 * r674 + 82184928 * r679
      + 82184928 * r680 + 10789616 * r682
      + 99632160 * r686 + 35190672 * r690
      + 14688012 * r692 + 12422466 * r697
      + 29451666 * r698 + 1246236 * r777
      + 21748896 * r784 + 5248512 * r794
      + 5437224 * r800 + 5437224 * r801
      + 17180484 * r819 + 11063160 * r826
      + 16311672 * r828 + 9912960 * r830
      + 9912960 * r832 + 11323341 * r834
      + 15350184 * r836 + 6398712 * r838
      + 6398712 * r842 + 48481218 * upper3
      + 68983878 * upper5 + 58108185 * upper7
      + 65094672 * upper9 + 80160131 * upper14
      + 68501703 * upper15 + 29593296 * upper16
      + 13168599 * lower35 + 13168599 * lower37
      + 16310751 * lower39 + 6486060 * lower41
      + 20900334 * lower46 + 10827375 * lower47
      + 1736838 * lower67 + 1736838 * lower69
      + 4455450 * lower73 + 1736838 * lower78
      + 263541 * lower79 + 9392688 * lower104
      + 4597314 * lower105 + 6410535 * lower106
      + 9392688 * lower112 + 6410535 * lower113
      + 4597314 * lower114 + 12111300 * lower128
      + 10034538 * lower131 + 7655850 * lower136
      + 2817114 * lower138 + 7655850 * lower144
      + 2817114 * lower145 + 11582538 * lower160
      + 6237990 * lower161 + 6237990 * lower162
      + 800766 * lower163 + 5437224 * lower165
      + 5437224 * lower166 + 17180484 * lower168
      + 5597946 * lower169 + 512595 * lower170
      + 20502660 * lower174 + 17180484 * lower176
      + 512595 * lower177 + 5597946 * lower178
      + 27093444 * lower184 + 15161472 * lower187
      + 11743260 * lower192 + 160722 * lower195
      + 10781772 * lower200 + 20598696 * lower202
      + 16311672 * lower205 + 26997408 * lower206
      + 16311672 * lower207 + 10781772 * lower208
      + 20598696 * lower209 + 26997408 * lower213
      + 16311672 * lower214 + 16311672 * lower215
      + 43638708 * lower224 + 188867784 * lower226
      + 118901400 * lower227 + 48935016 * lower228
      + 118901400 * lower231 + 48935016 * lower232
      + 48935016 * lower233 + 284353032 * lower236
      + 182000544 * lower237 + 79648056 * lower238
      + 6725106 * lower239 + 179758842 * lower241
      + 77406354 * lower242 + 75164652 * lower243
      + 354734376 * lower246 + 217191216 * lower247
      + 79648056 * lower248 + 6725106 * lower249
      + 214949514 * lower251 + 77406354 * lower252
      + 75164652 * lower253 + 271450095 * lower256
      + 152710059 * lower257 + 33970023 * lower258
      + 152710059 * lower261 + 33970023 * lower262
      + 33970023 * lower263 + 411825228 * lower266
      + 257970396 * lower267 + 104115564 * lower268
      + 6725106 * lower269 + 255728694 * lower271
      + 101873862 * lower272 + 99632160 * lower273
      + 377009052 * lower276 + 245344188 * lower277
      + 113679324 * lower278 + 47241594 * lower279
      + 229596990 * lower281 + 97932126 * lower282
      + 82184928 * lower283 + 171121272 * lower286
      + 85560636 * lower287 + 85560636 * lower291
      + 377009052 * lower296 + 245344188 * lower297
      + 113679324 * lower298 + 47241594 * lower299
      + 229596990 * lower301 + 97932126 * lower302
      + 82184928 * lower303 + 171121272 * lower306
      + 85560636 * lower307 + 85560636 * lower311
      + 65662137 * lower319 + 99632160 * lower322
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
