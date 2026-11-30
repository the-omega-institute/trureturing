/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch05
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

private abbrev L033 (c : Bool) : Finset Mask := if c then {3, 5, 6, 7, 9, 14} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_7_9_14 {K : Counts}
    (h : Admissible K L033) (hb : ProbeBounds K) : False := by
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
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r40 := edge_target h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r171 := edge_source h false 9 0
  have r175 := edge_source h false 9 1
  have r179 := edge_source h false 9 2
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r207 := edge_source h false 11 0
  have r212 := edge_target h false 11 1
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r233 := edge_source h false 12 2
  have r243 := edge_source h false 13 0
  have r252 := edge_target h false 13 2
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r265 := edge_source h false 14 1
  have r269 := edge_source h false 14 2
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r283 := edge_source h false 15 1
  have r284 := edge_target h false 15 1
  have r287 := edge_source h false 15 2
  have r288 := edge_target h false 15 2
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r316 := edge_source h true 0 3
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r371 := edge_target h true 3 3
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r407 := edge_target h true 5 3
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r418 := edge_target h true 6 1
  have r422 := edge_target h true 6 2
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r445 := edge_target h true 7 3
  have r448 := chosen_degree h true 8
  have r449 := opposite_degree h true 8
  have r467 := opposite_degree h true 9
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r502 := chosen_degree h true 11
  have r520 := chosen_degree h true 12
  have r521 := opposite_degree h true 12
  have r538 := chosen_degree h true 13
  have r556 := chosen_degree h true 14
  have r557 := opposite_degree h true 14
  have r563 := edge_target h true 14 1
  have r567 := edge_target h true 14 2
  have r575 := opposite_degree h true 15
  have r592 := direction_sum h
  have r597 := mixed_one_hot h 1 (by decide)
  have r598 := mixed_chosen h false 1 (by decide)
  have r599 := mixed_chosen h true 1 (by decide)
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
  have r617 := total_cap h 6
  have r620 := total_cap h 7
  have r621 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r624 := mixed_one_hot h 8 (by decide)
  have r625 := mixed_chosen h false 8 (by decide)
  have r626 := mixed_chosen h true 8 (by decide)
  have r627 := mixed_opposite_cap h 8 (by decide)
  have r628 := total_cap h 9
  have r632 := mixed_one_hot h 10 (by decide)
  have r633 := mixed_chosen h false 10 (by decide)
  have r634 := mixed_chosen h true 10 (by decide)
  have r635 := mixed_opposite_cap h 10 (by decide)
  have r637 := mixed_one_hot h 11 (by decide)
  have r638 := mixed_chosen h false 11 (by decide)
  have r639 := mixed_chosen h true 11 (by decide)
  have r640 := mixed_opposite_cap h 11 (by decide)
  have r642 := mixed_one_hot h 12 (by decide)
  have r643 := mixed_chosen h false 12 (by decide)
  have r644 := mixed_chosen h true 12 (by decide)
  have r645 := mixed_opposite_cap h 12 (by decide)
  have r647 := mixed_one_hot h 13 (by decide)
  have r648 := mixed_chosen h false 13 (by decide)
  have r649 := mixed_chosen h true 13 (by decide)
  have r650 := mixed_opposite_cap h 13 (by decide)
  have r651 := total_cap h 14
  have r655 := mixed_one_hot h 15 (by decide)
  have r656 := mixed_chosen h false 15 (by decide)
  have r657 := mixed_chosen h true 15 (by decide)
  have r658 := mixed_opposite_cap h 15 (by decide)
  have r659 := exposure_link false 0 3 (pure := L033) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 1 (pure := L033) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 2 (pure := L033) (K := K) (by decide) (by decide)
  have r664 := exposure_link true 3 1 (pure := L033) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 3 (pure := L033) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 2 (pure := L033) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L033) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 3 (pure := L033) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 6 2 (pure := L033) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 1 (pure := L033) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 7 3 (pure := L033) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 0 (pure := L033) (K := K) (by decide) (by decide)
  have r681 := exposure_cap h true 9 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r682 := exposure_link true 14 2 (pure := L033) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 14 1 (pure := L033) (K := K) (by decide) (by decide)
  have r685 := exposure_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r686 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 7), (true, 9), (true, 14)}
  have r688 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r693 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r694 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r700 := (midpoint_caps h 0 9 8 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r701 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r702 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r781 := edge_overlap h true 3 2
  have r788 := edge_overlap h true 5 1
  have r791 := edge_overlap h true 6 0
  have r794 := edge_overlap h true 6 3
  have r795 := edge_overlap h true 7 0
  have r826 := edge_overlap h true 14 3
  have r831 := mixed_free_selector h false 1 (by decide)
  have r832 := mixed_free_selector h true 1 (by decide)
  have r834 := mixed_free_selector h true 2 (by decide)
  have r836 := mixed_free_selector h true 4 (by decide)
  have r838 := mixed_free_selector h true 8 (by decide)
  have r840 := mixed_free_selector h true 10 (by decide)
  have r842 := mixed_free_selector h true 11 (by decide)
  have r844 := mixed_free_selector h true 12 (by decide)
  have r846 := mixed_free_selector h true 13 (by decide)
  have r848 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L033) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L033) (.opposite false 5)
  have lower38 := eval_nonneg (K := K) (pure := L033) (.opposite false 6)
  have lower39 := eval_nonneg (K := K) (pure := L033) (.opposite false 7)
  have lower41 := eval_nonneg (K := K) (pure := L033) (.opposite false 9)
  have lower46 := eval_nonneg (K := K) (pure := L033) (.opposite false 14)
  have lower128 := eval_nonneg (K := K) (pure := L033) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L033) (.edge false 8 3)
  have lower135 := eval_nonneg (K := K) (pure := L033) (.edge false 9 3)
  have lower160 := eval_nonneg (K := K) (pure := L033) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L033) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L033) (.edge true 0 2)
  have lower164 := eval_nonneg (K := K) (pure := L033) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L033) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L033) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L033) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L033) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L033) (.edge true 2 2)
  have lower176 := eval_nonneg (K := K) (pure := L033) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L033) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L033) (.edge true 4 2)
  have lower184 := eval_nonneg (K := K) (pure := L033) (.edge true 6 0)
  have lower192 := eval_nonneg (K := K) (pure := L033) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L033) (.edge true 8 3)
  have lower200 := eval_nonneg (K := K) (pure := L033) (.edge true 10 0)
  have lower202 := eval_nonneg (K := K) (pure := L033) (.edge true 10 2)
  have lower205 := eval_nonneg (K := K) (pure := L033) (.edge true 11 1)
  have lower206 := eval_nonneg (K := K) (pure := L033) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L033) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L033) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L033) (.edge true 12 1)
  have lower213 := eval_nonneg (K := K) (pure := L033) (.edge true 13 1)
  have lower214 := eval_nonneg (K := K) (pure := L033) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L033) (.edge true 13 3)
  have lower220 := eval_nonneg (K := K) (pure := L033) (.edge true 15 0)
  have lower223 := eval_nonneg (K := K) (pure := L033) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L033) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L033) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L033) (.mix 1 1 3)
  have lower229 := eval_nonneg (K := K) (pure := L033) (.mix 1 1 4)
  have lower231 := eval_nonneg (K := K) (pure := L033) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L033) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L033) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L033) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L033) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L033) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L033) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L033) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L033) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L033) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L033) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L033) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L033) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L033) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L033) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L033) (.mix 8 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L033) (.mix 8 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L033) (.mix 8 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L033) (.mix 8 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L033) (.mix 8 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L033) (.mix 8 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L033) (.mix 8 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L033) (.mix 10 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L033) (.mix 10 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L033) (.mix 10 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L033) (.mix 10 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L033) (.mix 10 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L033) (.mix 10 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L033) (.mix 10 3 1)
  have lower274 := eval_nonneg (K := K) (pure := L033) (.mix 10 4 1)
  have lower276 := eval_nonneg (K := K) (pure := L033) (.mix 11 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L033) (.mix 11 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L033) (.mix 11 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L033) (.mix 11 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L033) (.mix 11 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L033) (.mix 11 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L033) (.mix 11 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L033) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L033) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L033) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L033) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L033) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L033) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L033) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L033) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L033) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L033) (.mix 13 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L033) (.mix 13 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L033) (.mix 13 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L033) (.mix 13 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L033) (.mix 13 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L033) (.mix 13 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L033) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L033) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L033) (.mix 15 1 3)
  have lower311 := eval_nonneg (K := K) (pure := L033) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L033) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L033) (.mix 15 3 1)
  have lower320 := eval_nonneg (K := K) (pure := L033) (.exposure true 7)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r7 r8 r10 r14 r18 r22 r25 r26 r32 r36 r40 r43 r44 r63 r67 r79 r80 r99 r107 r115 r116 r121 r125 r133 r134 r136 r140 r144 r151 r152 r171 r175 r179 r187 r188 r193 r207 r212 r223 r224 r233 r243 r252 r259 r260 r265 r269 r277 r278 r280 r283 r284 r287 r288 r295 r296 r297 r298 r301 r302 r303 r316 r320 r321 r338 r339 r356 r357 r371 r374 r375 r392 r393 r407 r410 r411 r418 r422 r429 r430 r445 r448 r449 r467 r484 r485 r502 r520 r521 r538 r556 r557 r563 r567 r575 r592 r597 r598 r599 r602 r603 r604 r605 r606 r610 r611 r612 r613 r614 r617 r620 r621 r624 r625 r626 r627 r628 r632 r633 r634 r635 r637 r638 r639 r640 r642 r643 r644 r645 r647 r648 r649 r650 r651 r655 r656 r657 r658 r659 r661 r662 r664 r666 r668 r669 r670 r672 r673 r675 r677 r681 r682 r683 r685 r686 r688 r693 r694 r700 r701 r702 r781 r788 r791 r794 r795 r826 r831 r832 r834 r836 r838 r840 r842 r844 r846 r848 upper3 upper5 upper6 upper7 upper9 upper14 upper16 lower35 lower37 lower38 lower39 lower41 lower46 lower128 lower131 lower135 lower160 lower161 lower162 lower164 lower165 lower166 lower168 lower169 lower170 lower176 lower177 lower178 lower184 lower192 lower195 lower200 lower202 lower205 lower206 lower207 lower208 lower209 lower213 lower214 lower215 lower220 lower223 lower224 lower226 lower227 lower228 lower229 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower274 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower311 lower312 lower313 lower320
  have hbad : (0 : ℤ) ≤ -65687189 := by
    linear_combination
      92680074 * (-r0) + 24308715 * (-r1)
      + 73764 * (-r3) + 3711858 * (-r4)
      + 3711858 * (-r5) + 3638094 * r7
      + 3638094 * (-r8) + 2807406 * r10
      + 7423716 * r14 + 7423716 * r18
      + 7423716 * r22 + 3564330 * r25
      + 904452 * (-r26) + 7276188 * r32
      + 7276188 * r36 + 3564330 * r40
      + 73764 * (-r43) + 73764 * r44
      + 147528 * r63 + 2807406 * r67
      + 73764 * (-r79) + 73764 * r80
      + 147528 * r99 + 2807406 * r107
      + 3638094 * r115 + 3638094 * (-r116)
      + 7423716 * r121 + 7423716 * r125
      + 3711858 * r133 + 3711858 * (-r134)
      + 147528 * r136 + 7423716 * r140
      + 7423716 * r144 + 3785622 * (-r151)
      + 3785622 * r152 + 3859386 * r171
      + 3711858 * r175 + 3711858 * r179
      + 73764 * (-r187) + 73764 * r188
      + 7423716 * r193 + 147528 * r207
      + 3711858 * r212 + 73764 * (-r223)
      + 73764 * r224 + 7423716 * r233
      + 147528 * r243 + 3711858 * r252
      + 3638094 * r259 + 3638094 * (-r260)
      + 7423716 * r265 + 7423716 * r269
      + 3711858 * r277 + 3711858 * (-r278)
      + 147528 * r280 + 2638542 * r283
      + 4785174 * r284 + 2638542 * r287
      + 4785174 * r288 + 70888578 * (-r295)
      + 27622713 * (-r296) + 5657468 * (-r297)
      + 2415716 * r298 + 735588 * (-r301)
      + 3124040 * (-r302) + 2533428 * (-r303)
      + 27264 * r316 + 4921880 * r320
      + 735588 * (-r321) + 3884324 * (-r338)
      + 1680128 * r339 + 735588 * r356
      + 6393056 * (-r357) + 1471176 * r371
      + 3884324 * (-r374) + 1680128 * r375
      + 735588 * r392 + 6393056 * (-r393)
      + 1471176 * r407 + 7248682 * r410
      + 12906150 * (-r411) + 8928810 * r418
      + 8928810 * r422 + 6393056 * r429
      + 12050524 * (-r430) + 6782178 * r445
      + 3148736 * (-r448) + 2415716 * r449
      + 5657468 * (-r467) + 2415716 * (-r484)
      + 3148736 * r485 + 733020 * (-r502)
      + 2415716 * (-r520) + 3148736 * r521
      + 733020 * (-r538) + 2762182 * r556
      + 8419650 * (-r557) + 5910918 * r563
      + 5910918 * r567 + 346466 * (-r575)
      + 322141085 * (-r592) + 229593900 * r597
      + 46781280 * r598 + 42468780 * r599
      + 811129359 * r602 + 92901366 * r603
      + 92901366 * r604 + 31511139 * r605
      + 36236884 * r606 + 620094822 * r610
      + 77937452 * r611 + 77937452 * r612
      + 20946142 * r613 + 39319924 * r614
      + 48003973 * r617 + 38101868 * r620
      + 2339366 * r621 + 606272364 * r624
      + 91740298 * r625 + 82811488 * r626
      + 14227244 * r627 + 27419074 * r628
      + 784476375 * r632 + 100325082 * r633
      + 97307190 * r634 + 24087423 * r635
      + 779204169 * r637 + 92827602 * r638
      + 87860982 * r639 + 29093889 * r640
      + 784476375 * r642 + 100325082 * r643
      + 97307190 * r644 + 24087423 * r645
      + 779204169 * r647 + 92827602 * r648
      + 87860982 * r649 + 29093889 * r650
      + 52446283 * r651 + 823995099 * r655
      + 86821584 * r656 + 86821584 * r657
      + 35444289 * r658 + 12797226 * r659
      + 19519272 * r661 + 25685352 * r662
      + 23362026 * r664 + 34639824 * r666
      + 15439620 * r668 + 7922406 * r669
      + 34639824 * r670 + 29879088 * r672
      + 28122762 * r673 + 15933006 * r675
      + 63285810 * r677 + 880660 * r681
      + 31243032 * r682 + 31243032 * r683
      + 747369 * r685 + 58001850 * r686
      + 10564997 * r688 + 3083040 * r693
      + 7481957 * r694 + 6148321 * r700
      + 8236758 * r701 + 11027722 * r702
      + 11314936 * r781 + 11314936 * r788
      + 703179 * r791 + 435380 * r794
      + 8928810 * r795 + 9408380 * r826
      + 2659878 * r831 + 9843760 * r832
      + 3453272 * r834 + 3453272 * r836
      + 4924448 * r838 + 6390488 * r840
      + 4924448 * r842 + 6390488 * r844
      + 4924448 * r846 + 5311002 * r848
      + 38268130 * upper3 + 41351170 * upper5
      + 48609251 * upper6 + 38763900 * upper7
      + 42192016 * upper9 + 44166941 * upper14
      + 9841968 * upper16 + 7793262 * lower35
      + 7793262 * lower37 + 12633448 * lower38
      + 4996945 * lower39 + 9298356 * lower41
      + 17075758 * lower46 + 3711858 * lower128
      + 7423716 * lower131 + 904452 * lower135
      + 6275344 * lower160 + 1443912 * lower161
      + 1443912 * lower162 + 27264 * lower164
      + 1471176 * lower165 + 1471176 * lower166
      + 12693096 * lower168 + 6417752 * lower169
      + 16790474 * lower170 + 12693096 * lower176
      + 16790474 * lower177 + 6417752 * lower178
      + 6514379 * lower184 + 11221920 * lower192
      + 4946576 * lower195 + 4831432 * lower200
      + 10835366 * lower202 + 6390488 * lower205
      + 1079486 * lower206 + 6390488 * lower207
      + 4831432 * lower208 + 10835366 * lower209
      + 1079486 * lower213 + 6390488 * lower214
      + 6390488 * lower215 + 10835366 * lower220
      + 11314936 * lower223 + 36322762 * lower224
      + 140343840 * lower226 + 97875060 * lower227
      + 55406280 * lower228 + 12937500 * lower229
      + 93562560 * lower231 + 51093780 * lower232
      + 46781280 * lower233 + 152659542 * lower236
      + 91269315 * lower237 + 29879088 * lower238
      + 91269315 * lower241 + 29879088 * lower242
      + 29879088 * lower243 + 150027788 * lower246
      + 93036478 * lower247 + 36045168 * lower248
      + 93036478 * lower251 + 36045168 * lower252
      + 36045168 * lower253 + 218311918 * lower256
      + 149727674 * lower257 + 81143430 * lower258
      + 26786430 * lower259 + 140798864 * lower261
      + 72214620 * lower262 + 63285810 * lower263
      + 225532758 * lower266 + 152312991 * lower267
      + 79093224 * lower268 + 29960880 * lower269
      + 149295099 * lower271 + 76075332 * lower272
      + 73057440 * lower273 + 20907204 * lower274
      + 162107250 * lower276 + 103340157 * lower277
      + 44573064 * lower278 + 14899860 * lower279
      + 98373537 * lower281 + 39606444 * lower282
      + 34639824 * lower283 + 225532758 * lower286
      + 152312991 * lower287 + 79093224 * lower288
      + 29960880 * lower289 + 149295099 * lower291
      + 76075332 * lower292 + 73057440 * lower293
      + 20907204 * lower294 + 162107250 * lower296
      + 103340157 * lower297 + 44573064 * lower298
      + 14899860 * lower299 + 98373537 * lower301
      + 39606444 * lower302 + 34639824 * lower303
      + 118687596 * lower306 + 67310301 * lower307
      + 15933006 * lower308 + 67310301 * lower311
      + 15933006 * lower312 + 15933006 * lower313
      + 42068844 * lower320
  omega

private abbrev L041 (c : Bool) : Finset Mask := if c then {3, 5, 7, 11, 13, 14} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_11_13_14 {K : Counts}
    (h : Admissible K L041) (hb : ProbeBounds K) : False := by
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
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r46 := edge_target h false 2 0
  have r54 := edge_target h false 2 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r72 := edge_target h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r82 := edge_target h false 4 0
  have r86 := edge_target h false 4 1
  have r99 := edge_source h false 5 0
  have r104 := edge_target h false 5 1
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
  have r154 := edge_target h false 8 0
  have r158 := edge_target h false 8 1
  have r162 := edge_target h false 8 2
  have r171 := edge_source h false 9 0
  have r176 := edge_target h false 9 1
  have r180 := edge_target h false 9 2
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r190 := edge_target h false 10 0
  have r193 := edge_source h false 10 1
  have r197 := edge_source h false 10 2
  have r207 := edge_source h false 11 0
  have r211 := edge_source h false 11 1
  have r215 := edge_source h false 11 2
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r229 := edge_source h false 12 1
  have r233 := edge_source h false 12 2
  have r243 := edge_source h false 13 0
  have r247 := edge_source h false 13 1
  have r251 := edge_source h false 13 2
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r261 := edge_source h false 14 0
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
  have r298 := edge_sum h true 0
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r316 := edge_source h true 0 3
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r364 := edge_target h true 3 1
  have r375 := chosen_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r405 := edge_target h true 5 2
  have r413 := opposite_degree h true 6
  have r430 := chosen_degree h true 7
  have r431 := opposite_degree h true 7
  have r446 := edge_target h true 7 3
  have r449 := chosen_degree h true 8
  have r450 := opposite_degree h true 8
  have r467 := chosen_degree h true 9
  have r468 := opposite_degree h true 9
  have r485 := chosen_degree h true 10
  have r486 := opposite_degree h true 10
  have r503 := chosen_degree h true 11
  have r504 := opposite_degree h true 11
  have r510 := edge_target h true 11 1
  have r521 := chosen_degree h true 12
  have r522 := opposite_degree h true 12
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r550 := edge_target h true 13 2
  have r557 := chosen_degree h true 14
  have r558 := opposite_degree h true 14
  have r572 := edge_target h true 14 3
  have r576 := opposite_degree h true 15
  have r593 := direction_sum h
  have r594 := total_cap h 0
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
  have r637 := mixed_one_hot h 10 (by decide)
  have r638 := mixed_chosen h false 10 (by decide)
  have r639 := mixed_chosen h true 10 (by decide)
  have r640 := mixed_opposite_cap h 10 (by decide)
  have r641 := total_cap h 11
  have r642 := exposed_joint_cap h true 11 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r645 := mixed_one_hot h 12 (by decide)
  have r646 := mixed_chosen h false 12 (by decide)
  have r647 := mixed_chosen h true 12 (by decide)
  have r648 := mixed_opposite_cap h 12 (by decide)
  have r649 := total_cap h 13
  have r650 := exposed_joint_cap h true 13 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r652 := total_cap h 14
  have r653 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r656 := mixed_one_hot h 15 (by decide)
  have r657 := mixed_chosen h false 15 (by decide)
  have r658 := mixed_chosen h true 15 (by decide)
  have r659 := mixed_opposite_cap h 15 (by decide)
  have r662 := exposure_link false 0 1 (pure := L041) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L041) (K := K) (by decide) (by decide)
  have r664 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r666 := exposure_link true 3 0 (pure := L041) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L041) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 7 0 (pure := L041) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 11 1 (pure := L041) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 11 0 (pure := L041) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 13 2 (pure := L041) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 13 0 (pure := L041) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 14 2 (pure := L041) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 14 3 (pure := L041) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 11), (true, 13), (true, 14)}
  have r691 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r693 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r789 := edge_overlap h true 7 1
  have r790 := edge_overlap h true 7 2
  have r806 := edge_overlap h true 11 2
  have r807 := edge_overlap h true 11 3
  have r813 := edge_overlap h true 13 1
  have r815 := edge_overlap h true 13 3
  have r816 := edge_overlap h true 14 0
  have r831 := mixed_free_selector h true 6 (by decide)
  have r833 := mixed_free_selector h true 8 (by decide)
  have r835 := mixed_free_selector h true 9 (by decide)
  have r837 := mixed_free_selector h true 10 (by decide)
  have r839 := mixed_free_selector h true 12 (by decide)
  have r841 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L041) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L041) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L041) (.opposite false 7)
  have lower43 := eval_nonneg (K := K) (pure := L041) (.opposite false 11)
  have lower45 := eval_nonneg (K := K) (pure := L041) (.opposite false 13)
  have lower105 := eval_nonneg (K := K) (pure := L041) (.edge false 2 1)
  have lower114 := eval_nonneg (K := K) (pure := L041) (.edge false 4 2)
  have lower131 := eval_nonneg (K := K) (pure := L041) (.edge false 8 3)
  have lower160 := eval_nonneg (K := K) (pure := L041) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L041) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L041) (.edge true 0 2)
  have lower164 := eval_nonneg (K := K) (pure := L041) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L041) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L041) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L041) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L041) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L041) (.edge true 2 2)
  have lower174 := eval_nonneg (K := K) (pure := L041) (.edge true 3 2)
  have lower176 := eval_nonneg (K := K) (pure := L041) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L041) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L041) (.edge true 4 2)
  have lower181 := eval_nonneg (K := K) (pure := L041) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L041) (.edge true 6 0)
  have lower192 := eval_nonneg (K := K) (pure := L041) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L041) (.edge true 8 3)
  have lower196 := eval_nonneg (K := K) (pure := L041) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L041) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L041) (.edge true 9 2)
  have lower200 := eval_nonneg (K := K) (pure := L041) (.edge true 10 0)
  have lower201 := eval_nonneg (K := K) (pure := L041) (.edge true 10 1)
  have lower202 := eval_nonneg (K := K) (pure := L041) (.edge true 10 2)
  have lower208 := eval_nonneg (K := K) (pure := L041) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L041) (.edge true 12 1)
  have lower210 := eval_nonneg (K := K) (pure := L041) (.edge true 12 2)
  have lower220 := eval_nonneg (K := K) (pure := L041) (.edge true 15 0)
  have lower221 := eval_nonneg (K := K) (pure := L041) (.edge true 15 1)
  have lower222 := eval_nonneg (K := K) (pure := L041) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L041) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L041) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L041) (.mix 1 1 2)
  have lower231 := eval_nonneg (K := K) (pure := L041) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L041) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L041) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L041) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L041) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L041) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L041) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L041) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L041) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L041) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L041) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L041) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L041) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L041) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L041) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L041) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L041) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L041) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L041) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L041) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L041) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L041) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L041) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L041) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L041) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L041) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L041) (.mix 8 3 1)
  have lower274 := eval_nonneg (K := K) (pure := L041) (.mix 8 4 1)
  have lower276 := eval_nonneg (K := K) (pure := L041) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L041) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L041) (.mix 9 1 3)
  have lower281 := eval_nonneg (K := K) (pure := L041) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L041) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L041) (.mix 9 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L041) (.mix 10 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L041) (.mix 10 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L041) (.mix 10 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L041) (.mix 10 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L041) (.mix 10 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L041) (.mix 10 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L041) (.mix 10 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L041) (.mix 10 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L041) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L041) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L041) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L041) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L041) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L041) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L041) (.mix 12 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L041) (.mix 12 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L041) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L041) (.mix 15 1 2)
  have lower310 := eval_nonneg (K := K) (pure := L041) (.mix 15 1 5)
  have lower311 := eval_nonneg (K := K) (pure := L041) (.mix 15 2 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r7 r8 r10 r14 r18 r22 r27 r32 r36 r43 r44 r46 r54 r63 r67 r72 r79 r80 r82 r86 r99 r104 r107 r115 r116 r118 r121 r125 r133 r134 r135 r140 r144 r151 r152 r154 r158 r162 r171 r176 r180 r187 r188 r190 r193 r197 r207 r211 r215 r223 r224 r226 r229 r233 r243 r247 r251 r259 r260 r261 r265 r269 r277 r278 r280 r284 r288 r295 r296 r297 r298 r301 r302 r303 r316 r320 r321 r338 r356 r357 r364 r375 r393 r394 r405 r413 r430 r431 r446 r449 r450 r467 r468 r485 r486 r503 r504 r510 r521 r522 r539 r540 r550 r557 r558 r572 r576 r593 r594 r598 r599 r600 r601 r603 r604 r605 r606 r607 r611 r612 r613 r614 r615 r619 r620 r621 r622 r623 r627 r628 r629 r630 r632 r633 r634 r635 r637 r638 r639 r640 r641 r642 r645 r646 r647 r648 r649 r650 r652 r653 r656 r657 r658 r659 r662 r663 r664 r666 r669 r671 r674 r675 r678 r679 r682 r684 r687 r691 r692 r693 r789 r790 r806 r807 r813 r815 r816 r831 r833 r835 r837 r839 r841 upper3 upper5 upper7 upper11 upper13 upper14 upper16 lower35 lower37 lower39 lower43 lower45 lower105 lower114 lower131 lower160 lower161 lower162 lower164 lower165 lower166 lower168 lower169 lower170 lower174 lower176 lower177 lower178 lower181 lower184 lower192 lower195 lower196 lower197 lower198 lower200 lower201 lower202 lower208 lower209 lower210 lower220 lower221 lower222 lower223 lower224 lower226 lower227 lower231 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower274 lower276 lower277 lower278 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower310 lower311
  have hbad : (0 : ℤ) ≤ -30659447 := by
    linear_combination
      113899889 * (-r0) + 46770283 * (-r1)
      + 10701210 * (-r3) + 3051228 * (-r4)
      + 3051228 * (-r5) + 5685885 * r7
      + 5685885 * (-r8) + 16387095 * r10
      + 10068714 * r14 + 10068714 * r18
      + 7399542 * r22 + 5015325 * r27
      + 3051228 * r32 + 3051228 * r36
      + 1331601 * (-r43) + 1331601 * r44
      + 9369609 * r46 + 1733676 * r54
      + 12032811 * r63 + 3051228 * r67
      + 789081 * r72 + 1331601 * (-r79)
      + 1331601 * r80 + 9369609 * r82
      + 1733676 * r86 + 12032811 * r99
      + 789081 * r104 + 3051228 * r107
      + 14049 * (-r115) + 14049 * r116
      + 8425014 * r118 + 4368780 * r121
      + 4368780 * r125 + 2262147 * r133
      + 2262147 * (-r134) + 12977406 * r135
      + 5313375 * r140 + 5313375 * r144
      + 1713657 * (-r151) + 1713657 * r152
      + 8987553 * r154 + 2669172 * r158
      + 2669172 * r162 + 12414867 * r171
      + 3051228 * r176 + 3051228 * r180
      + 1331601 * (-r187) + 1331601 * r188
      + 9369609 * r190 + 3433284 * r193
      + 1733676 * r197 + 12032811 * r207
      + 3051228 * r211 + 789081 * r215
      + 1331601 * (-r223) + 1331601 * r224
      + 9369609 * r226 + 1733676 * r229
      + 3433284 * r233 + 12032811 * r243
      + 789081 * r247 + 3051228 * r251
      + 14049 * (-r259) + 14049 * r260
      + 8425014 * r261 + 4368780 * r265
      + 4368780 * r269 + 2262147 * r277
      + 2262147 * (-r278) + 12977406 * r280
      + 5313375 * r284 + 5313375 * r288
      + 103633802 * (-r295) + 52844194 * (-r296)
      + 4753630 * (-r297) + 5326679 * r298
      + 2287116 * (-r301) + 1092382 * (-r302)
      + 3661248 * (-r303) + 2466514 * r316
      + 5093804 * (-r320) + 340174 * r321
      + 4753630 * (-r338) + 5326679 * r356
      + 10080309 * (-r357) + 5666853 * r364
      + 4753630 * (-r375) + 5326679 * r393
      + 10080309 * (-r394) + 5666853 * r405
      + 1234654 * r413 + 4092025 * r430
      + 8845655 * (-r431) + 2785393 * r446
      + 2466514 * (-r449) + 1271780 * r450
      + 2627290 * (-r467) + 2806688 * r468
      + 2287116 * (-r485) + 2466514 * r486
      + 2860165 * r503 + 7613795 * (-r504)
      + 5666853 * r510 + 2287116 * (-r521)
      + 2466514 * r522 + 2860165 * r539
      + 7613795 * (-r540) + 5666853 * r550
      + 2466514 * (-r557) + 2287116 * (-r558)
      + 1055256 * r572 + 3593748 * (-r576)
      + 490162575 * (-r593) + 36547797 * r594
      + 1001015862 * r598 + 95334844 * r599
      + 95334844 * r600 + 47667422 * r601
      + 845470518 * r603 + 86914780 * r604
      + 86914780 * r605 + 37354238 * r606
      + 56673853 * r607 + 1170759594 * r611
      + 117894692 * r612 + 117894692 * r613
      + 52844194 * r614 + 60373624 * r615
      + 1164467406 * r619 + 122679596 * r620
      + 121598654 * r621 + 50195488 * r622
      + 79381159 * r623 + 1158174018 * r627
      + 119040860 * r628 + 121710032 * r629
      + 49028854 * r630 + 1244909976 * r632
      + 126314756 * r633 + 126314756 * r634
      + 55757836 * r635 + 1143735606 * r637
      + 123061652 * r638 + 125294234 * r639
      + 45444652 * r640 + 61984462 * r641
      + 13701117 * r642 + 1143735606 * r645
      + 123061652 * r646 + 125294234 * r647
      + 45444652 * r648 + 61984462 * r649
      + 13701117 * r650 + 19764681 * r652
      + 39940861 * r653 + 1124691204 * r656
      + 107113448 * r657 + 107113448 * r658
      + 53556724 * r659 + 12206304 * r662
      + 12206304 * r663 + 2034384 * r664
      + 12206304 * r666 + 12206304 * r669
      + 12206304 * r671 + 8461536 * r674
      + 3744768 * r675 + 6337548 * r678
      + 5868756 * r679 + 2123988 * r682
      + 10082316 * r684 + 12206304 * r687
      + 15489956 * r691 + 3699771 * r692
      + 11790185 * r693 + 5988284 * r789
      + 5988284 * r790 + 733583 * r806
      + 4933028 * r807 + 733583 * r813
      + 4933028 * r815 + 11386941 * r816
      + 5988284 * r831 + 3558896 * r833
      + 4933028 * r835 + 4933028 * r837
      + 4933028 * r839 + 1159882 * r841
      + 41330163 * upper3 + 45029934 * upper5
      + 40709695 * upper7 + 40386313 * upper11
      + 40386313 * upper13 + 31458207 * upper14
      + 18269383 * upper16 + 7659314 * lower35
      + 7659314 * lower37 + 15821259 * lower39
      + 11181084 * lower43 + 11181084 * lower45
      + 3966258 * lower105 + 3966258 * lower114
      + 7399542 * lower131 + 6078887 * lower160
      + 1092382 * lower161 + 1092382 * lower162
      + 14081731 * lower164 + 15174113 * lower165
      + 15174113 * lower166 + 20160618 * lower168
      + 8414878 * lower169 + 3518976 * lower170
      + 3518976 * lower174 + 20160618 * lower176
      + 3518976 * lower177 + 8414878 * lower178
      + 3518976 * lower181 + 14172334 * lower184
      + 4986505 * lower192 + 3840646 * lower195
      + 6682189 * lower196 + 10241085 * lower197
      + 10241085 * lower198 + 15227590 * lower200
      + 1015336 * lower201 + 4574232 * lower202
      + 15227590 * lower208 + 4574232 * lower209
      + 1015336 * lower210 + 7613795 * lower220
      + 7613795 * lower221 + 7613795 * lower222
      + 6558539 * lower223 + 8651607 * lower224
      + 95334844 * lower226 + 47667422 * lower227
      + 47667422 * lower231 + 111327388 * lower236
      + 61766846 * lower237 + 12206304 * lower238
      + 61766846 * lower241 + 12206304 * lower242
      + 12206304 * lower243 + 142307300 * lower246
      + 77256802 * lower247 + 12206304 * lower248
      + 77256802 * lower251 + 12206304 * lower252
      + 12206304 * lower253 + 167256836 * lower256
      + 95853670 * lower257 + 24450504 * lower258
      + 3242826 * lower259 + 94772728 * lower261
      + 23369562 * lower262 + 22288620 * lower263
      + 181990316 * lower266 + 109309138 * lower267
      + 36627960 * lower268 + 12975636 * lower269
      + 111978310 * lower271 + 39297132 * lower272
      + 41966304 * lower273 + 20983152 * lower274
      + 155912924 * lower276 + 85356004 * lower277
      + 14799084 * lower278 + 85356004 * lower281
      + 14799084 * lower282 + 14799084 * lower283
      + 213709940 * lower286 + 133860358 * lower287
      + 54010776 * lower288 + 19605846 * lower289
      + 136092940 * lower291 + 56243358 * lower292
      + 58475940 * lower293 + 26303592 * lower294
      + 213709940 * lower296 + 133860358 * lower297
      + 54010776 * lower298 + 19605846 * lower299
      + 136092940 * lower301 + 56243358 * lower302
      + 58475940 * lower303 + 26303592 * lower304
      + 107113448 * lower306 + 53556724 * lower307
      + 3479646 * lower310 + 53556724 * lower311
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
