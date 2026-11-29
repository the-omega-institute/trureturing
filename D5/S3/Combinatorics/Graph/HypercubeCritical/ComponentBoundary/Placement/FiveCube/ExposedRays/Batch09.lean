/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch09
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

private abbrev L062 (c : Bool) : Finset Mask := if c then {3, 5, 6, 11, 13, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_11_13_15 {K : Counts}
    (h : Admissible K L062) (hb : ProbeBounds K) : False := by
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
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r53 := edge_source h false 2 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r71 := edge_source h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r85 := edge_source h false 4 1
  have r99 := edge_source h false 5 0
  have r103 := edge_source h false 5 1
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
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
  have r158 := edge_target h false 8 1
  have r162 := edge_target h false 8 2
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r176 := edge_target h false 9 1
  have r180 := edge_target h false 9 2
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r190 := edge_target h false 10 0
  have r193 := edge_source h false 10 1
  have r198 := edge_target h false 10 2
  have r207 := edge_source h false 11 0
  have r211 := edge_source h false 11 1
  have r216 := edge_target h false 11 2
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r230 := edge_target h false 12 1
  have r233 := edge_source h false 12 2
  have r243 := edge_source h false 13 0
  have r248 := edge_target h false 13 1
  have r251 := edge_source h false 13 2
  have r262 := edge_target h false 14 0
  have r265 := edge_source h false 14 1
  have r266 := edge_target h false 14 1
  have r269 := edge_source h false 14 2
  have r270 := edge_target h false 14 2
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r284 := edge_target h false 15 1
  have r288 := edge_target h false 15 2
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
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r363 := edge_target h true 3 1
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r403 := edge_target h true 5 2
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r425 := edge_target h true 6 3
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r465 := opposite_degree h true 9
  have r482 := chosen_degree h true 10
  have r483 := opposite_degree h true 10
  have r500 := chosen_degree h true 11
  have r501 := opposite_degree h true 11
  have r508 := edge_target h true 11 1
  have r519 := chosen_degree h true 12
  have r520 := opposite_degree h true 12
  have r537 := chosen_degree h true 13
  have r538 := opposite_degree h true 13
  have r549 := edge_target h true 13 2
  have r556 := chosen_degree h true 14
  have r557 := opposite_degree h true 14
  have r574 := chosen_degree h true 15
  have r575 := opposite_degree h true 15
  have r590 := edge_target h true 15 3
  have r593 := direction_sum h
  have r598 := mixed_one_hot h 1 (by decide)
  have r599 := mixed_chosen h false 1 (by decide)
  have r600 := mixed_chosen h true 1 (by decide)
  have r601 := mixed_opposite_cap h 1 (by decide)
  have r603 := mixed_one_hot h 2 (by decide)
  have r604 := mixed_chosen h false 2 (by decide)
  have r605 := mixed_chosen h true 2 (by decide)
  have r607 := total_cap h 3
  have r611 := mixed_one_hot h 4 (by decide)
  have r612 := mixed_chosen h false 4 (by decide)
  have r613 := mixed_chosen h true 4 (by decide)
  have r614 := mixed_opposite_cap h 4 (by decide)
  have r615 := total_cap h 5
  have r618 := total_cap h 6
  have r622 := mixed_one_hot h 7 (by decide)
  have r623 := mixed_chosen h false 7 (by decide)
  have r624 := mixed_chosen h true 7 (by decide)
  have r625 := mixed_opposite_cap h 7 (by decide)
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
  have r645 := mixed_one_hot h 12 (by decide)
  have r646 := mixed_chosen h false 12 (by decide)
  have r647 := mixed_chosen h true 12 (by decide)
  have r648 := mixed_opposite_cap h 12 (by decide)
  have r649 := total_cap h 13
  have r653 := mixed_one_hot h 14 (by decide)
  have r654 := mixed_chosen h false 14 (by decide)
  have r655 := mixed_chosen h true 14 (by decide)
  have r656 := mixed_opposite_cap h 14 (by decide)
  have r657 := total_cap h 15
  have r662 := exposure_link false 0 1 (pure := L062) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L062) (K := K) (by decide) (by decide)
  have r664 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r666 := exposure_link true 3 0 (pure := L062) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L062) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 2 (pure := L062) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 6 1 (pure := L062) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 11 0 (pure := L062) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 13 0 (pure := L062) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 15 0 (pure := L062) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 11), (true, 13), (true, 15)}
  have r691 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r695 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r699 := (midpoint_caps h 0 6 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r779 := edge_overlap h true 3 3
  have r787 := edge_overlap h true 5 3
  have r788 := edge_overlap h true 6 0
  have r810 := edge_overlap h true 11 2
  have r811 := edge_overlap h true 11 3
  have r817 := edge_overlap h true 13 1
  have r819 := edge_overlap h true 13 3
  have r825 := edge_overlap h true 15 1
  have r826 := edge_overlap h true 15 2
  have r831 := mixed_free_selector h true 2 (by decide)
  have r833 := mixed_free_selector h true 4 (by decide)
  have r837 := mixed_free_selector h true 8 (by decide)
  have r839 := mixed_free_selector h true 9 (by decide)
  have r841 := mixed_free_selector h true 10 (by decide)
  have r843 := mixed_free_selector h true 12 (by decide)
  have r845 := mixed_free_selector h true 14 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper275 := mix_upper (K := K) (pure := L062) 8 5 1
  have lower35 := eval_nonneg (K := K) (pure := L062) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L062) (.opposite false 5)
  have lower43 := eval_nonneg (K := K) (pure := L062) (.opposite false 11)
  have lower45 := eval_nonneg (K := K) (pure := L062) (.opposite false 13)
  have lower47 := eval_nonneg (K := K) (pure := L062) (.opposite false 15)
  have lower103 := eval_nonneg (K := K) (pure := L062) (.edge false 1 3)
  have lower105 := eval_nonneg (K := K) (pure := L062) (.edge false 2 1)
  have lower107 := eval_nonneg (K := K) (pure := L062) (.edge false 2 3)
  have lower111 := eval_nonneg (K := K) (pure := L062) (.edge false 3 3)
  have lower114 := eval_nonneg (K := K) (pure := L062) (.edge false 4 2)
  have lower115 := eval_nonneg (K := K) (pure := L062) (.edge false 4 3)
  have lower119 := eval_nonneg (K := K) (pure := L062) (.edge false 5 3)
  have lower123 := eval_nonneg (K := K) (pure := L062) (.edge false 6 3)
  have lower127 := eval_nonneg (K := K) (pure := L062) (.edge false 7 3)
  have lower128 := eval_nonneg (K := K) (pure := L062) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L062) (.edge false 8 3)
  have lower143 := eval_nonneg (K := K) (pure := L062) (.edge false 11 3)
  have lower151 := eval_nonneg (K := K) (pure := L062) (.edge false 13 3)
  have lower160 := eval_nonneg (K := K) (pure := L062) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L062) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L062) (.edge true 0 2)
  have lower164 := eval_nonneg (K := K) (pure := L062) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L062) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L062) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L062) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L062) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L062) (.edge true 2 2)
  have lower176 := eval_nonneg (K := K) (pure := L062) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L062) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L062) (.edge true 4 2)
  have lower188 := eval_nonneg (K := K) (pure := L062) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L062) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L062) (.edge true 7 2)
  have lower191 := eval_nonneg (K := K) (pure := L062) (.edge true 7 3)
  have lower192 := eval_nonneg (K := K) (pure := L062) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L062) (.edge true 8 3)
  have lower196 := eval_nonneg (K := K) (pure := L062) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L062) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L062) (.edge true 9 2)
  have lower200 := eval_nonneg (K := K) (pure := L062) (.edge true 10 0)
  have lower201 := eval_nonneg (K := K) (pure := L062) (.edge true 10 1)
  have lower202 := eval_nonneg (K := K) (pure := L062) (.edge true 10 2)
  have lower208 := eval_nonneg (K := K) (pure := L062) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L062) (.edge true 12 1)
  have lower210 := eval_nonneg (K := K) (pure := L062) (.edge true 12 2)
  have lower216 := eval_nonneg (K := K) (pure := L062) (.edge true 14 0)
  have lower219 := eval_nonneg (K := K) (pure := L062) (.edge true 14 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L062) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L062) (.mix 1 1 2)
  have lower231 := eval_nonneg (K := K) (pure := L062) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L062) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L062) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L062) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L062) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L062) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L062) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L062) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L062) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L062) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L062) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L062) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L062) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L062) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L062) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L062) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L062) (.mix 7 1 2)
  have lower261 := eval_nonneg (K := K) (pure := L062) (.mix 7 2 1)
  have lower266 := eval_nonneg (K := K) (pure := L062) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L062) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L062) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L062) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L062) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L062) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L062) (.mix 8 3 1)
  have lower274 := eval_nonneg (K := K) (pure := L062) (.mix 8 4 1)
  have lower276 := eval_nonneg (K := K) (pure := L062) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L062) (.mix 9 1 2)
  have lower280 := eval_nonneg (K := K) (pure := L062) (.mix 9 1 5)
  have lower281 := eval_nonneg (K := K) (pure := L062) (.mix 9 2 1)
  have lower286 := eval_nonneg (K := K) (pure := L062) (.mix 10 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L062) (.mix 10 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L062) (.mix 10 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L062) (.mix 10 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L062) (.mix 10 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L062) (.mix 10 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L062) (.mix 10 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L062) (.mix 10 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L062) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L062) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L062) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L062) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L062) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L062) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L062) (.mix 12 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L062) (.mix 12 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L062) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L062) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L062) (.mix 14 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L062) (.mix 14 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L062) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L062) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L062) (.mix 14 3 1)
  have lower322 := eval_nonneg (K := K) (pure := L062) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r27 r32 r36 r43 r44 r53 r63 r67 r71 r79 r80 r85 r99 r103 r107 r115 r116 r117 r121 r125 r133 r134 r136 r140 r144 r151 r152 r158 r162 r169 r170 r171 r176 r180 r183 r187 r188 r190 r193 r198 r207 r211 r216 r223 r224 r226 r230 r233 r243 r248 r251 r262 r265 r266 r269 r270 r277 r278 r279 r284 r288 r295 r296 r297 r298 r299 r300 r301 r302 r316 r320 r321 r338 r339 r356 r357 r363 r374 r375 r392 r393 r403 r410 r411 r425 r428 r429 r446 r447 r465 r482 r483 r500 r501 r508 r519 r520 r537 r538 r549 r556 r557 r574 r575 r590 r593 r598 r599 r600 r601 r603 r604 r605 r607 r611 r612 r613 r614 r615 r618 r622 r623 r624 r625 r627 r628 r629 r630 r632 r633 r634 r635 r637 r638 r639 r640 r641 r645 r646 r647 r648 r649 r653 r654 r655 r656 r657 r662 r663 r664 r666 r670 r673 r674 r679 r682 r684 r687 r691 r692 r695 r697 r699 r779 r787 r788 r810 r811 r817 r819 r825 r826 r831 r833 r837 r839 r841 r843 r845 upper3 upper5 upper6 upper11 upper13 upper15 upper16 upper275 lower35 lower37 lower43 lower45 lower47 lower103 lower105 lower107 lower111 lower114 lower115 lower119 lower123 lower127 lower128 lower131 lower143 lower151 lower160 lower161 lower162 lower164 lower165 lower166 lower168 lower169 lower170 lower176 lower177 lower178 lower188 lower189 lower190 lower191 lower192 lower195 lower196 lower197 lower198 lower200 lower201 lower202 lower208 lower209 lower210 lower216 lower219 lower224 lower226 lower227 lower231 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower261 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower274 lower276 lower277 lower280 lower281 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower322
  have hbad : (0 : ℤ) ≤ -1603715847 := by
    linear_combination
      1293328542 * (-r0) + 511470006 * (-r1)
      + 106648302 * (-r3) + 95687862 * (-r4)
      + 95687862 * (-r5) + 16896498 * r6
      + 20470050 * r7 + 20470050 * (-r8)
      + 93999399 * r10 + 222806214 * r14
      + 222806214 * r18 + 82737741 * r22
      + 33118953 * r25 + 33118953 * (-r26)
      + 119297205 * r27 + 128806815 * r32
      + 128806815 * r36 + 106648302 * (-r43)
      + 106648302 * r44 + 5936058 * r53
      + 213296604 * r63 + 62568909 * r67
      + 65644692 * r71 + 106648302 * (-r79)
      + 106648302 * r80 + 5936058 * r85
      + 213296604 * r99 + 65644692 * r103
      + 62568909 * r107 + 16896498 * (-r115)
      + 16896498 * r116 + 59708634 * r117
      + 185439666 * r121 + 185439666 * r125
      + 30043170 * r133 + 30043170 * (-r134)
      + 153587970 * r136 + 125731032 * r140
      + 125731032 * r144 + 79164189 * (-r151)
      + 79164189 * r152 + 106275477 * r158
      + 106275477 * r162 + 58026510 * r169
      + 58026510 * (-r170) + 243839001 * r171
      + 153714372 * r176 + 153714372 * r180
      + 8011059 * r183 + 89751804 * (-r187)
      + 89751804 * r188 + 16896498 * r190
      + 85100247 * r193 + 5936058 * r198
      + 196400106 * r207 + 37661352 * r211
      + 48748194 * r216 + 89751804 * (-r223)
      + 89751804 * r224 + 16896498 * r226
      + 5936058 * r230 + 85100247 * r233
      + 196400106 * r243 + 48748194 * r248
      + 37661352 * r251 + 59708634 * r262
      + 119598423 * r265 + 65841243 * r266
      + 119598423 * r269 + 65841243 * r270
      + 46939668 * r277 + 46939668 * (-r278)
      + 153587970 * r279 + 142627530 * r284
      + 142627530 * r288 + 1255438704 * (-r295)
      + 572880156 * (-r296) + 38798796 * (-r297)
      + 136941894 * r298 + 27880260 * r299
      + 27880260 * r300 + 19522068 * (-r301)
      + 38798796 * (-r302) + 52778264 * r316
      + 19276728 * (-r320) + 19522068 * (-r321)
      + 72371682 * (-r338) + 52849614 * r339
      + 84092280 * r356 + 122891076 * (-r357)
      + 36689952 * r363 + 72371682 * (-r374)
      + 52849614 * r375 + 84092280 * r392
      + 122891076 * (-r393) + 36689952 * r403
      + 24969354 * (-r410) + 13829442 * (-r411)
      + 16598088 * r425 + 17413224 * r428
      + 56212020 * (-r429) + 24969354 * (-r446)
      + 72054992 * r447 + 245340 * (-r465)
      + 72371682 * (-r482) + 52849614 * r483
      + 84092280 * r500 + 122891076 * (-r501)
      + 55966680 * r508 + 72371682 * (-r519)
      + 52849614 * r520 + 84092280 * r537
      + 122891076 * (-r538) + 55966680 * r549
      + 24969354 * (-r556) + 22045374 * r557
      + 114896520 * r574 + 153695316 * (-r575)
      + 78206568 * r590 + 5505770214 * (-r593)
      + 13789323324 * r598 + 1313268888 * r599
      + 1313268888 * r600 + 656634444 * r601
      + 3863908818 * r603 + 790546878 * r604
      + 701721306 * r605 + 860668176 * r607
      + 9235340730 * r611 + 1302111822 * r612
      + 1213286250 * r613 + 255782472 * r614
      + 908859996 * r615 + 116513466 * r618
      + 12633589836 * r622 + 1203199032 * r623
      + 1203199032 * r624 + 601599516 * r625
      + 12423604767 * r627 + 1530821109 * r628
      + 1588000068 * r629 + 356715180 * r630
      + 14396540256 * r632 + 1371099072 * r633
      + 1371099072 * r634 + 685549536 * r635
      + 12970755513 * r637 + 1647684201 * r638
      + 1530383934 * r639 + 414331314 * r640
      + 886401840 * r641 + 12970755513 * r645
      + 1647684201 * r646 + 1530383934 * r647
      + 414331314 * r648 + 886401840 * r649
      + 13324836108 * r653 + 1532525388 * r654
      + 1437971214 * r655 + 523342122 * r656
      + 838999512 * r657 + 377414406 * r662
      + 377414406 * r663 + 37966260 * r664
      + 527031252 * r666 + 527031252 * r670
      + 263515626 * r673 + 263515626 * r674
      + 527031252 * r679 + 527031252 * r682
      + 485841144 * r684 + 527031252 * r687
      + 61608480 * r691 + 48191820 * r692
      + 13416660 * r695 + 352722834 * r697
      + 145132182 * r699 + 19276728 * r779
      + 19276728 * r787 + 218123268 * r788
      + 97483296 * r810 + 19276728 * r811
      + 97483296 * r817 + 19276728 * r819
      + 35874816 * r825 + 35874816 * r826
      + 19276728 * r831 + 19276728 * r833
      + 85884434 * r837 + 38553456 * r839
      + 19276728 * r841 + 19276728 * r843
      + 35874816 * r845 + 650953611 * upper3
      + 699145431 * upper5 + 662382504 * upper6
      + 640988160 * upper11 + 640988160 * upper13
      + 467097996 * upper15 + 278853044 * upper16
      + 28937466 * upper275 + 156268803 * lower35
      + 156268803 * lower37 + 61693434 * lower43
      + 61693434 * lower45 + 29505480 * lower47
      + 41804055 * lower103 + 31430490 * lower105
      + 33792996 * lower107 + 16896498 * lower111
      + 31430490 * lower114 + 33792996 * lower115
      + 16896498 * lower119 + 33792996 * lower123
      + 33792996 * lower127 + 30542397 * lower128
      + 116530737 * lower131 + 16896498 * lower143
      + 16896498 * lower151 + 195262758 * lower160
      + 13829442 * lower161 + 13829442 * lower162
      + 156218622 * lower164 + 170048064 * lower165
      + 170048064 * lower166 + 332204652 * lower168
      + 100251942 * lower169 + 114081384 * lower170
      + 332204652 * lower176 + 114081384 * lower177
      + 100251942 * lower178 + 133358112 * lower188
      + 133358112 * lower189 + 133358112 * lower190
      + 116760024 * lower191 + 162156588 * lower192
      + 5447286 * lower195 + 64886902 * lower196
      + 150771336 * lower197 + 150771336 * lower198
      + 332204652 * lower200 + 28196950 * lower201
      + 78206568 * lower202 + 332204652 * lower208
      + 78206568 * lower209 + 28196950 * lower210
      + 315606564 * lower216 + 19276728 * lower219
      + 189752958 * lower224 + 1313268888 * lower226
      + 656634444 * lower227 + 656634444 * lower231
      + 2371640634 * lower236 + 1669919328 * lower237
      + 968198022 * lower238 + 266476716 * lower239
      + 1581093756 * lower241 + 879372450 * lower242
      + 790546878 * lower243 + 2883205578 * lower246
      + 1925701800 * lower247 + 968198022 * lower248
      + 266476716 * lower249 + 1836876228 * lower251
      + 879372450 * lower252 + 790546878 * lower253
      + 1203199032 * lower256 + 601599516 * lower257
      + 601599516 * lower261 + 3954055890 * lower266
      + 2722771002 * lower267 + 1491486114 * lower268
      + 616916406 * lower269 + 2779949961 * lower271
      + 1548665073 * lower272 + 1605844032 * lower273
      + 788453283 * lower274 + 1371099072 * lower276
      + 685549536 * lower277 + 115660368 * lower280
      + 685549536 * lower281 + 3577717668 * lower286
      + 2461665048 * lower287 + 1345612428 * lower288
      + 643891122 * lower289 + 2344364781 * lower291
      + 1228312161 * lower292 + 1111011894 * lower293
      + 291990321 * lower294 + 3577717668 * lower296
      + 2461665048 * lower297 + 1345612428 * lower298
      + 643891122 * lower299 + 2344364781 * lower301
      + 1228312161 * lower302 + 1111011894 * lower303
      + 291990321 * lower304 + 2504207676 * lower306
      + 1589578584 * lower307 + 674949492 * lower308
      + 283662522 * lower309 + 1495024410 * lower311
      + 580395318 * lower312 + 485841144 * lower313
      + 41190108 * lower322
  omega

private abbrev L063 (c : Bool) : Finset Mask := if c then {3, 5, 6, 7, 9, 11} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_7_9_11 {K : Counts}
    (h : Admissible K L063) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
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
  have r57 := edge_source h false 2 3
  have r58 := edge_target h false 2 3
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r76 := edge_target h false 3 3
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r93 := edge_source h false 4 3
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r111 := edge_source h false 5 3
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r129 := edge_source h false 6 3
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r147 := edge_source h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r212 := edge_target h false 11 1
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r265 := edge_source h false 14 1
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r280 := edge_target h false 15 0
  have r283 := edge_source h false 15 1
  have r284 := edge_target h false 15 1
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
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
  have r376 := opposite_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r396 := edge_target h true 5 0
  have r408 := edge_target h true 5 3
  have r412 := opposite_degree h true 6
  have r418 := edge_target h true 6 1
  have r426 := edge_target h true 6 3
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r445 := edge_target h true 7 3
  have r448 := chosen_degree h true 8
  have r449 := opposite_degree h true 8
  have r466 := chosen_degree h true 9
  have r467 := opposite_degree h true 9
  have r469 := edge_target h true 9 0
  have r477 := edge_target h true 9 2
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r506 := edge_target h true 11 0
  have r514 := edge_target h true 11 2
  have r521 := chosen_degree h true 12
  have r522 := opposite_degree h true 12
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r557 := chosen_degree h true 14
  have r558 := opposite_degree h true 14
  have r564 := edge_target h true 14 1
  have r575 := chosen_degree h true 15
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
  have r618 := total_cap h 6
  have r621 := total_cap h 7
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
  have r641 := mixed_one_hot h 12 (by decide)
  have r642 := mixed_chosen h false 12 (by decide)
  have r643 := mixed_chosen h true 12 (by decide)
  have r644 := mixed_opposite_cap h 12 (by decide)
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
  have r660 := exposure_link false 0 3 (pure := L063) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 1 (pure := L063) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L063) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L063) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 3 (pure := L063) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 1 (pure := L063) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 6 3 (pure := L063) (K := K) (by decide) (by decide)
  have r676 := exposure_link true 7 3 (pure := L063) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 9 0 (pure := L063) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 11 0 (pure := L063) (K := K) (by decide) (by decide)
  have r685 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 7), (true, 9), (true, 11)}
  have r690 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r693 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r695 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r700 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r790 := edge_overlap h true 6 0
  have r796 := edge_overlap h true 7 2
  have r803 := edge_overlap h true 9 1
  have r811 := edge_overlap h true 11 1
  have r813 := edge_overlap h true 11 3
  have r833 := mixed_free_selector h true 2 (by decide)
  have r835 := mixed_free_selector h true 4 (by decide)
  have r839 := mixed_free_selector h true 10 (by decide)
  have r841 := mixed_free_selector h true 12 (by decide)
  have r843 := mixed_free_selector h true 13 (by decide)
  have r845 := mixed_free_selector h true 14 (by decide)
  have r847 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper26 := chosen_upper_mixed h true 10 (by decide)
  have upper270 := mix_upper (K := K) (pure := L063) 10 1 5
  have upper300 := mix_upper (K := K) (pure := L063) 14 1 5
  have lower35 := eval_nonneg (K := K) (pure := L063) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L063) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L063) (.opposite false 7)
  have lower41 := eval_nonneg (K := K) (pure := L063) (.opposite false 9)
  have lower43 := eval_nonneg (K := K) (pure := L063) (.opposite false 11)
  have lower114 := eval_nonneg (K := K) (pure := L063) (.edge false 4 2)
  have lower118 := eval_nonneg (K := K) (pure := L063) (.edge false 5 2)
  have lower128 := eval_nonneg (K := K) (pure := L063) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L063) (.edge false 8 3)
  have lower136 := eval_nonneg (K := K) (pure := L063) (.edge false 10 0)
  have lower144 := eval_nonneg (K := K) (pure := L063) (.edge false 12 0)
  have lower152 := eval_nonneg (K := K) (pure := L063) (.edge false 14 0)
  have lower160 := eval_nonneg (K := K) (pure := L063) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L063) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L063) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L063) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L063) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L063) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L063) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L063) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L063) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L063) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L063) (.edge true 2 2)
  have lower174 := eval_nonneg (K := K) (pure := L063) (.edge true 3 2)
  have lower175 := eval_nonneg (K := K) (pure := L063) (.edge true 3 3)
  have lower176 := eval_nonneg (K := K) (pure := L063) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L063) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L063) (.edge true 4 2)
  have lower181 := eval_nonneg (K := K) (pure := L063) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L063) (.edge true 6 0)
  have lower192 := eval_nonneg (K := K) (pure := L063) (.edge true 8 0)
  have lower194 := eval_nonneg (K := K) (pure := L063) (.edge true 8 2)
  have lower195 := eval_nonneg (K := K) (pure := L063) (.edge true 8 3)
  have lower200 := eval_nonneg (K := K) (pure := L063) (.edge true 10 0)
  have lower203 := eval_nonneg (K := K) (pure := L063) (.edge true 10 3)
  have lower208 := eval_nonneg (K := K) (pure := L063) (.edge true 12 0)
  have lower210 := eval_nonneg (K := K) (pure := L063) (.edge true 12 2)
  have lower211 := eval_nonneg (K := K) (pure := L063) (.edge true 12 3)
  have lower214 := eval_nonneg (K := K) (pure := L063) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L063) (.edge true 13 3)
  have lower216 := eval_nonneg (K := K) (pure := L063) (.edge true 14 0)
  have lower218 := eval_nonneg (K := K) (pure := L063) (.edge true 14 2)
  have lower219 := eval_nonneg (K := K) (pure := L063) (.edge true 14 3)
  have lower220 := eval_nonneg (K := K) (pure := L063) (.edge true 15 0)
  have lower222 := eval_nonneg (K := K) (pure := L063) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L063) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L063) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L063) (.mix 1 1 2)
  have lower231 := eval_nonneg (K := K) (pure := L063) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L063) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L063) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L063) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L063) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L063) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L063) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L063) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L063) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L063) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L063) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L063) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L063) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L063) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L063) (.mix 8 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L063) (.mix 8 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L063) (.mix 8 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L063) (.mix 8 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L063) (.mix 8 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L063) (.mix 8 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L063) (.mix 8 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L063) (.mix 10 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L063) (.mix 10 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L063) (.mix 10 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L063) (.mix 10 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L063) (.mix 10 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L063) (.mix 10 3 1)
  have lower274 := eval_nonneg (K := K) (pure := L063) (.mix 10 4 1)
  have lower276 := eval_nonneg (K := K) (pure := L063) (.mix 12 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L063) (.mix 12 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L063) (.mix 12 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L063) (.mix 12 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L063) (.mix 12 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L063) (.mix 12 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L063) (.mix 12 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L063) (.mix 12 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L063) (.mix 13 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L063) (.mix 13 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L063) (.mix 13 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L063) (.mix 13 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L063) (.mix 13 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L063) (.mix 13 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L063) (.mix 13 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L063) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L063) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L063) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L063) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L063) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L063) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L063) (.mix 14 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L063) (.mix 14 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L063) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L063) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L063) (.mix 15 1 3)
  have lower311 := eval_nonneg (K := K) (pure := L063) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L063) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L063) (.mix 15 3 1)
  have lower317 := eval_nonneg (K := K) (pure := L063) (.exposure true 3)
  have lower320 := eval_nonneg (K := K) (pure := L063) (.exposure true 7)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r6 r14 r18 r22 r25 r26 r27 r32 r36 r40 r43 r44 r57 r58 r61 r62 r63 r76 r79 r80 r93 r97 r98 r99 r111 r115 r116 r121 r129 r133 r134 r135 r136 r140 r147 r151 r152 r169 r170 r171 r183 r187 r188 r193 r205 r206 r207 r212 r220 r223 r224 r241 r242 r243 r256 r259 r260 r265 r277 r278 r279 r280 r283 r284 r292 r295 r296 r297 r298 r299 r300 r301 r302 r303 r320 r321 r338 r339 r356 r357 r360 r364 r375 r376 r393 r394 r396 r408 r412 r418 r426 r429 r430 r445 r448 r449 r466 r467 r469 r477 r484 r485 r502 r503 r506 r514 r521 r522 r539 r540 r557 r558 r564 r575 r593 r598 r599 r600 r601 r603 r604 r605 r606 r607 r611 r612 r613 r614 r615 r618 r621 r625 r626 r627 r628 r629 r633 r634 r635 r636 r637 r641 r642 r643 r644 r646 r647 r648 r649 r651 r652 r653 r654 r656 r657 r658 r659 r660 r662 r666 r669 r670 r673 r674 r676 r678 r682 r685 r690 r693 r695 r700 r790 r796 r803 r811 r813 r833 r835 r839 r841 r843 r845 r847 upper3 upper5 upper6 upper7 upper9 upper11 upper16 upper26 upper270 upper300 lower35 lower37 lower39 lower41 lower43 lower114 lower118 lower128 lower131 lower136 lower144 lower152 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower167 lower168 lower169 lower170 lower174 lower175 lower176 lower177 lower178 lower181 lower184 lower192 lower194 lower195 lower200 lower203 lower208 lower210 lower211 lower214 lower215 lower216 lower218 lower219 lower220 lower222 lower223 lower224 lower226 lower227 lower231 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower271 lower272 lower273 lower274 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower311 lower312 lower313 lower317 lower320
  have hbad : (0 : ℤ) ≤ -7642274613 := by
    linear_combination
      7403336235 * (-r0) + 3286221327 * (-r1)
      + 356097249 * (-r3) + 61875153 * (-r4)
      + 368006478 * (-r6) + 123750306 * r14
      + 123750306 * r18 + 859763262 * r22
      + 356097249 * r25 + 356097249 * (-r26)
      + 712194498 * r27 + 123750306 * r32
      + 123750306 * r36 + 658408341 * r40
      + 61875153 * (-r43) + 61875153 * r44
      + 588444192 * r57 + 147568764 * r58
      + 294222096 * r61 + 294222096 * (-r62)
      + 712194498 * r63 + 534658035 * r76
      + 123750306 * (-r79) + 123750306 * r80
      + 736012956 * r93 + 232346943 * r97
      + 232346943 * (-r98) + 712194498 * r99
      + 534658035 * r111 + 61875153 * (-r115)
      + 61875153 * r116 + 123750306 * r121
      + 736012956 * r129 + 294222096 * r133
      + 294222096 * (-r134) + 23789841 * r135
      + 688404657 * r136 + 123750306 * r140
      + 534658035 * r147 + 491756784 * (-r151)
      + 491756784 * r152 + 65695386 * r169
      + 65695386 * (-r170) + 913549419 * r171
      + 77604615 * r183 + 429881631 * (-r187)
      + 429881631 * r188 + 123750306 * r193
      + 127570539 * r205 + 127570539 * (-r206)
      + 913549419 * r207 + 123750306 * r212
      + 201354921 * r220 + 491756784 * (-r223)
      + 491756784 * r224 + 65695386 * r241
      + 65695386 * (-r242) + 913549419 * r243
      + 201354921 * r256 + 429881631 * (-r259)
      + 429881631 * r260 + 123750306 * r265
      + 127570539 * r277 + 127570539 * (-r278)
      + 815539050 * r279 + 98010369 * r280
      + 118387512 * r283 + 5362794 * r284
      + 201354921 * r292 + 7071882741 * (-r295)
      + 2906332086 * (-r296) + 294222813 * (-r297)
      + 310597854 * r298 + 66124446 * (-r299)
      + 74284902 * r300 + 151734597 * r301
      + 167593066 * (-r302) + 126629747 * (-r303)
      + 8214585 * r320 + 302437398 * (-r321)
      + 265959765 * (-r338) + 74284902 * r339
      + 777181746 * r356 + 1071404559 * (-r357)
      + 540868794 * r360 + 540868794 * r364
      + 224987703 * (-r375) + 139737 * (-r376)
      + 376722300 * r393 + 670945113 * (-r394)
      + 65984709 * r396 + 247524306 * r408
      + 294222813 * (-r412) + 65984709 * r418
      + 178270746 * r426 + 604820667 * r429
      + 899043480 * (-r430) + 453086070 * r445
      + 483818808 * (-r448) + 189595995 * r449
      + 454171995 * r466 + 748394808 * (-r467)
      + 333170136 * r469 + 402423696 * r477
      + 255720441 * (-r484) + 417694362 * r485
      + 383799690 * r502 + 678022503 * (-r503)
      + 490896198 * r506 + 309514788 * r514
      + 396129789 * (-r521) + 376722300 * r522
      + 66124446 * (-r539) + 22536603 * r540
      + 408060957 * (-r557) + 330005343 * r558
      + 34785789 * r564 + 88661049 * (-r575)
      + 30935265639 * (-r593) + 73996009353 * r598
      + 7047238986 * r599 + 7047238986 * r600
      + 3523619493 * r601 + 26039432988 * r603
      + 3385462614 * r604 + 3385462614 * r605
      + 828374538 * r606 + 4740337503 * r607
      + 56727216759 * r611 + 6730100727 * r612
      + 6173632587 * r613 + 2148471024 * r614
      + 4028917734 * r615 + 1393028889 * r618
      + 4716551946 * r621 + 73415622120 * r625
      + 8878606587 * r626 + 8523339165 * r627
      + 2670714237 * r628 + 4853045838 * r629
      + 68990938248 * r633 + 8816731434 * r634
      + 9147152409 * r635 + 2144145198 * r636
      + 4782673533 * r637 + 69776309790 * r641
      + 8878606587 * r642 + 9084718080 * r643
      + 1810950975 * r644 + 78876732042 * r646
      + 8119799496 * r647 + 8022160989 * r648
      + 3488670279 * r649 + 68380766997 * r651
      + 8816731434 * r652 + 8944567209 * r653
      + 2094586803 * r654 + 80131018284 * r656
      + 7954551180 * r657 + 7954551180 * r658
      + 3668932944 * r659 + 2116108425 * r660
      + 1421069688 * r662 + 1728713538 * r666
      + 2394719175 * r669 + 1142458938 * r670
      + 38439504 * r673 + 3498738609 * r674
      + 616685292 * r676 + 3537178113 * r678
      + 3537178113 * r682 + 3537178113 * r685
      + 132298725 * r690 + 890249691 * r693
      + 2395971636 * r695 + 698594856 * r700
      + 886910580 * r790 + 540868794 * r796
      + 157726062 * r803 + 298470672 * r811
      + 839339466 * r813 + 102547950 * r833
      + 69095373 * r835 + 456196734 * r839
      + 274815324 * r841 + 250634970 * r843
      + 216167199 * r845 + 205561764 * r847
      + 2492526942 * upper3 + 2143730823 * upper5
      + 2263752795 * upper6 + 2362565877 * upper7
      + 3344358273 * upper9 + 3151500504 * upper11
      + 1002219285 * upper16 + 60481857 * upper26
      + 3490271811 * upper270 + 3361580112 * upper300
      + 246344661 * lower35 + 487049736 * lower37
      + 346309410 * lower39 + 587579706 * lower41
      + 579082554 * lower43 + 123750306 * lower114
      + 123750306 * lower118 + 201354921 * lower128
      + 123750306 * lower131 + 201354921 * lower136
      + 201354921 * lower144 + 201354921 * lower152
      + 780628318 * lower160 + 27183718 * lower161
      + 242017705 * lower162 + 129731668 * lower163
      + 429013016 * lower164 + 997065528 * lower165
      + 737015430 * lower166 + 891914820 * lower167
      + 1647962178 * lower168 + 326465066 * lower169
      + 634467480 * lower170 + 196146636 * lower174
      + 52575354 * lower175 + 1206530670 * lower176
      + 453086070 * lower177 + 425902352 * lower178
      + 456196734 * lower181 + 322730754 * lower184
      + 1542811470 * lower192 + 181381410 * lower194
      + 762183152 * lower195 + 1244340798 * lower200
      + 333170136 * lower203 + 684191040 * lower208
      + 280818696 * lower210 + 548004123 * lower211
      + 888804156 * lower214 + 888804156 * lower215
      + 718658811 * lower216 + 64651497 * lower218
      + 854018367 * lower219 + 69253560 * lower220
      + 840968454 * lower222 + 1139439126 * lower223
      + 1919385927 * lower224 + 7047238986 * lower226
      + 3523619493 * lower227 + 3523619493 * lower231
      + 6842889690 * lower236 + 4285801614 * lower237
      + 1728713538 * lower238 + 4285801614 * lower241
      + 1728713538 * lower242 + 1728713538 * lower243
      + 11596418085 * lower246 + 7571256522 * lower247
      + 3546094959 * lower248 + 1669404420 * lower249
      + 7014788382 * lower251 + 2989626819 * lower252
      + 2433158679 * lower253 + 15952962813 * lower256
      + 10100337885 * lower257 + 4247712957 * lower258
      + 1065802266 * lower259 + 9745070463 * lower261
      + 3892445535 * lower262 + 3537178113 * lower263
      + 18864876435 * lower266 + 11861869224 * lower267
      + 4858862013 * lower268 + 12192290199 * lower271
      + 5189282988 * lower272 + 5519703963 * lower273
      + 991262925 * lower274 + 24648720498 * lower276
      + 17374953393 * lower277 + 10101186288 * lower278
      + 4638370158 * lower279 + 17581064886 * lower281
      + 10307297781 * lower282 + 10513409274 * lower283
      + 5256704637 * lower284 + 10404717372 * lower286
      + 5871226662 * lower287 + 1337735952 * lower288
      + 292915521 * lower289 + 5773588155 * lower291
      + 1240097445 * lower292 + 1142458938 * lower293
      + 19200666309 * lower296 + 12350685903 * lower297
      + 5500705497 * lower298 + 745311894 * lower299
      + 12478521678 * lower301 + 5628541272 * lower302
      + 5756377047 * lower303 + 1128819219 * lower304
      + 9187921764 * lower306 + 4902303528 * lower307
      + 616685292 * lower308 + 4902303528 * lower311
      + 616685292 * lower312 + 616685292 * lower313
      + 1808464575 * lower317 + 2920492821 * lower320
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
