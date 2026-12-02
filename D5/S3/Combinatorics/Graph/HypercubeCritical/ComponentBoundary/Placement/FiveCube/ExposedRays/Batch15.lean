/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch15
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

private abbrev L102 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 14, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_14_15 {K : Counts}
    (h : Admissible K L102) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
  have r6 := edge_sum h false 3
  have r10 := edge_target h false 0 0
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r22 := edge_target h false 0 3
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r39 := edge_source h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r58 := edge_target h false 2 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r75 := edge_source h false 3 3
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r94 := edge_target h false 4 3
  have r97 := chosen_degree h false 5
  have r99 := edge_source h false 5 0
  have r104 := edge_target h false 5 1
  have r111 := edge_source h false 5 3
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
  have r170 := opposite_degree h false 9
  have r193 := edge_source h false 10 1
  have r198 := edge_target h false 10 2
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r211 := edge_source h false 11 1
  have r216 := edge_target h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r230 := edge_target h false 12 1
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r248 := edge_target h false 13 1
  have r251 := edge_source h false 13 2
  have r256 := edge_target h false 13 3
  have r265 := edge_source h false 14 1
  have r270 := edge_target h false 14 2
  have r273 := edge_source h false 14 3
  have r283 := edge_source h false 15 1
  have r287 := edge_source h false 15 2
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
  have r312 := edge_source h true 0 2
  have r320 := chosen_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r359 := edge_target h true 3 0
  have r363 := edge_target h true 3 1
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
  have r432 := edge_target h true 7 0
  have r447 := chosen_degree h true 8
  have r448 := opposite_degree h true 8
  have r466 := opposite_degree h true 9
  have r483 := chosen_degree h true 10
  have r484 := opposite_degree h true 10
  have r490 := edge_target h true 10 1
  have r501 := chosen_degree h true 11
  have r502 := opposite_degree h true 11
  have r519 := chosen_degree h true 12
  have r520 := opposite_degree h true 12
  have r537 := chosen_degree h true 13
  have r538 := opposite_degree h true 13
  have r548 := edge_target h true 13 2
  have r555 := chosen_degree h true 14
  have r556 := opposite_degree h true 14
  have r563 := edge_target h true 14 1
  have r571 := edge_target h true 14 3
  have r574 := chosen_degree h true 15
  have r575 := opposite_degree h true 15
  have r582 := edge_target h true 15 1
  have r586 := edge_target h true 15 2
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
  have r624 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r627 := mixed_one_hot h 8 (by decide)
  have r628 := mixed_chosen h false 8 (by decide)
  have r629 := mixed_chosen h true 8 (by decide)
  have r630 := mixed_opposite_cap h 8 (by decide)
  have r632 := mixed_one_hot h 9 (by decide)
  have r633 := mixed_chosen h false 9 (by decide)
  have r634 := mixed_chosen h true 9 (by decide)
  have r635 := mixed_opposite_cap h 9 (by decide)
  have r636 := total_cap h 10
  have r640 := mixed_one_hot h 11 (by decide)
  have r641 := mixed_chosen h false 11 (by decide)
  have r642 := mixed_chosen h true 11 (by decide)
  have r643 := mixed_opposite_cap h 11 (by decide)
  have r645 := mixed_one_hot h 12 (by decide)
  have r646 := mixed_chosen h false 12 (by decide)
  have r647 := mixed_chosen h true 12 (by decide)
  have r648 := mixed_opposite_cap h 12 (by decide)
  have r650 := mixed_one_hot h 13 (by decide)
  have r651 := mixed_chosen h false 13 (by decide)
  have r652 := mixed_chosen h true 13 (by decide)
  have r653 := mixed_opposite_cap h 13 (by decide)
  have r654 := total_cap h 14
  have r655 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r657 := total_cap h 15
  have r660 := exposure_link false 0 3 (pure := L102) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 1 (pure := L102) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L102) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 1 (pure := L102) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L102) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L102) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 7 0 (pure := L102) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 10 1 (pure := L102) (K := K) (by decide) (by decide)
  have r676 := exposure_link true 10 3 (pure := L102) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 14 1 (pure := L102) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 15 1 (pure := L102) (K := K) (by decide) (by decide)
  have r685 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 10), (true, 14), (true, 15)}
  have r687 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r691 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r695 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r776 := edge_overlap h true 3 2
  have r783 := edge_overlap h true 5 1
  have r793 := edge_overlap h true 7 3
  have r804 := edge_overlap h true 10 2
  have r818 := edge_overlap h true 14 0
  have r820 := edge_overlap h true 14 2
  have r822 := edge_overlap h true 15 0
  have r825 := edge_overlap h true 15 3
  have r827 := mixed_free_selector h true 1 (by decide)
  have r829 := mixed_free_selector h true 2 (by decide)
  have r831 := mixed_free_selector h true 4 (by decide)
  have r833 := mixed_free_selector h true 6 (by decide)
  have r835 := mixed_free_selector h true 8 (by decide)
  have r837 := mixed_free_selector h true 9 (by decide)
  have r839 := mixed_free_selector h true 11 (by decide)
  have r841 := mixed_free_selector h true 12 (by decide)
  have r843 := mixed_free_selector h true 13 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper285 := mix_upper (K := K) (pure := L102) 9 5 1
  have lower35 := eval_nonneg (K := K) (pure := L102) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L102) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L102) (.opposite false 7)
  have lower42 := eval_nonneg (K := K) (pure := L102) (.opposite false 10)
  have lower46 := eval_nonneg (K := K) (pure := L102) (.opposite false 14)
  have lower47 := eval_nonneg (K := K) (pure := L102) (.opposite false 15)
  have lower69 := eval_nonneg (K := K) (pure := L102) (.free false 5)
  have lower100 := eval_nonneg (K := K) (pure := L102) (.edge false 1 0)
  have lower104 := eval_nonneg (K := K) (pure := L102) (.edge false 2 0)
  have lower106 := eval_nonneg (K := K) (pure := L102) (.edge false 2 2)
  have lower112 := eval_nonneg (K := K) (pure := L102) (.edge false 4 0)
  have lower113 := eval_nonneg (K := K) (pure := L102) (.edge false 4 1)
  have lower114 := eval_nonneg (K := K) (pure := L102) (.edge false 4 2)
  have lower120 := eval_nonneg (K := K) (pure := L102) (.edge false 6 0)
  have lower129 := eval_nonneg (K := K) (pure := L102) (.edge false 8 1)
  have lower131 := eval_nonneg (K := K) (pure := L102) (.edge false 8 3)
  have lower133 := eval_nonneg (K := K) (pure := L102) (.edge false 9 1)
  have lower134 := eval_nonneg (K := K) (pure := L102) (.edge false 9 2)
  have lower135 := eval_nonneg (K := K) (pure := L102) (.edge false 9 3)
  have lower136 := eval_nonneg (K := K) (pure := L102) (.edge false 10 0)
  have lower144 := eval_nonneg (K := K) (pure := L102) (.edge false 12 0)
  have lower160 := eval_nonneg (K := K) (pure := L102) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L102) (.edge true 0 1)
  have lower163 := eval_nonneg (K := K) (pure := L102) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L102) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L102) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L102) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L102) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L102) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L102) (.edge true 2 3)
  have lower176 := eval_nonneg (K := K) (pure := L102) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L102) (.edge true 4 2)
  have lower181 := eval_nonneg (K := K) (pure := L102) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L102) (.edge true 6 0)
  have lower186 := eval_nonneg (K := K) (pure := L102) (.edge true 6 2)
  have lower187 := eval_nonneg (K := K) (pure := L102) (.edge true 6 3)
  have lower193 := eval_nonneg (K := K) (pure := L102) (.edge true 8 1)
  have lower195 := eval_nonneg (K := K) (pure := L102) (.edge true 8 3)
  have lower196 := eval_nonneg (K := K) (pure := L102) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L102) (.edge true 9 1)
  have lower199 := eval_nonneg (K := K) (pure := L102) (.edge true 9 3)
  have lower204 := eval_nonneg (K := K) (pure := L102) (.edge true 11 0)
  have lower206 := eval_nonneg (K := K) (pure := L102) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L102) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L102) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L102) (.edge true 12 1)
  have lower213 := eval_nonneg (K := K) (pure := L102) (.edge true 13 1)
  have lower215 := eval_nonneg (K := K) (pure := L102) (.edge true 13 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L102) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L102) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L102) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L102) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L102) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L102) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L102) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L102) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L102) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L102) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L102) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L102) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L102) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L102) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L102) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L102) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L102) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L102) (.mix 4 3 1)
  have lower254 := eval_nonneg (K := K) (pure := L102) (.mix 4 4 1)
  have lower256 := eval_nonneg (K := K) (pure := L102) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L102) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L102) (.mix 6 1 3)
  have lower260 := eval_nonneg (K := K) (pure := L102) (.mix 6 1 5)
  have lower261 := eval_nonneg (K := K) (pure := L102) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L102) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L102) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L102) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L102) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L102) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L102) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L102) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L102) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L102) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L102) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L102) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L102) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L102) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L102) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L102) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L102) (.mix 9 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L102) (.mix 9 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L102) (.mix 11 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L102) (.mix 11 1 2)
  have lower290 := eval_nonneg (K := K) (pure := L102) (.mix 11 1 5)
  have lower291 := eval_nonneg (K := K) (pure := L102) (.mix 11 2 1)
  have lower296 := eval_nonneg (K := K) (pure := L102) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L102) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L102) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L102) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L102) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L102) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L102) (.mix 12 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L102) (.mix 12 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L102) (.mix 13 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L102) (.mix 13 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L102) (.mix 13 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L102) (.mix 13 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L102) (.mix 13 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L102) (.mix 13 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L102) (.mix 13 3 1)
  have lower319 := eval_nonneg (K := K) (pure := L102) (.exposure true 7)
  have lower322 := eval_nonneg (K := K) (pure := L102) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r4 r5 r6 r10 r14 r18 r22 r25 r26 r32 r36 r39 r43 r44 r58 r63 r67 r75 r79 r80 r94 r97 r99 r104 r111 r115 r116 r121 r125 r130 r133 r134 r135 r140 r144 r148 r151 r152 r169 r170 r193 r198 r201 r205 r206 r208 r211 r216 r220 r223 r224 r230 r233 r237 r241 r242 r243 r248 r251 r256 r265 r270 r273 r283 r287 r292 r295 r296 r297 r298 r299 r300 r301 r302 r303 r312 r320 r338 r339 r356 r357 r359 r363 r374 r375 r392 r393 r395 r403 r410 r411 r428 r429 r432 r447 r448 r466 r483 r484 r490 r501 r502 r519 r520 r537 r538 r548 r555 r556 r563 r571 r574 r575 r582 r586 r593 r598 r599 r600 r601 r603 r604 r605 r606 r607 r611 r612 r613 r614 r615 r619 r620 r621 r622 r623 r624 r627 r628 r629 r630 r632 r633 r634 r635 r636 r640 r641 r642 r643 r645 r646 r647 r648 r650 r651 r652 r653 r654 r655 r657 r660 r662 r663 r665 r666 r670 r673 r675 r676 r679 r683 r685 r687 r691 r695 r776 r783 r793 r804 r818 r820 r822 r825 r827 r829 r831 r833 r835 r837 r839 r841 r843 upper3 upper5 upper7 upper10 upper14 upper15 upper16 upper285 lower35 lower37 lower39 lower42 lower46 lower47 lower69 lower100 lower104 lower106 lower112 lower113 lower114 lower120 lower129 lower131 lower133 lower134 lower135 lower136 lower144 lower160 lower161 lower163 lower164 lower165 lower166 lower168 lower169 lower171 lower176 lower178 lower181 lower184 lower186 lower187 lower193 lower195 lower196 lower197 lower199 lower204 lower206 lower207 lower208 lower209 lower213 lower215 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower254 lower256 lower257 lower258 lower260 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower290 lower291 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower319 lower322
  have hbad : (0 : ℤ) ≤ -92318242 := by
    linear_combination
      142967284 * (-r0) + 71483642 * (-r1)
      + 5567166 * (-r4) + 1968516 * (-r5)
      + 6830238 * (-r6) + 39543 * r10
      + 11134332 * r14 + 9598215 * r18
      + 13931328 * r22 + 39543 * (-r25)
      + 39543 * r26 + 5527623 * r32
      + 1928973 * r36 + 13891785 * r39
      + 5567166 * (-r43) + 5567166 * r44
      + 1263072 * r58 + 5567166 * r63
      + 5606709 * r67 + 5246706 * r75
      + 7629699 * (-r79) + 7629699 * r80
      + 4333113 * r94 + 2008059 * (-r97)
      + 5621640 * r99 + 1590591 * r104
      + 4516169 * r111 + 1154673 * r115
      + 1154673 * (-r116) + 14351538 * r121
      + 8690355 * r125 + 7984911 * r130
      + 1968516 * r133 + 1968516 * (-r134)
      + 813843 * r135 + 7535682 * r140
      + 3937032 * r144 + 8798754 * r148
      + 7101090 * (-r151) + 7101090 * r152
      + 7101090 * (-r169) + 7101090 * r170
      + 12668256 * r193 + 1968516 * r198
      + 12397404 * r201 + 1583532 * r205
      + 1583532 * (-r206) + 1583532 * r208
      + 14251788 * r211 + 3552048 * r216
      + 8413770 * r220 + 5132574 * (-r223)
      + 5132574 * r224 + 434592 * r230
      + 3937032 * r233 + 9327363 * r237
      + 306010 * r241 + 306010 * (-r242)
      + 5438584 * r243 + 5873176 * r248
      + 9375616 * r251 + 7136248 * r256
      + 10699740 * r265 + 1968516 * r270
      + 5675565 * r273 + 5261156 * r283
      + 384984 * r287 + 4861722 * r292
      + 136878724 * (-r295) + 63807356 * (-r296)
      + 6699658 * (-r297) + 947394 * r298
      + 1051970 * r299 + 225552 * (-r300)
      + 3347496 * r301 + 4140896 * (-r302)
      + 2558762 * (-r303) + 204781 * r312
      + 1976796 * (-r320) + 2081372 * (-r338)
      + 897028 * r339 + 4850570 * r356
      + 11550228 * (-r357) + 4800204 * r359
      + 3798600 * r363 + 803850 * (-r374)
      + 4120125 * r375 + 3573048 * r392
      + 10272706 * (-r393) + 6745779 * r395
      + 3798600 * r403 + 3068155 * (-r410)
      + 1855820 * r411 + 11324676 * r428
      + 18024334 * (-r429) + 12233102 * r432
      + 4376898 * (-r447) + 547077 * r448
      + 5324292 * r466 + 2450468 * r483
      + 9150126 * (-r484) + 1945575 * r490
      + 4272322 * (-r501) + 1503074 * (-r502)
      + 772629 * (-r519) + 4151346 * r520
      + 3203952 * (-r537) + 225552 * (-r538)
      + 2345892 * r548 + 5966339 * r555
      + 12665997 * (-r556) + 9065715 * r563
      + 4474663 * r571 + 9195182 * r574
      + 15894840 * (-r575) + 7917660 * r582
      + 7917660 * r586 + 630435222 * (-r593)
      + 725176848 * r598 + 76486102 * r599
      + 76486102 * r600 + 31158758 * r601
      + 1523425146 * r603 + 159668782 * r604
      + 159668782 * r605 + 65916476 * r606
      + 87537278 * r607 + 1483329033 * r611
      + 165856381 * r612 + 169338073 * r613
      + 58192760 * r614 + 65300438 * r615
      + 1637150061 * r619 + 162545158 * r620
      + 162545158 * r621 + 74947661 * r622
      + 86105820 * r623 + 4440608 * r624
      + 864935121 * r627 + 101794866 * r628
      + 96143241 * r629 + 32873856 * r630
      + 1444574922 * r632 + 164270554 * r633
      + 172950574 * r634 + 50180372 * r635
      + 57061655 * r636 + 1600918998 * r640
      + 152468476 * r641 + 152468476 * r642
      + 76234238 * r643 + 1532324253 * r645
      + 171629401 * r646 + 169431736 * r647
      + 60419033 * r648 + 1580173250 * r650
      + 156863454 * r651 + 156301042 * r652
      + 72401672 * r653 + 69648745 * r654
      + 17748416 * r655 + 92698321 * r657
      + 4831143 * r660 + 11289888 * r662
      + 22904754 * r663 + 14168586 * r665
      + 24857199 * r666 + 39025785 * r670
      + 12649836 * r673 + 36047154 * r675
      + 2978631 * r676 + 39025785 * r679
      + 12060110 * r683 + 39025785 * r685
      + 10920762 * r687 + 29325036 * r691
      + 31237844 * r695 + 12948212 * r776
      + 2209070 * r783 + 7917660 * r793
      + 9989977 * r804 + 10875895 * r818
      + 2958235 * r820 + 4418209 * r822
      + 12176648 * r825 + 4722862 * r827
      + 5515314 * r829 + 10015933 * r831
      + 5487323 * r833 + 2869837 * r835
      + 12023950 * r837 + 924262 * r839
      + 10078375 * r841 + 3270154 * r843
      + 50009063 * upper3 + 35178760 * upper5
      + 42888543 * upper7 + 48495601 * upper10
      + 54197012 * upper14 + 55915103 * upper15
      + 6538909 * upper16 + 1351770 * upper285
      + 9095973 * lower35 + 6540929 * lower37
      + 6704925 * lower39 + 12000737 * lower42
      + 5525500 * lower46 + 2990701 * lower47
      + 2008059 * lower69 + 39543 * lower100
      + 5567166 * lower104 + 4753323 * lower106
      + 7629699 * lower112 + 3217206 * lower113
      + 5661183 * lower114 + 813843 * lower120
      + 1533924 * lower129 + 270852 * lower131
      + 3117456 * lower133 + 5438584 * lower134
      + 231309 * lower135 + 1583532 * lower136
      + 5438584 * lower144 + 5088290 * lower160
      + 4295838 * lower161 + 6941315 * lower163
      + 5482952 * lower164 + 14578994 * lower165
      + 12023950 * lower166 + 14578994 * lower168
      + 5692104 * lower169 + 14578994 * lower171
      + 12023950 * lower176 + 3137060 * lower178
      + 13294186 * lower181 + 22039883 * lower184
      + 1945575 * lower186 + 19081648 * lower187
      + 14578994 * lower193 + 10283156 * lower195
      + 400317 * lower196 + 2555044 * lower197
      + 3347496 * lower199 + 14369842 * lower204
      + 19941610 * lower206 + 19170046 * lower207
      + 1945575 * lower208 + 14490596 * lower209
      + 20150762 * lower213 + 16824154 * lower215
      + 27283476 * lower224 + 104823274 * lower226
      + 59495930 * lower227 + 14168586 * lower228
      + 59495930 * lower231 + 14168586 * lower232
      + 14168586 * lower233 + 215340442 * lower236
      + 121588136 * lower237 + 27835830 * lower238
      + 121588136 * lower241 + 27835830 * lower242
      + 27835830 * lower243 + 275243179 * lower246
      + 164097866 * lower247 + 52952553 * lower248
      + 167579558 * lower251 + 56434245 * lower252
      + 59915937 * lower253 + 10445076 * lower254
      + 187844830 * lower256 + 100247333 * lower257
      + 12649836 * lower258 + 3812133 * lower260
      + 100247333 * lower261 + 12649836 * lower262
      + 12649836 * lower263 + 173889174 * lower266
      + 110619789 * lower267 + 47350404 * lower268
      + 16954875 * lower269 + 104968164 * lower271
      + 41698779 * lower272 + 36047154 * lower273
      + 354648214 * lower276 + 231878012 * lower277
      + 109107810 * lower278 + 36517980 * lower279
      + 240558032 * lower281 + 117787830 * lower282
      + 126467850 * lower283 + 62558040 * lower284
      + 152468476 * lower286 + 76234238 * lower287
      + 2772786 * lower290 + 76234238 * lower291
      + 284977621 * lower296 + 175964918 * lower297
      + 66952215 * lower298 + 18358545 * lower299
      + 173767253 * lower301 + 64754550 * lower302
      + 62556885 * lower303 + 11765550 * lower304
      + 180983674 * lower306 + 97084304 * lower307
      + 13184934 * lower308 + 1687236 * lower309
      + 96521892 * lower311 + 12622522 * lower312
      + 12060110 * lower313 + 26375949 * lower319
      + 26965675 * lower322
  omega

private abbrev L103 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 12, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_12_15 {K : Counts}
    (h : Admissible K L103) (hb : ProbeBounds K) : False := by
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
  have r25 := chosen_degree h false 1
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r39 := edge_source h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r54 := edge_target h false 2 2
  have r61 := chosen_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r86 := edge_target h false 4 1
  have r97 := chosen_degree h false 5
  have r99 := edge_source h false 5 0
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
  have r153 := edge_source h false 8 0
  have r158 := edge_target h false 8 1
  have r162 := edge_target h false 8 2
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r197 := edge_source h false 10 2
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r211 := edge_source h false 11 1
  have r216 := edge_target h false 11 2
  have r220 := edge_target h false 11 3
  have r224 := opposite_degree h false 12
  have r229 := edge_source h false 12 1
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r244 := edge_target h false 13 0
  have r248 := edge_target h false 13 1
  have r251 := edge_source h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r266 := edge_target h false 14 1
  have r270 := edge_target h false 14 2
  have r273 := edge_source h false 14 3
  have r278 := opposite_degree h false 15
  have r283 := edge_source h false 15 1
  have r287 := edge_source h false 15 2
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
  have r363 := edge_target h true 3 1
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r403 := edge_target h true 5 2
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r432 := edge_target h true 7 0
  have r436 := edge_target h true 7 1
  have r440 := edge_target h true 7 2
  have r447 := chosen_degree h true 8
  have r448 := opposite_degree h true 8
  have r465 := chosen_degree h true 9
  have r466 := opposite_degree h true 9
  have r484 := opposite_degree h true 10
  have r501 := chosen_degree h true 11
  have r502 := opposite_degree h true 11
  have r520 := opposite_degree h true 12
  have r537 := chosen_degree h true 13
  have r538 := opposite_degree h true 13
  have r555 := chosen_degree h true 14
  have r573 := chosen_degree h true 15
  have r574 := opposite_degree h true 15
  have r580 := edge_target h true 15 1
  have r584 := edge_target h true 15 2
  have r591 := direction_sum h
  have r592 := total_cap h 0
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
  have r617 := mixed_one_hot h 6 (by decide)
  have r618 := mixed_chosen h false 6 (by decide)
  have r619 := mixed_chosen h true 6 (by decide)
  have r620 := mixed_opposite_cap h 6 (by decide)
  have r621 := total_cap h 7
  have r622 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r625 := mixed_one_hot h 8 (by decide)
  have r626 := mixed_chosen h false 8 (by decide)
  have r627 := mixed_chosen h true 8 (by decide)
  have r628 := mixed_opposite_cap h 8 (by decide)
  have r630 := mixed_one_hot h 9 (by decide)
  have r631 := mixed_chosen h false 9 (by decide)
  have r632 := mixed_chosen h true 9 (by decide)
  have r633 := mixed_opposite_cap h 9 (by decide)
  have r634 := total_cap h 10
  have r638 := mixed_one_hot h 11 (by decide)
  have r639 := mixed_chosen h false 11 (by decide)
  have r640 := mixed_chosen h true 11 (by decide)
  have r641 := mixed_opposite_cap h 11 (by decide)
  have r642 := total_cap h 12
  have r646 := mixed_one_hot h 13 (by decide)
  have r647 := mixed_chosen h false 13 (by decide)
  have r648 := mixed_chosen h true 13 (by decide)
  have r649 := mixed_opposite_cap h 13 (by decide)
  have r651 := mixed_one_hot h 14 (by decide)
  have r652 := mixed_chosen h false 14 (by decide)
  have r653 := mixed_chosen h true 14 (by decide)
  have r654 := mixed_opposite_cap h 14 (by decide)
  have r655 := total_cap h 15
  have r660 := exposure_link false 0 1 (pure := L103) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 2 (pure := L103) (K := K) (by decide) (by decide)
  have r664 := exposure_link true 3 0 (pure := L103) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 3 (pure := L103) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 5 2 (pure := L103) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 0 (pure := L103) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 7 0 (pure := L103) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 10 1 (pure := L103) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 10 3 (pure := L103) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 12 2 (pure := L103) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 12 3 (pure := L103) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 12 1 (pure := L103) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 15 2 (pure := L103) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 15 1 (pure := L103) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 10), (true, 12), (true, 15)}
  have r689 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r693 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r701 := (midpoint_caps h 0 12 8 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r782 := edge_overlap h true 3 2
  have r789 := edge_overlap h true 5 1
  have r808 := edge_overlap h true 10 0
  have r810 := edge_overlap h true 10 2
  have r816 := edge_overlap h true 12 0
  have r817 := edge_overlap h true 12 1
  have r831 := edge_overlap h true 15 3
  have r833 := mixed_free_selector h true 1 (by decide)
  have r835 := mixed_free_selector h true 2 (by decide)
  have r837 := mixed_free_selector h true 4 (by decide)
  have r839 := mixed_free_selector h true 6 (by decide)
  have r841 := mixed_free_selector h true 8 (by decide)
  have r843 := mixed_free_selector h true 9 (by decide)
  have r845 := mixed_free_selector h true 11 (by decide)
  have r847 := mixed_free_selector h true 13 (by decide)
  have r849 := mixed_free_selector h true 14 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper12 := chosen_zero_of_other_pure h false 12 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L103) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L103) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L103) (.opposite false 7)
  have lower42 := eval_nonneg (K := K) (pure := L103) (.opposite false 10)
  have lower44 := eval_nonneg (K := K) (pure := L103) (.opposite false 12)
  have lower47 := eval_nonneg (K := K) (pure := L103) (.opposite false 15)
  have lower67 := eval_nonneg (K := K) (pure := L103) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L103) (.free false 5)
  have lower74 := eval_nonneg (K := K) (pure := L103) (.free false 10)
  have lower76 := eval_nonneg (K := K) (pure := L103) (.free false 12)
  have lower79 := eval_nonneg (K := K) (pure := L103) (.free false 15)
  have lower104 := eval_nonneg (K := K) (pure := L103) (.edge false 2 0)
  have lower105 := eval_nonneg (K := K) (pure := L103) (.edge false 2 1)
  have lower112 := eval_nonneg (K := K) (pure := L103) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L103) (.edge false 4 2)
  have lower120 := eval_nonneg (K := K) (pure := L103) (.edge false 6 0)
  have lower136 := eval_nonneg (K := K) (pure := L103) (.edge false 10 0)
  have lower144 := eval_nonneg (K := K) (pure := L103) (.edge false 12 0)
  have lower160 := eval_nonneg (K := K) (pure := L103) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L103) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L103) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L103) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L103) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L103) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L103) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L103) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L103) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L103) (.edge true 2 3)
  have lower176 := eval_nonneg (K := K) (pure := L103) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L103) (.edge true 4 2)
  have lower179 := eval_nonneg (K := K) (pure := L103) (.edge true 4 3)
  have lower181 := eval_nonneg (K := K) (pure := L103) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L103) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L103) (.edge true 6 3)
  have lower193 := eval_nonneg (K := K) (pure := L103) (.edge true 8 1)
  have lower194 := eval_nonneg (K := K) (pure := L103) (.edge true 8 2)
  have lower195 := eval_nonneg (K := K) (pure := L103) (.edge true 8 3)
  have lower196 := eval_nonneg (K := K) (pure := L103) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L103) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L103) (.edge true 9 2)
  have lower204 := eval_nonneg (K := K) (pure := L103) (.edge true 11 0)
  have lower206 := eval_nonneg (K := K) (pure := L103) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L103) (.edge true 11 3)
  have lower212 := eval_nonneg (K := K) (pure := L103) (.edge true 13 0)
  have lower213 := eval_nonneg (K := K) (pure := L103) (.edge true 13 1)
  have lower215 := eval_nonneg (K := K) (pure := L103) (.edge true 13 3)
  have lower216 := eval_nonneg (K := K) (pure := L103) (.edge true 14 0)
  have lower217 := eval_nonneg (K := K) (pure := L103) (.edge true 14 1)
  have lower218 := eval_nonneg (K := K) (pure := L103) (.edge true 14 2)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L103) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L103) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L103) (.mix 1 1 3)
  have lower229 := eval_nonneg (K := K) (pure := L103) (.mix 1 1 4)
  have lower231 := eval_nonneg (K := K) (pure := L103) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L103) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L103) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L103) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L103) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L103) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L103) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L103) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L103) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L103) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L103) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L103) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L103) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L103) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L103) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L103) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L103) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L103) (.mix 6 1 3)
  have lower261 := eval_nonneg (K := K) (pure := L103) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L103) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L103) (.mix 6 3 1)
  have lower264 := eval_nonneg (K := K) (pure := L103) (.mix 6 4 1)
  have lower266 := eval_nonneg (K := K) (pure := L103) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L103) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L103) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L103) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L103) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L103) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L103) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L103) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L103) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L103) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L103) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L103) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L103) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L103) (.mix 9 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L103) (.mix 9 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L103) (.mix 11 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L103) (.mix 11 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L103) (.mix 11 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L103) (.mix 11 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L103) (.mix 11 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L103) (.mix 11 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L103) (.mix 11 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L103) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L103) (.mix 13 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L103) (.mix 13 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L103) (.mix 13 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L103) (.mix 13 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L103) (.mix 13 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L103) (.mix 13 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L103) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L103) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L103) (.mix 14 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L103) (.mix 14 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L103) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L103) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L103) (.mix 14 3 1)
  have lower314 := eval_nonneg (K := K) (pure := L103) (.mix 14 4 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r32 r36 r39 r43 r44 r54 r61 r63 r67 r79 r80 r86 r97 r99 r107 r115 r116 r121 r125 r130 r133 r134 r135 r140 r144 r148 r151 r152 r153 r158 r162 r169 r170 r188 r193 r197 r201 r205 r206 r208 r211 r216 r220 r224 r229 r233 r237 r241 r242 r244 r248 r251 r256 r259 r260 r266 r270 r273 r278 r283 r287 r292 r295 r296 r297 r298 r299 r300 r301 r302 r303 r320 r321 r338 r339 r356 r357 r363 r374 r375 r392 r393 r403 r410 r411 r428 r429 r432 r436 r440 r447 r448 r465 r466 r484 r501 r502 r520 r537 r538 r555 r573 r574 r580 r584 r591 r592 r596 r597 r598 r599 r601 r602 r603 r604 r605 r609 r610 r611 r612 r613 r617 r618 r619 r620 r621 r622 r625 r626 r627 r628 r630 r631 r632 r633 r634 r638 r639 r640 r641 r642 r646 r647 r648 r649 r651 r652 r653 r654 r655 r660 r661 r664 r665 r667 r668 r671 r673 r674 r678 r679 r681 r683 r684 r687 r689 r693 r697 r701 r782 r789 r808 r810 r816 r817 r831 r833 r835 r837 r839 r841 r843 r845 r847 r849 upper3 upper5 upper7 upper10 upper12 upper15 upper16 lower35 lower37 lower39 lower42 lower44 lower47 lower67 lower69 lower74 lower76 lower79 lower104 lower105 lower112 lower114 lower120 lower136 lower144 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower168 lower169 lower171 lower176 lower178 lower179 lower181 lower184 lower187 lower193 lower194 lower195 lower196 lower197 lower198 lower204 lower206 lower207 lower212 lower213 lower215 lower216 lower217 lower218 lower224 lower226 lower227 lower228 lower229 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower258 lower261 lower262 lower263 lower264 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower314
  have hbad : (0 : ℤ) ≤ -6068624 := by
    linear_combination
      9600769 * (-r0) + 4343843 * (-r1)
      + 138489 * r2 + 54846 * r3
      + 247710 * (-r4) + 247710 * (-r5)
      + 245328 * (-r6) + 222132 * r7
      + 83643 * (-r8) + 167286 * r10
      + 778521 * r14 + 778521 * r18
      + 767634 * r22 + 138489 * r25
      + 386199 * r32 + 386199 * r36
      + 767634 * r39 + 170190 * (-r43)
      + 308679 * r44 + 453975 * r54
      + 242946 * (-r61) + 10887 * r63
      + 4764 * r67 + 170190 * (-r79)
      + 308679 * r80 + 453975 * r86
      + 242946 * (-r97) + 10887 * r99
      + 4764 * r107 + 237966 * (-r115)
      + 376455 * r116 + 318423 * r121
      + 318423 * r125 + 62208 * r130
      + 143253 * r133 + 4764 * (-r134)
      + 464862 * r135 + 390963 * r140
      + 390963 * r144 + 359784 * r148
      + 161685 * (-r151) + 300174 * r152
      + 167286 * r153 + 10887 * r158
      + 10887 * r162 + 245328 * (-r169)
      + 383817 * r170 + 75138 * (-r188)
      + 547884 * r193 + 302556 * r197
      + 554007 * r201 + 140871 * r205
      + 2382 * (-r206) + 10887 * r208
      + 772398 * r211 + 359784 * r216
      + 386199 * r220 + 75138 * (-r224)
      + 302556 * r229 + 547884 * r233
      + 554007 * r237 + 140871 * r241
      + 2382 * (-r242) + 10887 * r244
      + 359784 * r248 + 772398 * r251
      + 386199 * r256 + 83643 * r259
      + 54846 * r260 + 256215 * r266
      + 256215 * r270 + 705426 * r273
      + 28797 * (-r278) + 245328 * r283
      + 245328 * r287 + 240564 * r292
      + 8230228 * (-r295) + 4302629 * (-r296)
      + 591603 * (-r297) + 149786 * r298
      + 30558 * r299 + 30558 * r300
      + 35434 * r301 + 494222 * (-r302)
      + 97381 * (-r303) + 334645 * (-r320)
      + 40912 * (-r321) + 373061 * (-r338)
      + 35434 * r339 + 114352 * r356
      + 705955 * (-r357) + 42882 * r363
      + 373061 * (-r374) + 35434 * r375
      + 114352 * r392 + 705955 * (-r393)
      + 42882 * r403 + 4876 * (-r410)
      + 403619 * r411 + 776823 * r428
      + 1368426 * (-r429) + 1030656 * r432
      + 40310 * r436 + 40310 * r440
      + 220293 * (-r447) + 30558 * r448
      + 76346 * r465 + 370079 * r466
      + 591603 * (-r484) + 339521 * (-r501)
      + 78918 * (-r502) + 591603 * (-r520)
      + 339521 * (-r537) + 78918 * (-r538)
      + 368185 * (-r555) + 149786 * r573
      + 741389 * (-r574) + 40310 * r580
      + 40310 * r584 + 40310250 * (-r591)
      + 255171 * r592 + 87713019 * r596
      + 8847846 * r597 + 8777211 * r598
      + 3958584 * r599 + 96716292 * r601
      + 10111339 * r602 + 10111339 * r603
      + 4196327 * r604 + 6319068 * r605
      + 96716292 * r609 + 10111339 * r610
      + 10111339 * r611 + 4196327 * r612
      + 6049995 * r613 + 101161797 * r617
      + 10951513 * r618 + 11215894 * r619
      + 4122428 * r620 + 3807525 * r621
      + 1046117 * r622 + 17901480 * r625
      + 2678998 * r626 + 2522599 * r627
      + 423899 * r628 + 91530567 * r630
      + 10336753 * r631 + 11115274 * r632
      + 3192392 * r633 + 4183910 * r634
      + 97431378 * r638 + 9950554 * r639
      + 9768283 * r640 + 4350989 * r641
      + 4183910 * r642 + 97431378 * r646
      + 9950554 * r647 + 9768283 * r648
      + 4350989 * r649 + 97583814 * r651
      + 10055266 * r652 + 10005037 * r653
      + 4241513 * r654 + 6526796 * r655
      + 956757 * r660 + 956757 * r661
      + 1329876 * r664 + 583638 * r665
      + 930678 * r667 + 982836 * r668
      + 1913514 * r671 + 1524705 * r673
      + 388809 * r674 + 306495 * r678
      + 735849 * r679 + 871170 * r681
      + 664938 * r683 + 1248576 * r684
      + 1913514 * r687 + 141736 * r689
      + 410809 * r693 + 1893528 * r697
      + 1893528 * r701 + 1284632 * r782
      + 1015559 * r789 + 228704 * r808
      + 30558 * r810 + 228704 * r816
      + 30558 * r817 + 1254074 * r831
      + 216046 * r833 + 253976 * r835
      + 253976 * r837 + 990346 * r839
      + 401868 * r841 + 1038028 * r843
      + 173164 * r845 + 173164 * r847
      + 223418 * r849 + 3742718 * upper3
      + 3473645 * upper5 + 3736113 * upper7
      + 3034250 * upper10 + 3034250 * upper12
      + 3564629 * upper15 + 778521 * upper16
      + 953600 * lower35 + 953600 * lower37
      + 254943 * lower39 + 1230192 * lower42
      + 1230192 * lower44 + 1017210 * lower47
      + 381435 * lower67 + 381435 * lower69
      + 213627 * lower74 + 213627 * lower76
      + 167286 * lower79 + 225036 * lower104
      + 6123 * lower105 + 225036 * lower112
      + 6123 * lower114 + 297576 * lower120
      + 57228 * lower136 + 57228 * lower144
      + 684920 * lower160 + 489346 * lower161
      + 489346 * lower162 + 499098 * lower163
      + 581812 * lower164 + 1071158 * lower165
      + 1071158 * lower166 + 1228802 * lower168
      + 501000 * lower169 + 1000098 * lower171
      + 1228802 * lower176 + 501000 * lower178
      + 1000098 * lower179 + 269073 * lower181
      + 1523088 * lower184 + 40310 * lower187
      + 842454 * lower193 + 842454 * lower194
      + 353108 * lower195 + 42882 * lower196
      + 33130 * lower197 + 33130 * lower198
      + 1080910 * lower204 + 1111468 * lower206
      + 1080910 * lower207 + 1080910 * lower212
      + 1111468 * lower213 + 1080910 * lower215
      + 1259360 * lower216 + 990346 * lower217
      + 990346 * lower218 + 1517043 * lower224
      + 10709202 * lower226 + 5890575 * lower227
      + 1071948 * lower228 + 211905 * lower229
      + 5819940 * lower231 + 1001313 * lower232
      + 930678 * lower233 + 13548709 * lower236
      + 7633697 * lower237 + 1718685 * lower238
      + 7633697 * lower241 + 1718685 * lower242
      + 1718685 * lower243 + 13548709 * lower246
      + 7633697 * lower247 + 1718685 * lower248
      + 7633697 * lower251 + 1718685 * lower252
      + 1718685 * lower253 + 17157970 * lower256
      + 10064504 * lower257 + 2971038 * lower258
      + 10328885 * lower261 + 3235419 * lower262
      + 3499800 * lower263 + 793143 * lower264
      + 6341398 * lower266 + 4242698 * lower267
      + 2143998 * lower268 + 469197 * lower269
      + 4086299 * lower271 + 1987599 * lower272
      + 1831200 * lower273 + 22192660 * lower276
      + 14269778 * lower277 + 6346896 * lower278
      + 1616406 * lower279 + 15048299 * lower281
      + 7125417 * lower282 + 7903938 * lower283
      + 3951969 * lower284 + 12447706 * lower286
      + 7030412 * lower287 + 1613118 * lower288
      + 546813 * lower289 + 6848141 * lower291
      + 1430847 * lower292 + 1248576 * lower293
      + 12447706 * lower296 + 7030412 * lower297
      + 1613118 * lower298 + 546813 * lower299
      + 6848141 * lower301 + 1430847 * lower302
      + 1248576 * lower303 + 13900816 * lower306
      + 8137292 * lower307 + 2373768 * lower308
      + 851757 * lower309 + 8087063 * lower311
      + 2323539 * lower312 + 2273310 * lower313
      + 701070 * lower314
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
