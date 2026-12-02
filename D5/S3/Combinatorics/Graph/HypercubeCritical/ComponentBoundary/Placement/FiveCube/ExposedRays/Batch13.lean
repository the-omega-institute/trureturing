/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch13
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

private abbrev L091 (c : Bool) : Finset Mask := if c then {3, 5, 6, 9, 14, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_9_14_15 {K : Counts}
    (h : Admissible K L091) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r2 := free_sum h false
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
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r49 := edge_source h false 2 1
  have r54 := edge_target h false 2 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r71 := edge_source h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r86 := edge_target h false 4 1
  have r89 := edge_source h false 4 2
  have r99 := edge_source h false 5 0
  have r103 := edge_source h false 5 1
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r158 := edge_target h false 8 1
  have r162 := edge_target h false 8 2
  have r169 := chosen_degree h false 9
  have r171 := edge_source h false 9 0
  have r175 := edge_source h false 9 1
  have r179 := edge_source h false 9 2
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r198 := edge_target h false 10 2
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r207 := edge_source h false 11 0
  have r212 := edge_target h false 11 1
  have r216 := edge_target h false 11 2
  have r220 := edge_target h false 11 3
  have r224 := opposite_degree h false 12
  have r230 := edge_target h false 12 1
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r243 := edge_source h false 13 0
  have r248 := edge_target h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r265 := edge_source h false 14 1
  have r269 := edge_source h false 14 2
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r283 := edge_source h false 15 1
  have r287 := edge_source h false 15 2
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r299 := edge_sum h true 1
  have r300 := edge_sum h true 2
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r320 := chosen_degree h true 1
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
  have r417 := edge_target h true 6 1
  have r421 := edge_target h true 6 2
  have r429 := opposite_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r465 := opposite_degree h true 9
  have r467 := edge_target h true 9 0
  have r482 := chosen_degree h true 10
  have r483 := opposite_degree h true 10
  have r500 := chosen_degree h true 11
  have r501 := opposite_degree h true 11
  have r518 := chosen_degree h true 12
  have r519 := opposite_degree h true 12
  have r536 := chosen_degree h true 13
  have r537 := opposite_degree h true 13
  have r554 := chosen_degree h true 14
  have r555 := opposite_degree h true 14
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
  have r638 := mixed_one_hot h 11 (by decide)
  have r639 := mixed_chosen h false 11 (by decide)
  have r640 := mixed_chosen h true 11 (by decide)
  have r641 := mixed_opposite_cap h 11 (by decide)
  have r643 := mixed_one_hot h 12 (by decide)
  have r644 := mixed_chosen h false 12 (by decide)
  have r645 := mixed_chosen h true 12 (by decide)
  have r646 := mixed_opposite_cap h 12 (by decide)
  have r648 := mixed_one_hot h 13 (by decide)
  have r649 := mixed_chosen h false 13 (by decide)
  have r650 := mixed_chosen h true 13 (by decide)
  have r651 := mixed_opposite_cap h 13 (by decide)
  have r652 := total_cap h 14
  have r655 := total_cap h 15
  have r658 := exposure_link false 0 3 (pure := L091) (K := K) (by decide) (by decide)
  have r660 := exposure_link false 0 1 (pure := L091) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 2 (pure := L091) (K := K) (by decide) (by decide)
  have r663 := exposure_link true 3 1 (pure := L091) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 3 (pure := L091) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L091) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 5 1 (pure := L091) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 2 (pure := L091) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 6 1 (pure := L091) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 0 (pure := L091) (K := K) (by decide) (by decide)
  have r681 := exposure_cap h true 9 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r682 := exposure_link true 14 2 (pure := L091) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 14 1 (pure := L091) (K := K) (by decide) (by decide)
  have r685 := exposure_link true 15 2 (pure := L091) (K := K) (by decide) (by decide)
  have r686 := exposure_link true 15 1 (pure := L091) (K := K) (by decide) (by decide)
  have r689 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 14), (true, 15)}
  have r690 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r693 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r703 := (midpoint_caps h 0 9 8 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r784 := edge_overlap h true 3 2
  have r791 := edge_overlap h true 5 1
  have r797 := edge_overlap h true 6 3
  have r807 := edge_overlap h true 9 1
  have r808 := edge_overlap h true 9 2
  have r830 := edge_overlap h true 15 0
  have r835 := mixed_free_selector h true 1 (by decide)
  have r837 := mixed_free_selector h true 2 (by decide)
  have r839 := mixed_free_selector h true 4 (by decide)
  have r841 := mixed_free_selector h true 7 (by decide)
  have r843 := mixed_free_selector h true 8 (by decide)
  have r845 := mixed_free_selector h true 10 (by decide)
  have r847 := mixed_free_selector h true 11 (by decide)
  have r849 := mixed_free_selector h true 12 (by decide)
  have r851 := mixed_free_selector h true 13 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper264 := mix_upper (K := K) (pure := L091) 7 4 1
  have lower23 := chosen_lower_mixed h true 7 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L091) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L091) (.opposite false 5)
  have lower38 := eval_nonneg (K := K) (pure := L091) (.opposite false 6)
  have lower41 := eval_nonneg (K := K) (pure := L091) (.opposite false 9)
  have lower46 := eval_nonneg (K := K) (pure := L091) (.opposite false 14)
  have lower47 := eval_nonneg (K := K) (pure := L091) (.opposite false 15)
  have lower67 := eval_nonneg (K := K) (pure := L091) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L091) (.free false 5)
  have lower70 := eval_nonneg (K := K) (pure := L091) (.free false 6)
  have lower73 := eval_nonneg (K := K) (pure := L091) (.free false 9)
  have lower79 := eval_nonneg (K := K) (pure := L091) (.free false 15)
  have lower103 := eval_nonneg (K := K) (pure := L091) (.edge false 1 3)
  have lower104 := eval_nonneg (K := K) (pure := L091) (.edge false 2 0)
  have lower112 := eval_nonneg (K := K) (pure := L091) (.edge false 4 0)
  have lower128 := eval_nonneg (K := K) (pure := L091) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L091) (.edge false 8 3)
  have lower160 := eval_nonneg (K := K) (pure := L091) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L091) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L091) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L091) (.edge true 0 3)
  have lower165 := eval_nonneg (K := K) (pure := L091) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L091) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L091) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L091) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L091) (.edge true 2 2)
  have lower176 := eval_nonneg (K := K) (pure := L091) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L091) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L091) (.edge true 4 2)
  have lower188 := eval_nonneg (K := K) (pure := L091) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L091) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L091) (.edge true 7 2)
  have lower191 := eval_nonneg (K := K) (pure := L091) (.edge true 7 3)
  have lower192 := eval_nonneg (K := K) (pure := L091) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L091) (.edge true 8 3)
  have lower200 := eval_nonneg (K := K) (pure := L091) (.edge true 10 0)
  have lower202 := eval_nonneg (K := K) (pure := L091) (.edge true 10 2)
  have lower205 := eval_nonneg (K := K) (pure := L091) (.edge true 11 1)
  have lower206 := eval_nonneg (K := K) (pure := L091) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L091) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L091) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L091) (.edge true 12 1)
  have lower213 := eval_nonneg (K := K) (pure := L091) (.edge true 13 1)
  have lower214 := eval_nonneg (K := K) (pure := L091) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L091) (.edge true 13 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L091) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L091) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L091) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L091) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L091) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L091) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L091) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L091) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L091) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L091) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L091) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L091) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L091) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L091) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L091) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L091) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L091) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L091) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L091) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L091) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L091) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L091) (.mix 7 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L091) (.mix 7 1 3)
  have lower260 := eval_nonneg (K := K) (pure := L091) (.mix 7 1 5)
  have lower261 := eval_nonneg (K := K) (pure := L091) (.mix 7 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L091) (.mix 7 2 2)
  have lower266 := eval_nonneg (K := K) (pure := L091) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L091) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L091) (.mix 8 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L091) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L091) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L091) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L091) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L091) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L091) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L091) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L091) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L091) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L091) (.mix 10 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L091) (.mix 10 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L091) (.mix 11 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L091) (.mix 11 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L091) (.mix 11 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L091) (.mix 11 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L091) (.mix 11 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L091) (.mix 11 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L091) (.mix 11 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L091) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L091) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L091) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L091) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L091) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L091) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L091) (.mix 12 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L091) (.mix 12 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L091) (.mix 13 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L091) (.mix 13 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L091) (.mix 13 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L091) (.mix 13 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L091) (.mix 13 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L091) (.mix 13 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L091) (.mix 13 3 1)
  have lower318 := eval_nonneg (K := K) (pure := L091) (.exposure true 5)
  have lower322 := eval_nonneg (K := K) (pure := L091) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r4 r5 r7 r8 r10 r14 r18 r22 r25 r26 r32 r36 r43 r44 r49 r54 r63 r67 r71 r79 r80 r86 r89 r99 r103 r107 r115 r116 r121 r125 r133 r134 r140 r144 r151 r152 r158 r162 r169 r171 r175 r179 r188 r193 r198 r201 r205 r207 r212 r216 r220 r224 r230 r233 r237 r241 r243 r248 r252 r256 r259 r260 r265 r269 r277 r278 r283 r287 r295 r296 r297 r299 r300 r302 r303 r320 r323 r338 r339 r356 r357 r359 r374 r375 r392 r393 r395 r410 r411 r417 r421 r429 r446 r447 r465 r467 r482 r483 r500 r501 r518 r519 r536 r537 r554 r555 r562 r566 r573 r574 r591 r596 r597 r598 r599 r601 r602 r603 r604 r605 r609 r610 r611 r612 r613 r616 r620 r621 r622 r623 r625 r626 r627 r628 r629 r633 r634 r635 r636 r638 r639 r640 r641 r643 r644 r645 r646 r648 r649 r650 r651 r652 r655 r658 r660 r661 r663 r665 r669 r671 r673 r674 r677 r681 r682 r683 r685 r686 r689 r690 r693 r697 r703 r784 r791 r797 r807 r808 r830 r835 r837 r839 r841 r843 r845 r847 r849 r851 upper3 upper5 upper6 upper9 upper14 upper15 upper16 upper264 lower23 lower35 lower37 lower38 lower41 lower46 lower47 lower67 lower69 lower70 lower73 lower79 lower103 lower104 lower112 lower128 lower131 lower160 lower161 lower162 lower163 lower165 lower166 lower168 lower169 lower170 lower176 lower177 lower178 lower188 lower189 lower190 lower191 lower192 lower195 lower200 lower202 lower205 lower206 lower207 lower208 lower209 lower213 lower214 lower215 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower260 lower261 lower262 lower266 lower267 lower268 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower318 lower322
  have hbad : (0 : ℤ) ≤ -3558052 := by
    linear_combination
      8569565 * (-r0) + 3768280 * (-r1)
      + 113109 * r2 + 292056 * (-r4)
      + 292056 * (-r5) + 112680 * r7
      + 429 * r8 + 226218 * r10
      + 630954 * r14 + 630954 * r18
      + 502710 * r22 + 429 * (-r25)
      + 113538 * r26 + 291627 * r32
      + 291627 * r36 + 113109 * (-r43)
      + 226218 * r44 + 179376 * r49
      + 27706 * r54 + 226218 * r63
      + 405594 * r67 + 253924 * r71
      + 113109 * (-r79) + 226218 * r80
      + 27706 * r86 + 179376 * r89
      + 226218 * r99 + 253924 * r103
      + 405594 * r107 + 38132 * r115
      + 151241 * (-r116) + 556406 * r121
      + 556406 * r125 + 151241 * r133
      + 38132 * (-r134) + 443297 * r140
      + 443297 * r144 + 276921 * (-r151)
      + 390030 * r152 + 128244 * r158
      + 128244 * r162 + 113538 * (-r169)
      + 276492 * r171 + 178518 * r175
      + 178518 * r179 + 113109 * r188
      + 682086 * r193 + 253924 * r198
      + 226218 * r201 + 113109 * r205
      + 226218 * r207 + 405165 * r212
      + 253924 * r216 + 113109 * r220
      + 113109 * r224 + 253924 * r230
      + 682086 * r233 + 226218 * r237
      + 113109 * r241 + 226218 * r243
      + 253924 * r248 + 405165 * r252
      + 113109 * r256 + 151241 * r259
      + 38132 * (-r260) + 556406 * r265
      + 556406 * r269 + 38132 * r277
      + 151241 * (-r278) + 330188 * r283
      + 330188 * r287 + 7241771 * (-r295)
      + 3653884 * (-r296) + 443027 * (-r297)
      + 114396 * r299 + 114396 * r300
      + 607986 * (-r302) + 164959 * r303
      + 443027 * r320 + 607986 * r323
      + 327055 * (-r338) + 162096 * r339
      + 114396 * r356 + 557423 * (-r357)
      + 276492 * r359 + 327055 * (-r374)
      + 162096 * r375 + 114396 * r392
      + 557423 * (-r393) + 276492 * r395
      + 228792 * r410 + 671819 * (-r411)
      + 276492 * r417 + 276492 * r421
      + 228792 * (-r429) + 212659 * (-r446)
      + 276492 * r447 + 443027 * (-r465)
      + 276492 * r467 + 162096 * (-r482)
      + 327055 * r483 + 327055 * (-r500)
      + 114396 * (-r501) + 162096 * (-r518)
      + 327055 * r519 + 327055 * (-r536)
      + 114396 * (-r537) + 671819 * r554
      + 1114846 * (-r555) + 884478 * r562
      + 884478 * r566 + 228792 * r573
      + 671819 * (-r574) + 34673308 * (-r591)
      + 75374055 * r596 + 8570852 * r597
      + 8570852 * r598 + 2956345 * r599
      + 72768513 * r601 + 7796070 * r602
      + 7764942 * r603 + 3074481 * r604
      + 4680054 * r605 + 58120194 * r609
      + 6400992 * r610 + 6369864 * r611
      + 2376942 * r612 + 3982515 * r613
      + 5669341 * r616 + 82821326 * r620
      + 8115842 * r621 + 7999012 * r622
      + 3882676 * r623 + 43789164 * r625
      + 5845816 * r626 + 5845816 * r627
      + 1323644 * r628 + 3205709 * r629
      + 87428769 * r633 + 9477869 * r634
      + 9552017 * r635 + 3557197 * r636
      + 83504568 * r638 + 8456456 * r639
      + 8227664 * r640 + 3768280 * r641
      + 87428769 * r643 + 9477869 * r644
      + 9552017 * r645 + 3557197 * r646
      + 83504568 * r648 + 8456456 * r649
      + 8227664 * r650 + 3768280 * r651
      + 5226314 * r652 + 5669341 * r655
      + 1677948 * r658 + 688392 * r660
      + 688392 * r661 + 2658162 * r663
      + 396570 * r665 + 239484 * r669
      + 700980 * r671 + 1647108 * r673
      + 1407624 * r674 + 3198528 * r677
      + 23966 * r681 + 1527366 * r682
      + 1527366 * r683 + 523326 * r685
      + 919896 * r686 + 3054732 * r689
      + 697539 * r690 + 646099 * r693
      + 1343638 * r697 + 1777256 * r703
      + 228792 * r784 + 228792 * r791
      + 886054 * r797 + 228792 * r807
      + 228792 * r808 + 886054 * r830
      + 886054 * r835 + 278068 * r837
      + 278068 * r839 + 214235 * r841
      + 506860 * r843 + 607986 * r845
      + 1576 * r847 + 607986 * r849
      + 1576 * r851 + 3483049 * upper3
      + 2785510 * upper5 + 3898640 * upper6
      + 2783486 * upper9 + 4002340 * upper14
      + 3446204 * upper15 + 1531743 * upper16
      + 350490 * upper264 + 114536 * lower23
      + 709840 * lower35 + 709840 * lower37
      + 1391926 * lower38 + 404355 * lower41
      + 835790 * lower46 + 939490 * lower47
      + 113109 * lower67 + 113109 * lower69
      + 226218 * lower70 + 226647 * lower73
      + 226218 * lower79 + 429 * lower103
      + 113109 * lower104 + 113109 * lower112
      + 276921 * lower128 + 276492 * lower131
      + 607986 * lower160 + 560286 * lower161
      + 560286 * lower162 + 331494 * lower163
      + 228792 * lower165 + 228792 * lower166
      + 884478 * lower168 + 276492 * lower169
      + 1113270 * lower170 + 884478 * lower176
      + 1113270 * lower177 + 276492 * lower178
      + 671819 * lower188 + 671819 * lower189
      + 671819 * lower190 + 671819 * lower191
      + 655686 * lower192 + 47700 * lower195
      + 276492 * lower200 + 1391338 * lower202
      + 884478 * lower205 + 1113270 * lower206
      + 884478 * lower207 + 276492 * lower208
      + 1391338 * lower209 + 1113270 * lower213
      + 884478 * lower214 + 884478 * lower215
      + 2358794 * lower224 + 13887176 * lower226
      + 8272669 * lower227 + 2658162 * lower228
      + 8272669 * lower231 + 2658162 * lower232
      + 2658162 * lower233 + 11090286 * lower236
      + 6399825 * lower237 + 1709364 * lower238
      + 93384 * lower239 + 6368697 * lower241
      + 1678236 * lower242 + 1647108 * lower243
      + 9695208 * lower246 + 5702286 * lower247
      + 1709364 * lower248 + 93384 * lower249
      + 5671158 * lower251 + 1678236 * lower252
      + 1647108 * lower253 + 8466332 * lower256
      + 4349996 * lower257 + 233660 * lower258
      + 409045 * lower260 + 4233166 * lower261
      + 116830 * lower262 + 12242872 * lower266
      + 7720700 * lower267 + 3198528 * lower268
      + 7720700 * lower271 + 3198528 * lower272
      + 3198528 * lower273 + 15040928 * lower276
      + 9046108 * lower277 + 3051288 * lower278
      + 613665 * lower279 + 9120256 * lower281
      + 3125436 * lower282 + 3199584 * lower283
      + 836109 * lower284 + 10296248 * lower286
      + 5836864 * lower287 + 1377480 * lower288
      + 686376 * lower289 + 5608072 * lower291
      + 1148688 * lower292 + 919896 * lower293
      + 15040928 * lower296 + 9046108 * lower297
      + 3051288 * lower298 + 613665 * lower299
      + 9120256 * lower301 + 3125436 * lower302
      + 3199584 * lower303 + 836109 * lower304
      + 10296248 * lower306 + 5836864 * lower307
      + 1377480 * lower308 + 686376 * lower309
      + 5608072 * lower311 + 1148688 * lower312
      + 919896 * lower313 + 2114268 * lower318
      + 1611510 * lower322
  omega

private abbrev L092 (c : Bool) : Finset Mask := if c then {3, 5, 6, 7, 11, 13} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_7_11_13 {K : Counts}
    (h : Admissible K L092) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
  have r6 := edge_sum h false 3
  have r7 := chosen_degree h false 0
  have r8 := opposite_degree h false 0
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r27 := edge_source h false 1 0
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r54 := edge_target h false 2 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r86 := edge_target h false 4 1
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
  have r158 := edge_target h false 8 1
  have r162 := edge_target h false 8 2
  have r171 := edge_source h false 9 0
  have r176 := edge_target h false 9 1
  have r180 := edge_target h false 9 2
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r197 := edge_source h false 10 2
  have r207 := edge_source h false 11 0
  have r211 := edge_source h false 11 1
  have r215 := edge_source h false 11 2
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r229 := edge_source h false 12 1
  have r243 := edge_source h false 13 0
  have r247 := edge_source h false 13 1
  have r251 := edge_source h false 13 2
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r265 := edge_source h false 14 1
  have r269 := edge_source h false 14 2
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
  have r397 := edge_target h true 5 0
  have r405 := edge_target h true 5 2
  have r412 := chosen_degree h true 6
  have r413 := opposite_degree h true 6
  have r427 := edge_target h true 6 3
  have r430 := chosen_degree h true 7
  have r431 := opposite_degree h true 7
  have r446 := edge_target h true 7 3
  have r449 := chosen_degree h true 8
  have r450 := opposite_degree h true 8
  have r485 := chosen_degree h true 10
  have r486 := opposite_degree h true 10
  have r503 := chosen_degree h true 11
  have r504 := opposite_degree h true 11
  have r506 := edge_target h true 11 0
  have r521 := chosen_degree h true 12
  have r522 := opposite_degree h true 12
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r542 := edge_target h true 13 0
  have r557 := chosen_degree h true 14
  have r558 := opposite_degree h true 14
  have r575 := chosen_degree h true 15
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
  have r618 := total_cap h 6
  have r621 := total_cap h 7
  have r625 := mixed_one_hot h 8 (by decide)
  have r626 := mixed_chosen h false 8 (by decide)
  have r627 := mixed_chosen h true 8 (by decide)
  have r628 := mixed_opposite_cap h 8 (by decide)
  have r630 := mixed_one_hot h 9 (by decide)
  have r631 := mixed_chosen h false 9 (by decide)
  have r632 := mixed_chosen h true 9 (by decide)
  have r633 := mixed_opposite_cap h 9 (by decide)
  have r635 := mixed_one_hot h 10 (by decide)
  have r636 := mixed_chosen h false 10 (by decide)
  have r637 := mixed_chosen h true 10 (by decide)
  have r638 := mixed_opposite_cap h 10 (by decide)
  have r639 := total_cap h 11
  have r640 := exposed_joint_cap h true 11 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r643 := mixed_one_hot h 12 (by decide)
  have r644 := mixed_chosen h false 12 (by decide)
  have r645 := mixed_chosen h true 12 (by decide)
  have r646 := mixed_opposite_cap h 12 (by decide)
  have r647 := total_cap h 13
  have r648 := exposed_joint_cap h true 13 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r651 := mixed_one_hot h 14 (by decide)
  have r652 := mixed_chosen h false 14 (by decide)
  have r653 := mixed_chosen h true 14 (by decide)
  have r654 := mixed_opposite_cap h 14 (by decide)
  have r656 := mixed_one_hot h 15 (by decide)
  have r657 := mixed_chosen h false 15 (by decide)
  have r658 := mixed_chosen h true 15 (by decide)
  have r659 := mixed_opposite_cap h 15 (by decide)
  have r662 := exposure_link false 0 1 (pure := L092) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L092) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 1 (pure := L092) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L092) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L092) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 3 (pure := L092) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 11 1 (pure := L092) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 11 0 (pure := L092) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 13 2 (pure := L092) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 13 0 (pure := L092) (K := K) (by decide) (by decide)
  have r685 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 7), (true, 11), (true, 13)}
  have r686 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r687 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r691 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r695 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r776 := edge_overlap h true 3 2
  have r786 := edge_overlap h true 6 0
  have r791 := edge_overlap h true 7 1
  have r792 := edge_overlap h true 7 2
  have r808 := edge_overlap h true 11 2
  have r809 := edge_overlap h true 11 3
  have r815 := edge_overlap h true 13 1
  have r817 := edge_overlap h true 13 3
  have r818 := edge_overlap h true 14 0
  have r827 := mixed_free_selector h true 1 (by decide)
  have r829 := mixed_free_selector h true 2 (by decide)
  have r831 := mixed_free_selector h true 4 (by decide)
  have r833 := mixed_free_selector h true 8 (by decide)
  have r835 := mixed_free_selector h true 9 (by decide)
  have r837 := mixed_free_selector h true 10 (by decide)
  have r839 := mixed_free_selector h true 12 (by decide)
  have r841 := mixed_free_selector h true 14 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper265 := mix_upper (K := K) (pure := L092) 8 5 1
  have lower35 := eval_nonneg (K := K) (pure := L092) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L092) (.opposite false 5)
  have lower38 := eval_nonneg (K := K) (pure := L092) (.opposite false 6)
  have lower39 := eval_nonneg (K := K) (pure := L092) (.opposite false 7)
  have lower43 := eval_nonneg (K := K) (pure := L092) (.opposite false 11)
  have lower45 := eval_nonneg (K := K) (pure := L092) (.opposite false 13)
  have lower104 := eval_nonneg (K := K) (pure := L092) (.edge false 2 0)
  have lower110 := eval_nonneg (K := K) (pure := L092) (.edge false 3 2)
  have lower111 := eval_nonneg (K := K) (pure := L092) (.edge false 3 3)
  have lower112 := eval_nonneg (K := K) (pure := L092) (.edge false 4 0)
  have lower117 := eval_nonneg (K := K) (pure := L092) (.edge false 5 1)
  have lower119 := eval_nonneg (K := K) (pure := L092) (.edge false 5 3)
  have lower120 := eval_nonneg (K := K) (pure := L092) (.edge false 6 0)
  have lower131 := eval_nonneg (K := K) (pure := L092) (.edge false 8 3)
  have lower135 := eval_nonneg (K := K) (pure := L092) (.edge false 9 3)
  have lower136 := eval_nonneg (K := K) (pure := L092) (.edge false 10 0)
  have lower139 := eval_nonneg (K := K) (pure := L092) (.edge false 10 3)
  have lower143 := eval_nonneg (K := K) (pure := L092) (.edge false 11 3)
  have lower144 := eval_nonneg (K := K) (pure := L092) (.edge false 12 0)
  have lower147 := eval_nonneg (K := K) (pure := L092) (.edge false 12 3)
  have lower151 := eval_nonneg (K := K) (pure := L092) (.edge false 13 3)
  have lower152 := eval_nonneg (K := K) (pure := L092) (.edge false 14 0)
  have lower155 := eval_nonneg (K := K) (pure := L092) (.edge false 14 3)
  have lower159 := eval_nonneg (K := K) (pure := L092) (.edge false 15 3)
  have lower160 := eval_nonneg (K := K) (pure := L092) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L092) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L092) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L092) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L092) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L092) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L092) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L092) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L092) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L092) (.edge true 2 2)
  have lower174 := eval_nonneg (K := K) (pure := L092) (.edge true 3 2)
  have lower176 := eval_nonneg (K := K) (pure := L092) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L092) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L092) (.edge true 4 2)
  have lower181 := eval_nonneg (K := K) (pure := L092) (.edge true 5 1)
  have lower192 := eval_nonneg (K := K) (pure := L092) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L092) (.edge true 8 3)
  have lower197 := eval_nonneg (K := K) (pure := L092) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L092) (.edge true 9 2)
  have lower200 := eval_nonneg (K := K) (pure := L092) (.edge true 10 0)
  have lower201 := eval_nonneg (K := K) (pure := L092) (.edge true 10 1)
  have lower208 := eval_nonneg (K := K) (pure := L092) (.edge true 12 0)
  have lower210 := eval_nonneg (K := K) (pure := L092) (.edge true 12 2)
  have lower216 := eval_nonneg (K := K) (pure := L092) (.edge true 14 0)
  have lower219 := eval_nonneg (K := K) (pure := L092) (.edge true 14 3)
  have lower221 := eval_nonneg (K := K) (pure := L092) (.edge true 15 1)
  have lower222 := eval_nonneg (K := K) (pure := L092) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L092) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L092) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L092) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L092) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L092) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L092) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L092) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L092) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L092) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L092) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L092) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L092) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L092) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L092) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L092) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L092) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L092) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L092) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L092) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L092) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L092) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L092) (.mix 8 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L092) (.mix 8 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L092) (.mix 8 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L092) (.mix 8 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L092) (.mix 8 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L092) (.mix 8 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L092) (.mix 8 3 1)
  have lower264 := eval_nonneg (K := K) (pure := L092) (.mix 8 4 1)
  have lower266 := eval_nonneg (K := K) (pure := L092) (.mix 9 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L092) (.mix 9 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L092) (.mix 9 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L092) (.mix 9 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L092) (.mix 9 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L092) (.mix 9 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L092) (.mix 9 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L092) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L092) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L092) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L092) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L092) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L092) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L092) (.mix 10 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L092) (.mix 10 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L092) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L092) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L092) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L092) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L092) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L092) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L092) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L092) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L092) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L092) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L092) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L092) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L092) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L092) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L092) (.mix 14 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L092) (.mix 14 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L092) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L092) (.mix 15 1 2)
  have lower311 := eval_nonneg (K := K) (pure := L092) (.mix 15 2 1)
  have lower317 := eval_nonneg (K := K) (pure := L092) (.exposure true 3)
  have lower318 := eval_nonneg (K := K) (pure := L092) (.exposure true 5)
  have lower320 := eval_nonneg (K := K) (pure := L092) (.exposure true 7)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r6 r7 r8 r14 r18 r25 r26 r27 r32 r36 r43 r44 r54 r63 r67 r79 r80 r86 r99 r107 r115 r116 r121 r125 r133 r134 r136 r140 r144 r151 r152 r158 r162 r171 r176 r180 r187 r188 r197 r207 r211 r215 r223 r224 r229 r243 r247 r251 r259 r260 r265 r269 r277 r278 r279 r284 r288 r295 r296 r297 r298 r299 r300 r301 r302 r303 r320 r321 r338 r339 r356 r357 r360 r364 r375 r376 r393 r394 r397 r405 r412 r413 r427 r430 r431 r446 r449 r450 r485 r486 r503 r504 r506 r521 r522 r539 r540 r542 r557 r558 r575 r576 r593 r598 r599 r600 r601 r603 r604 r605 r606 r607 r611 r612 r613 r614 r615 r618 r621 r625 r626 r627 r628 r630 r631 r632 r633 r635 r636 r637 r638 r639 r640 r643 r644 r645 r646 r647 r648 r651 r652 r653 r654 r656 r657 r658 r659 r662 r663 r665 r666 r669 r673 r677 r678 r681 r682 r685 r686 r687 r691 r695 r776 r786 r791 r792 r808 r809 r815 r817 r818 r827 r829 r831 r833 r835 r837 r839 r841 upper3 upper5 upper6 upper7 upper11 upper13 upper16 upper265 lower35 lower37 lower38 lower39 lower43 lower45 lower104 lower110 lower111 lower112 lower117 lower119 lower120 lower131 lower135 lower136 lower139 lower143 lower144 lower147 lower151 lower152 lower155 lower159 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower168 lower169 lower170 lower174 lower176 lower177 lower178 lower181 lower192 lower195 lower197 lower198 lower200 lower201 lower208 lower210 lower216 lower219 lower221 lower222 lower223 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower264 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower311 lower317 lower318 lower320
  have hbad : (0 : ℤ) ≤ -13245077 := by
    linear_combination
      23104058 * (-r0) + 9892678 * (-r1)
      + 217845 * (-r3) + 618804 * (-r4)
      + 618804 * (-r5) + 520046 * r6
      + 302201 * r7 + 302201 * (-r8)
      + 1237608 * r14 + 1237608 * r18
      + 520046 * r25 + 520046 * (-r26)
      + 435690 * r27 + 1138850 * r32
      + 1138850 * r36 + 316603 * (-r43)
      + 316603 * r44 + 269112 * r54
      + 534448 * r63 + 98758 * r67
      + 316603 * (-r79) + 316603 * r80
      + 269112 * r86 + 534448 * r99
      + 98758 * r107 + 33089 * r115
      + 33089 * (-r116) + 968496 * r121
      + 968496 * r125 + 1022984 * r133
      + 1022984 * (-r134) + 1207740 * r136
      + 1641788 * r140 + 1641788 * r144
      + 217845 * (-r151) + 217845 * r152
      + 1237608 * r158 + 1237608 * r162
      + 435690 * r171 + 618804 * r176
      + 618804 * r180 + 836649 * (-r187)
      + 836649 * r188 + 269112 * r197
      + 1054494 * r207 + 618804 * r211
      + 115866 * r215 + 836649 * (-r223)
      + 836649 * r224 + 269112 * r229
      + 1054494 * r243 + 115866 * r247
      + 618804 * r251 + 486957 * (-r259)
      + 486957 * r260 + 968496 * r265
      + 968496 * r269 + 502938 * r277
      + 502938 * (-r278) + 1207740 * r279
      + 1121742 * r284 + 1121742 * r288
      + 20328884 * (-r295) + 9892678 * (-r296)
      + 1009896 * (-r297) + 217845 * r298
      + 373728 * r299 + 373728 * r300
      + 459654 * (-r301) + 707695 * (-r302)
      + 302201 * (-r303) + 459654 * (-r320)
      + 459654 * (-r321) + 1173765 * (-r338)
      + 209163 * r339 + 923970 * r356
      + 1933866 * (-r357) + 915288 * r360
      + 90588 * r364 + 1173765 * (-r375)
      + 209163 * r376 + 923970 * r393
      + 1933866 * (-r394) + 915288 * r397
      + 90588 * r405 + 164565 * r412
      + 1174461 * (-r413) + 1666764 * r427
      + 1392306 * r430 + 2402202 * (-r431)
      + 1666764 * r446 + 340383 * (-r449)
      + 217845 * r450 + 668817 * (-r485)
      + 714111 * r486 + 373728 * r503
      + 1383624 * (-r504) + 869994 * r506
      + 668817 * (-r521) + 714111 * r522
      + 373728 * r539 + 1383624 * (-r540)
      + 869994 * r542 + 340383 * (-r557)
      + 1042545 * r558 + 824700 * (-r575)
      + 185196 * (-r576) + 95208519 * (-r593)
      + 85742868 * r598 + 8308340 * r599
      + 8308340 * r600 + 4018288 * r601
      + 148950210 * r603 + 16126575 * r604
      + 16058769 * r605 + 6216831 * r606
      + 10721339 * r607 + 232186776 * r611
      + 24053867 * r612 + 23986061 * r613
      + 10180477 * r614 + 9800034 * r615
      + 9452415 * r618 + 14321390 * r621
      + 224308341 * r625 + 23757593 * r626
      + 24012107 * r627 + 9239143 * r628
      + 226337022 * r630 + 23539748 * r631
      + 23358572 * r632 + 9892678 * r633
      + 227805123 * r635 + 25883117 * r636
      + 25500905 * r637 + 8620339 * r638
      + 10165080 * r639 + 3878470 * r640
      + 227805123 * r643 + 25883117 * r644
      + 25500905 * r645 + 8620339 * r646
      + 10165080 * r647 + 3878470 * r648
      + 227967315 * r651 + 26501921 * r652
      + 26143061 * r653 + 8431807 * r654
      + 239431332 * r656 + 22802984 * r657
      + 22802984 * r658 + 11401492 * r659
      + 3285807 * r662 + 3285807 * r663
      + 271764 * r665 + 3692913 * r666
      + 3692913 * r669 + 6571614 * r673
      + 1877196 * r677 + 4694418 * r678
      + 1877196 * r681 + 4694418 * r682
      + 6571614 * r685 + 598893 * r686
      + 2957165 * r687 + 3878470 * r691
      + 3963646 * r695 + 322412 * r776
      + 2455482 * r786 + 915288 * r791
      + 915288 * r792 + 185196 * r808
      + 1100484 * r809 + 185196 * r815
      + 1100484 * r817 + 343146 * r818
      + 90588 * r827 + 45294 * r829
      + 45294 * r831 + 887358 * r833
      + 1009896 * r835 + 1055190 * r837
      + 1055190 * r839 + 1712058 * r841
      + 7101595 * upper3 + 6180290 * upper5
      + 7562076 * upper6 + 5713716 * upper7
      + 6971202 * upper11 + 6971202 * upper13
      + 853407 * upper16 + 1644018 * upper265
      + 1005188 * lower35 + 1005188 * lower37
      + 1678152 * lower38 + 1359760 * lower39
      + 2410326 * lower43 + 2410326 * lower45
      + 98758 * lower104 + 404180 * lower110
      + 520046 * lower111 + 98758 * lower112
      + 404180 * lower117 + 520046 * lower119
      + 772050 * lower120 + 1040092 * lower131
      + 1040092 * lower135 + 618804 * lower136
      + 1040092 * lower139 + 520046 * lower143
      + 618804 * lower144 + 1040092 * lower147
      + 520046 * lower151 + 772050 * lower152
      + 1040092 * lower155 + 1040092 * lower159
      + 1385194 * lower160 + 872260 * lower161
      + 872260 * lower162 + 30196 * lower163
      + 979700 * lower164 + 2767248 * lower165
      + 2767248 * lower166 + 3325476 * lower168
      + 1849694 * lower169 + 2721954 * lower170
      + 1529548 * lower174 + 3325476 * lower176
      + 2721954 * lower177 + 1849694 * lower178
      + 1851960 * lower181 + 558228 * lower192
      + 182930 * lower195 + 1757352 * lower197
      + 1757352 * lower198 + 2270286 * lower200
      + 824700 * lower201 + 2270286 * lower208
      + 824700 * lower210 + 400278 * lower216
      + 1055190 * lower219 + 2582052 * lower221
      + 2582052 * lower222 + 2767248 * lower223
      + 4717096 * lower224 + 8851868 * lower226
      + 4561816 * lower227 + 271764 * lower228
      + 4561816 * lower231 + 271764 * lower232
      + 271764 * lower233 + 23512401 * lower236
      + 13670463 * lower237 + 3828525 * lower238
      + 203418 * lower239 + 13602657 * lower241
      + 3760719 * lower242 + 3692913 * lower243
      + 31439693 * lower246 + 17634109 * lower247
      + 3828525 * lower248 + 203418 * lower249
      + 17566303 * lower251 + 3760719 * lower252
      + 3692913 * lower253 + 37951496 * lower256
      + 23178532 * lower257 + 8405568 * lower258
      + 2871747 * lower259 + 23433046 * lower261
      + 8660082 * lower262 + 8914596 * lower263
      + 3635289 * lower264 + 31048532 * lower266
      + 17582638 * lower267 + 4116744 * lower268
      + 543528 * lower269 + 17401462 * lower271
      + 3935568 * lower272 + 3754392 * lower273
      + 47116016 * lower276 + 30235450 * lower277
      + 13354884 * lower278 + 5094657 * lower279
      + 29853238 * lower281 + 12972672 * lower282
      + 12590460 * lower283 + 3948021 * lower284
      + 47116016 * lower286 + 30235450 * lower287
      + 13354884 * lower288 + 5094657 * lower289
      + 29853238 * lower291 + 12972672 * lower292
      + 12590460 * lower293 + 3948021 * lower294
      + 48845228 * lower296 + 31133974 * lower297
      + 13422720 * lower298 + 4143273 * lower299
      + 30775114 * lower301 + 13063860 * lower302
      + 12705000 * lower303 + 3066693 * lower304
      + 22802984 * lower306 + 11401492 * lower307
      + 11401492 * lower311 + 2606937 * lower317
      + 2878701 * lower318 + 6571614 * lower320
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
