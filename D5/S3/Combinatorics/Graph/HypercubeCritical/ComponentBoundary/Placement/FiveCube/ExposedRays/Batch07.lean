/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch07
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

private abbrev L051 (c : Bool) : Finset Mask := if c then {3, 5, 6, 9, 11, 13} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_9_11_13 {K : Counts}
    (h : Admissible K L051) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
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
  have r63 := edge_source h false 3 0
  have r71 := edge_source h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r99 := edge_source h false 5 0
  have r103 := edge_source h false 5 1
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r129 := edge_source h false 6 3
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
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r197 := edge_source h false 10 2
  have r207 := edge_source h false 11 0
  have r215 := edge_source h false 11 2
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r229 := edge_source h false 12 1
  have r233 := edge_source h false 12 2
  have r243 := edge_source h false 13 0
  have r247 := edge_source h false 13 1
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r266 := edge_target h false 14 1
  have r270 := edge_target h false 14 2
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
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
  have r367 := edge_target h true 3 2
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r388 := edge_source h true 4 3
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r399 := edge_target h true 5 1
  have r411 := opposite_degree h true 6
  have r425 := edge_target h true 6 3
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r464 := chosen_degree h true 9
  have r465 := opposite_degree h true 9
  have r468 := edge_target h true 9 0
  have r480 := edge_target h true 9 3
  have r483 := chosen_degree h true 10
  have r484 := opposite_degree h true 10
  have r501 := chosen_degree h true 11
  have r502 := opposite_degree h true 11
  have r505 := edge_target h true 11 0
  have r513 := edge_target h true 11 2
  have r520 := chosen_degree h true 12
  have r521 := opposite_degree h true 12
  have r538 := chosen_degree h true 13
  have r539 := opposite_degree h true 13
  have r542 := edge_target h true 13 0
  have r546 := edge_target h true 13 1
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
  have r631 := total_cap h 9
  have r635 := mixed_one_hot h 10 (by decide)
  have r636 := mixed_chosen h false 10 (by decide)
  have r637 := mixed_chosen h true 10 (by decide)
  have r638 := mixed_opposite_cap h 10 (by decide)
  have r639 := total_cap h 11
  have r643 := mixed_one_hot h 12 (by decide)
  have r644 := mixed_chosen h false 12 (by decide)
  have r645 := mixed_chosen h true 12 (by decide)
  have r646 := mixed_opposite_cap h 12 (by decide)
  have r647 := total_cap h 13
  have r651 := mixed_one_hot h 14 (by decide)
  have r652 := mixed_chosen h false 14 (by decide)
  have r653 := mixed_chosen h true 14 (by decide)
  have r654 := mixed_opposite_cap h 14 (by decide)
  have r656 := mixed_one_hot h 15 (by decide)
  have r657 := mixed_chosen h false 15 (by decide)
  have r658 := mixed_chosen h true 15 (by decide)
  have r659 := mixed_opposite_cap h 15 (by decide)
  have r660 := exposure_link false 0 3 (pure := L051) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 1 (pure := L051) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L051) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 1 (pure := L051) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L051) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 3 2 (pure := L051) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L051) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 5 1 (pure := L051) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 2 (pure := L051) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 6 3 (pure := L051) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 9 0 (pure := L051) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 9 3 (pure := L051) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 11 0 (pure := L051) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 13 0 (pure := L051) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 11), (true, 13)}
  have r688 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r697 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r699 := (midpoint_caps h 0 6 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r792 := edge_overlap h true 6 0
  have r813 := edge_overlap h true 11 1
  have r822 := edge_overlap h true 13 2
  have r833 := mixed_free_selector h true 1 (by decide)
  have r838 := mixed_free_selector h false 7 (by decide)
  have r841 := mixed_free_selector h true 8 (by decide)
  have r843 := mixed_free_selector h true 10 (by decide)
  have r845 := mixed_free_selector h true 12 (by decide)
  have r847 := mixed_free_selector h true 14 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper234 := mix_upper (K := K) (pure := L051) 1 4 1
  have upper300 := mix_upper (K := K) (pure := L051) 14 1 5
  have lower17 := chosen_lower_mixed h true 1 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L051) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L051) (.opposite false 5)
  have lower38 := eval_nonneg (K := K) (pure := L051) (.opposite false 6)
  have lower41 := eval_nonneg (K := K) (pure := L051) (.opposite false 9)
  have lower43 := eval_nonneg (K := K) (pure := L051) (.opposite false 11)
  have lower45 := eval_nonneg (K := K) (pure := L051) (.opposite false 13)
  have lower70 := eval_nonneg (K := K) (pure := L051) (.free false 6)
  have lower104 := eval_nonneg (K := K) (pure := L051) (.edge false 2 0)
  have lower105 := eval_nonneg (K := K) (pure := L051) (.edge false 2 1)
  have lower109 := eval_nonneg (K := K) (pure := L051) (.edge false 3 1)
  have lower112 := eval_nonneg (K := K) (pure := L051) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L051) (.edge false 4 2)
  have lower118 := eval_nonneg (K := K) (pure := L051) (.edge false 5 2)
  have lower127 := eval_nonneg (K := K) (pure := L051) (.edge false 7 3)
  have lower128 := eval_nonneg (K := K) (pure := L051) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L051) (.edge false 8 3)
  have lower135 := eval_nonneg (K := K) (pure := L051) (.edge false 9 3)
  have lower136 := eval_nonneg (K := K) (pure := L051) (.edge false 10 0)
  have lower144 := eval_nonneg (K := K) (pure := L051) (.edge false 12 0)
  have lower152 := eval_nonneg (K := K) (pure := L051) (.edge false 14 0)
  have lower155 := eval_nonneg (K := K) (pure := L051) (.edge false 14 3)
  have lower160 := eval_nonneg (K := K) (pure := L051) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L051) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L051) (.edge true 0 2)
  have lower164 := eval_nonneg (K := K) (pure := L051) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L051) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L051) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L051) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L051) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L051) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L051) (.edge true 2 2)
  have lower176 := eval_nonneg (K := K) (pure := L051) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L051) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L051) (.edge true 4 2)
  have lower188 := eval_nonneg (K := K) (pure := L051) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L051) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L051) (.edge true 7 2)
  have lower192 := eval_nonneg (K := K) (pure := L051) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L051) (.edge true 8 3)
  have lower200 := eval_nonneg (K := K) (pure := L051) (.edge true 10 0)
  have lower208 := eval_nonneg (K := K) (pure := L051) (.edge true 12 0)
  have lower216 := eval_nonneg (K := K) (pure := L051) (.edge true 14 0)
  have lower219 := eval_nonneg (K := K) (pure := L051) (.edge true 14 3)
  have lower220 := eval_nonneg (K := K) (pure := L051) (.edge true 15 0)
  have lower221 := eval_nonneg (K := K) (pure := L051) (.edge true 15 1)
  have lower222 := eval_nonneg (K := K) (pure := L051) (.edge true 15 2)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L051) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L051) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L051) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L051) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L051) (.mix 1 2 2)
  have lower236 := eval_nonneg (K := K) (pure := L051) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L051) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L051) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L051) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L051) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L051) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L051) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L051) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L051) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L051) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L051) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L051) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L051) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L051) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L051) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L051) (.mix 7 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L051) (.mix 7 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L051) (.mix 7 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L051) (.mix 7 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L051) (.mix 7 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L051) (.mix 7 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L051) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L051) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L051) (.mix 8 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L051) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L051) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L051) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L051) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L051) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L051) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L051) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L051) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L051) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L051) (.mix 10 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L051) (.mix 10 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L051) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L051) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L051) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L051) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L051) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L051) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L051) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L051) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L051) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L051) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L051) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L051) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L051) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L051) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L051) (.mix 14 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L051) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L051) (.mix 15 1 2)
  have lower311 := eval_nonneg (K := K) (pure := L051) (.mix 15 2 1)
  have lower318 := eval_nonneg (K := K) (pure := L051) (.exposure true 5)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r14 r18 r22 r25 r26 r27 r32 r36 r40 r43 r44 r63 r71 r79 r80 r99 r103 r115 r116 r121 r125 r129 r134 r136 r140 r144 r151 r152 r158 r162 r169 r170 r171 r176 r180 r187 r188 r193 r197 r207 r215 r223 r224 r229 r233 r243 r247 r259 r260 r266 r270 r277 r278 r280 r284 r288 r291 r295 r296 r297 r298 r299 r300 r301 r302 r316 r320 r321 r338 r339 r352 r356 r357 r367 r374 r375 r388 r392 r393 r399 r411 r425 r428 r429 r446 r447 r464 r465 r468 r480 r483 r484 r501 r502 r505 r513 r520 r521 r538 r539 r542 r546 r557 r558 r575 r576 r593 r598 r599 r600 r601 r603 r604 r605 r607 r611 r612 r613 r614 r615 r618 r622 r623 r624 r625 r627 r628 r629 r630 r631 r635 r636 r637 r638 r639 r643 r644 r645 r646 r647 r651 r652 r653 r654 r656 r657 r658 r659 r660 r662 r663 r665 r666 r667 r670 r671 r673 r675 r678 r679 r681 r684 r687 r688 r692 r697 r699 r792 r813 r822 r833 r838 r841 r843 r845 r847 upper3 upper5 upper6 upper9 upper11 upper13 upper16 upper234 upper300 lower17 lower35 lower37 lower38 lower41 lower43 lower45 lower70 lower104 lower105 lower109 lower112 lower114 lower118 lower127 lower128 lower131 lower135 lower136 lower144 lower152 lower155 lower160 lower161 lower162 lower164 lower165 lower166 lower167 lower168 lower169 lower170 lower176 lower177 lower178 lower188 lower189 lower190 lower192 lower195 lower200 lower208 lower216 lower219 lower220 lower221 lower222 lower224 lower226 lower227 lower228 lower231 lower232 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower311 lower318
  have hbad : (0 : ℤ) ≤ -272289 := by
    linear_combination
      149940 * (-r0) + 60894 * (-r1)
      + 9792 * (-r3) + 8352 * (-r4)
      + 8352 * (-r5) + 20943 * r14
      + 20943 * r18 + 11934 * r22
      + 9792 * r25 + 9792 * (-r26)
      + 19584 * r27 + 18144 * r32
      + 18144 * r36 + 1440 * r40
      + 12591 * (-r43) + 12591 * r44
      + 22383 * r63 + 10392 * r71
      + 12591 * (-r79) + 12591 * r80
      + 22383 * r99 + 10392 * r103
      + 11832 * (-r115) + 4239 * r116
      + 9111 * r121 + 9111 * r125
      + 6885 * r129 + 2040 * r134
      + 14031 * r136 + 8352 * r140
      + 8352 * r144 + 11934 * (-r151)
      + 11934 * r152 + 9009 * r158
      + 9009 * r162 + 8352 * r169
      + 8352 * (-r170) + 30078 * r171
      + 16704 * r176 + 16704 * r180
      + 12591 * (-r187) + 12591 * r188
      + 7695 * r193 + 14478 * r197
      + 22383 * r207 + 4578 * r215
      + 12591 * (-r223) + 12591 * r224
      + 14478 * r229 + 7695 * r233
      + 22383 * r243 + 4578 * r247
      + 18717 * (-r259) + 18717 * r260
      + 2226 * r266 + 2226 * r270
      + 3774 * r277 + 3774 * (-r278)
      + 32283 * r280 + 12126 * r284
      + 12126 * r288 + 5814 * r291
      + 143514 * (-r295) + 60894 * (-r296)
      + 1428 * (-r297) + 16320 * r298
      + 5610 * r299 + 5610 * r300
      + 1428 * (-r301) + 1428 * (-r302)
      + 12648 * r316 + 7208 * r320
      + 5100 * (-r321) + 7038 * (-r338)
      + 5610 * r339 + 4854 * r352
      + 10710 * r356 + 12138 * (-r357)
      + 3978 * r367 + 7038 * (-r374)
      + 5610 * r375 + 4854 * r388
      + 10710 * r392 + 12138 * (-r393)
      + 3978 * r399 + 1428 * (-r411)
      + 14076 * r425 + 306 * (-r428)
      + 1122 * (-r429) + 4854 * (-r446)
      + 12648 * r447 + 17748 * r464
      + 19176 * (-r465) + 14076 * r468
      + 14076 * r480 + 7038 * (-r483)
      + 10464 * r484 + 10710 * r501
      + 12138 * (-r502) + 4854 * r505
      + 3978 * r513 + 7038 * (-r520)
      + 10464 * r521 + 10710 * r538
      + 12138 * (-r539) + 4854 * r542
      + 3978 * r546 + 4854 * (-r557)
      + 12648 * r558 + 306 * (-r575)
      + 1122 * (-r576) + 594252 * (-r593)
      + 1362822 * r598 + 140148 * r599
      + 134844 * r600 + 62118 * r601
      + 479694 * r603 + 99585 * r604
      + 81354 * r605 + 97308 * r607
      + 1051608 * r611 + 154053 * r612
      + 135822 * r613 + 27234 * r614
      + 97308 * r615 + 4284 * r618
      + 1371186 * r622 + 156060 * r623
      + 144432 * r624 + 54774 * r625
      + 1335996 * r627 + 185742 * r628
      + 185742 * r629 + 37026 * r630
      + 90270 * r631 + 1400478 * r635
      + 209886 * r636 + 179190 * r637
      + 34356 * r638 + 97308 * r639
      + 1400478 * r643 + 209886 * r644
      + 179190 * r645 + 34356 * r646
      + 97308 * r647 + 1417392 * r651
      + 206091 * r652 + 185742 * r653
      + 37026 * r654 + 1516536 * r656
      + 144432 * r657 + 144432 * r658
      + 72216 * r659 + 84024 * r660
      + 26661 * r662 + 26661 * r663
      + 6168 * r665 + 94278 * r666
      + 36900 * r667 + 99585 * r670
      + 3492 * r671 + 5307 * r673
      + 132039 * r675 + 111690 * r678
      + 25656 * r679 + 137346 * r681
      + 137346 * r684 + 137346 * r687
      + 14076 * r688 + 14076 * r692
      + 44064 * r697 + 16830 * r699
      + 17442 * r792 + 14076 * r813
      + 14076 * r822 + 3536 * r833
      + 2040 * r838 + 9222 * r841
      + 4854 * r843 + 4854 * r845
      + 9222 * r847 + 85407 * upper3
      + 85407 * upper5 + 84471 * upper6
      + 64692 * upper9 + 79593 * upper11
      + 79593 * upper13 + 38658 * upper16
      + 15912 * upper234 + 22977 * upper300
      + 2346 * lower17 + 9918 * lower35
      + 9918 * lower37 + 2970 * lower38
      + 2880 * lower41 + 7584 * lower43
      + 7584 * lower45 + 7593 * lower70
      + 2799 * lower104 + 4239 * lower105
      + 1440 * lower109 + 2799 * lower112
      + 4239 * lower114 + 1440 * lower118
      + 3774 * lower127 + 10494 * lower128
      + 11934 * lower131 + 1440 * lower135
      + 2799 * lower136 + 2799 * lower144
      + 12699 * lower152 + 14478 * lower155
      + 22848 * lower160 + 1428 * lower161
      + 1428 * lower162 + 9112 * lower164
      + 10540 * lower165 + 10540 * lower166
      + 10540 * lower167 + 35496 * lower168
      + 12648 * lower169 + 14076 * lower170
      + 35496 * lower176 + 14076 * lower177
      + 12648 * lower178 + 18054 * lower188
      + 18054 * lower189 + 18054 * lower190
      + 40350 * lower192 + 3426 * lower195
      + 35496 * lower200 + 35496 * lower208
      + 22296 * lower216 + 4854 * lower219
      + 3978 * lower220 + 18054 * lower221
      + 18054 * lower222 + 64746 * lower224
      + 156060 * lower226 + 83334 * lower227
      + 10608 * lower228 + 78030 * lower231
      + 5304 * lower232 + 298755 * lower236
      + 217401 * lower237 + 136047 * lower238
      + 54693 * lower239 + 199170 * lower241
      + 117816 * lower242 + 99585 * lower243
      + 353223 * lower246 + 244635 * lower247
      + 136047 * lower248 + 54693 * lower249
      + 226404 * lower251 + 117816 * lower252
      + 99585 * lower253 + 249084 * lower256
      + 159426 * lower257 + 69768 * lower258
      + 34884 * lower259 + 147798 * lower261
      + 58140 * lower262 + 46512 * lower263
      + 409122 * lower266 + 260406 * lower267
      + 111690 * lower268 + 260406 * lower271
      + 111690 * lower272 + 111690 * lower273
      + 496062 * lower276 + 351228 * lower277
      + 206394 * lower278 + 95916 * lower279
      + 320532 * lower281 + 175698 * lower282
      + 145002 * lower283 + 3828 * lower284
      + 496062 * lower286 + 351228 * lower287
      + 206394 * lower288 + 95916 * lower289
      + 320532 * lower291 + 175698 * lower292
      + 145002 * lower293 + 3828 * lower294
      + 470169 * lower296 + 321453 * lower297
      + 172737 * lower298 + 61047 * lower299
      + 301104 * lower301 + 152388 * lower302
      + 132039 * lower303 + 144432 * lower306
      + 72216 * lower307 + 72216 * lower311
      + 34269 * lower318
  omega

private abbrev L052 (c : Bool) : Finset Mask := if c then {3, 5, 6, 9, 10, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_9_10_15 {K : Counts}
    (h : Admissible K L052) (hb : ProbeBounds K) : False := by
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
  have r26 := opposite_degree h false 1
  have r27 := edge_source h false 1 0
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r49 := edge_source h false 2 1
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r80 := opposite_degree h false 4
  have r82 := edge_target h false 4 0
  have r86 := edge_target h false 4 1
  have r93 := edge_source h false 4 3
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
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
  have r152 := opposite_degree h false 8
  have r154 := edge_target h false 8 0
  have r158 := edge_target h false 8 1
  have r161 := edge_source h false 8 2
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r175 := edge_source h false 9 1
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r189 := edge_source h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r212 := edge_target h false 11 1
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r230 := edge_target h false 12 1
  have r233 := edge_source h false 12 2
  have r234 := edge_target h false 12 2
  have r237 := edge_source h false 12 3
  have r238 := edge_target h false 12 3
  have r241 := chosen_degree h false 13
  have r243 := edge_source h false 13 0
  have r248 := edge_target h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r262 := edge_target h false 14 0
  have r265 := edge_source h false 14 1
  have r270 := edge_target h false 14 2
  have r274 := edge_target h false 14 3
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r283 := edge_source h false 15 1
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
  have r345 := edge_target h true 2 1
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r393 := opposite_degree h true 5
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r465 := opposite_degree h true 9
  have r483 := opposite_degree h true 10
  have r500 := chosen_degree h true 11
  have r501 := opposite_degree h true 11
  have r518 := chosen_degree h true 12
  have r519 := opposite_degree h true 12
  have r536 := chosen_degree h true 13
  have r554 := chosen_degree h true 14
  have r572 := chosen_degree h true 15
  have r573 := opposite_degree h true 15
  have r590 := direction_sum h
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
  have r640 := mixed_one_hot h 12 (by decide)
  have r641 := mixed_chosen h false 12 (by decide)
  have r642 := mixed_chosen h true 12 (by decide)
  have r645 := mixed_one_hot h 13 (by decide)
  have r646 := mixed_chosen h false 13 (by decide)
  have r647 := mixed_chosen h true 13 (by decide)
  have r648 := mixed_opposite_cap h 13 (by decide)
  have r650 := mixed_one_hot h 14 (by decide)
  have r651 := mixed_chosen h false 14 (by decide)
  have r652 := mixed_chosen h true 14 (by decide)
  have r653 := mixed_opposite_cap h 14 (by decide)
  have r654 := total_cap h 15
  have r657 := exposure_link false 0 3 (pure := L052) (K := K) (by decide) (by decide)
  have r660 := exposure_link false 0 2 (pure := L052) (K := K) (by decide) (by decide)
  have r662 := exposure_link true 3 1 (pure := L052) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 0 (pure := L052) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 3 (pure := L052) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 6 2 (pure := L052) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 1 (pure := L052) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 0 (pure := L052) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 9 3 (pure := L052) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 10 1 (pure := L052) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 10 3 (pure := L052) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 10 0 (pure := L052) (K := K) (by decide) (by decide)
  have r688 := exposure_link true 15 1 (pure := L052) (K := K) (by decide) (by decide)
  have r689 := exposure_link true 15 0 (pure := L052) (K := K) (by decide) (by decide)
  have r690 := exposure_link true 15 3 (pure := L052) (K := K) (by decide) (by decide)
  have r692 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 10), (true, 15)}
  have r700 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r702 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r704 := (midpoint_caps h 0 6 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r706 := (midpoint_caps h 0 9 8 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r707 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r711 := (midpoint_caps h 0 10 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r791 := edge_overlap h true 3 2
  have r792 := edge_overlap h true 3 3
  have r798 := edge_overlap h true 5 1
  have r801 := edge_overlap h true 6 0
  have r814 := edge_overlap h true 9 1
  have r817 := edge_overlap h true 10 0
  have r839 := edge_overlap h true 15 2
  have r840 := edge_overlap h true 15 3
  have r842 := mixed_free_selector h true 1 (by decide)
  have r844 := mixed_free_selector h true 2 (by decide)
  have r847 := mixed_free_selector h false 7 (by decide)
  have r848 := mixed_free_selector h true 7 (by decide)
  have r851 := mixed_free_selector h false 11 (by decide)
  have r852 := mixed_free_selector h true 11 (by decide)
  have r854 := mixed_free_selector h true 12 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L052) (.opposite false 3)
  have lower67 := eval_nonneg (K := K) (pure := L052) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L052) (.free false 5)
  have lower70 := eval_nonneg (K := K) (pure := L052) (.free false 6)
  have lower73 := eval_nonneg (K := K) (pure := L052) (.free false 9)
  have lower74 := eval_nonneg (K := K) (pure := L052) (.free false 10)
  have lower79 := eval_nonneg (K := K) (pure := L052) (.free false 15)
  have lower160 := eval_nonneg (K := K) (pure := L052) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L052) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L052) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L052) (.edge true 0 3)
  have lower165 := eval_nonneg (K := K) (pure := L052) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L052) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L052) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L052) (.edge true 2 0)
  have lower170 := eval_nonneg (K := K) (pure := L052) (.edge true 2 2)
  have lower171 := eval_nonneg (K := K) (pure := L052) (.edge true 2 3)
  have lower176 := eval_nonneg (K := K) (pure := L052) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L052) (.edge true 4 1)
  have lower188 := eval_nonneg (K := K) (pure := L052) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L052) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L052) (.edge true 7 2)
  have lower191 := eval_nonneg (K := K) (pure := L052) (.edge true 7 3)
  have lower192 := eval_nonneg (K := K) (pure := L052) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L052) (.edge true 8 1)
  have lower204 := eval_nonneg (K := K) (pure := L052) (.edge true 11 0)
  have lower205 := eval_nonneg (K := K) (pure := L052) (.edge true 11 1)
  have lower206 := eval_nonneg (K := K) (pure := L052) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L052) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L052) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L052) (.edge true 12 1)
  have lower213 := eval_nonneg (K := K) (pure := L052) (.edge true 13 1)
  have lower214 := eval_nonneg (K := K) (pure := L052) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L052) (.edge true 13 3)
  have lower216 := eval_nonneg (K := K) (pure := L052) (.edge true 14 0)
  have lower218 := eval_nonneg (K := K) (pure := L052) (.edge true 14 2)
  have lower219 := eval_nonneg (K := K) (pure := L052) (.edge true 14 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L052) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L052) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L052) (.mix 1 1 3)
  have lower229 := eval_nonneg (K := K) (pure := L052) (.mix 1 1 4)
  have lower231 := eval_nonneg (K := K) (pure := L052) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L052) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L052) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L052) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L052) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L052) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L052) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L052) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L052) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L052) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L052) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L052) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L052) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L052) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L052) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L052) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L052) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L052) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L052) (.mix 7 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L052) (.mix 7 1 3)
  have lower261 := eval_nonneg (K := K) (pure := L052) (.mix 7 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L052) (.mix 7 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L052) (.mix 7 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L052) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L052) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L052) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L052) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L052) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L052) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L052) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L052) (.mix 11 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L052) (.mix 11 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L052) (.mix 11 1 3)
  have lower281 := eval_nonneg (K := K) (pure := L052) (.mix 11 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L052) (.mix 11 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L052) (.mix 11 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L052) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L052) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L052) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L052) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L052) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L052) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L052) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L052) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L052) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L052) (.mix 13 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L052) (.mix 13 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L052) (.mix 13 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L052) (.mix 13 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L052) (.mix 13 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L052) (.mix 13 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L052) (.mix 13 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L052) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L052) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L052) (.mix 14 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L052) (.mix 14 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L052) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L052) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L052) (.mix 14 3 1)
  have lower314 := eval_nonneg (K := K) (pure := L052) (.mix 14 4 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r27 r43 r44 r49 r61 r62 r63 r67 r80 r82 r86 r93 r97 r98 r99 r103 r107 r115 r116 r117 r121 r125 r133 r134 r136 r140 r144 r152 r154 r158 r161 r169 r170 r171 r175 r183 r187 r188 r189 r193 r201 r205 r206 r208 r212 r220 r223 r224 r226 r230 r233 r234 r237 r238 r241 r243 r248 r252 r256 r259 r262 r265 r270 r274 r277 r278 r279 r283 r295 r296 r297 r298 r299 r302 r303 r320 r323 r338 r345 r356 r357 r374 r375 r393 r411 r428 r429 r446 r447 r465 r483 r500 r501 r518 r519 r536 r554 r572 r573 r590 r595 r596 r597 r598 r600 r601 r602 r603 r604 r608 r609 r610 r612 r615 r619 r620 r621 r622 r624 r625 r626 r627 r628 r631 r635 r636 r637 r638 r640 r641 r642 r645 r646 r647 r648 r650 r651 r652 r653 r654 r657 r660 r662 r668 r669 r672 r673 r677 r678 r682 r683 r684 r688 r689 r690 r692 r700 r702 r704 r706 r707 r711 r791 r792 r798 r801 r814 r817 r839 r840 r842 r844 r847 r848 r851 r852 r854 upper3 upper5 upper6 upper9 upper10 upper15 upper16 lower35 lower67 lower69 lower70 lower73 lower74 lower79 lower160 lower161 lower162 lower163 lower165 lower166 lower167 lower168 lower170 lower171 lower176 lower177 lower188 lower189 lower190 lower191 lower192 lower193 lower204 lower205 lower206 lower207 lower208 lower209 lower213 lower214 lower215 lower216 lower218 lower219 lower224 lower226 lower227 lower228 lower229 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower314
  have hbad : (0 : ℤ) ≤ -7014 := by
    linear_combination
      737787 * (-r0) + 188091 * (-r1)
      + 56538 * r2 + 33978 * (-r3)
      + 33978 * (-r4) + 2427 * (-r5)
      + 2427 * (-r6) + 58965 * r7
      + 2427 * (-r8) + 125505 * r10
      + 125505 * r14 + 117930 * r18
      + 117930 * r22 + 23976 * r25
      + 32562 * r26 + 55527 * r27
      + 23976 * r43 + 32562 * r44
      + 55527 * r49 + 4768 * (-r61)
      + 57954 * (-r62) + 61772 * r63
      + 61772 * r67 + 56538 * r80
      + 7575 * r82 + 7575 * r86
      + 65124 * r93 + 2427 * (-r97)
      + 26403 * (-r98) + 88089 * r99
      + 33892 * r103 + 32562 * r107
      + 2427 * (-r115) + 26403 * (-r116)
      + 33892 * r117 + 88089 * r121
      + 32562 * r125 + 60270 * r133
      + 2341 * r134 + 67845 * r136
      + 67845 * r140 + 4743 * r144
      + 56538 * r152 + 7575 * r154
      + 7575 * r158 + 65124 * r161
      + 2427 * (-r169) + 26403 * (-r170)
      + 88089 * r171 + 33892 * r175
      + 32562 * r183 + 2427 * (-r187)
      + 26403 * (-r188) + 33892 * r189
      + 88089 * r193 + 32562 * r201
      + 60270 * r205 + 2341 * r206
      + 67845 * r208 + 67845 * r212
      + 4743 * r220 + 6159 * (-r223)
      + 62697 * r224 + 27819 * r226
      + 27819 * r230 + 29841 * r233
      + 22965 * r234 + 29841 * r237
      + 22965 * r238 + 56538 * r241
      + 153213 * r243 + 27819 * r248
      + 32562 * r252 + 32562 * r256
      + 56538 * r259 + 27819 * r262
      + 153213 * r265 + 32562 * r270
      + 32562 * r274 + 4768 * (-r277)
      + 62697 * (-r278) + 29210 * r279
      + 29210 * r283 + 520350 * (-r295)
      + 215910 * (-r296) + 53124 * (-r297)
      + 18846 * r298 + 18846 * r299
      + 125094 * (-r302) + 71970 * r303
      + 40358 * r320 + 93482 * r323
      + 48766 * r338 + 101890 * r345
      + 18846 * r356 + 71970 * (-r357)
      + 71970 * (-r374) + 18846 * r375
      + 53124 * (-r393) + 53124 * (-r411)
      + 52738 * r428 + 34842 * (-r429)
      + 71970 * (-r446) + 18846 * r447
      + 53124 * (-r465) + 53124 * (-r483)
      + 52738 * r500 + 34842 * (-r501)
      + 18846 * (-r518) + 71970 * r519
      + 53124 * (-r536) + 53124 * (-r554)
      + 18846 * r572 + 71970 * (-r573)
      + 2436708 * (-r590) + 5073828 * r595
      + 721386 * r596 + 679722 * r597
      + 137142 * r598 + 4443948 * r600
      + 674610 * r601 + 632946 * r602
      + 101142 * r603 + 431820 * r604
      + 2354184 * r608 + 484167 * r609
      + 417516 * r610 + 283902 * r612
      + 283902 * r615 + 4867728 * r619
      + 575196 * r620 + 575196 * r621
      + 181068 * r622 + 5436144 * r624
      + 777687 * r625 + 711036 * r626
      + 146760 * r627 + 362670 * r628
      + 375282 * r631 + 4867728 * r635
      + 575196 * r636 + 575196 * r637
      + 181068 * r638 + 4975362 * r640
      + 815946 * r641 + 895632 * r642
      + 6063186 * r645 + 721386 * r646
      + 679722 * r647 + 215910 * r648
      + 6063186 * r650 + 721386 * r651
      + 679722 * r652 + 215910 * r653
      + 431820 * r654 + 217563 * r657
      + 217563 * r660 + 435126 * r662
      + 342099 * r668 + 93027 * r669
      + 293058 * r672 + 142068 * r673
      + 423150 * r677 + 11976 * r678
      + 61017 * r682 + 179268 * r683
      + 194841 * r684 + 73629 * r688
      + 166656 * r689 + 194841 * r690
      + 435126 * r692 + 91380 * r700
      + 23388 * r702 + 67992 * r704
      + 12612 * r706 + 78768 * r707
      + 91380 * r711 + 15996 * r791
      + 15996 * r792 + 53688 * r798
      + 53688 * r801 + 53688 * r814
      + 53688 * r817 + 15996 * r839
      + 15996 * r840 + 93482 * r842
      + 101890 * r844 + 6073 * r847
      + 71020 * r848 + 6073 * r851
      + 71020 * r852 + 106248 * r854
      + 443815 * upper3 + 432949 * upper5
      + 432949 * upper6 + 511717 * upper9
      + 524329 * upper10 + 378691 * upper15
      + 504888 * upper16 + 60381 * lower35
      + 119260 * lower67 + 85368 * lower69
      + 85368 * lower70 + 85368 * lower73
      + 85368 * lower74 + 124003 * lower79
      + 143940 * lower160 + 143940 * lower161
      + 106248 * lower162 + 106248 * lower163
      + 50458 * lower165 + 12766 * lower166
      + 12766 * lower167 + 42050 * lower168
      + 4358 * lower170 + 4358 * lower171
      + 143940 * lower176 + 143940 * lower177
      + 19232 * lower188 + 19232 * lower189
      + 19232 * lower190 + 19232 * lower191
      + 143940 * lower192 + 143940 * lower193
      + 19232 * lower204 + 19232 * lower205
      + 19232 * lower206 + 19232 * lower207
      + 37692 * lower208 + 37692 * lower209
      + 143940 * lower213 + 106248 * lower214
      + 106248 * lower215 + 143940 * lower216
      + 106248 * lower218 + 106248 * lower219
      + 131046 * lower224 + 1615590 * lower226
      + 1073010 * lower227 + 530430 * lower228
      + 124992 * lower229 + 1031346 * lower231
      + 488766 * lower232 + 447102 * lower233
      + 1619262 * lower236 + 1087458 * lower237
      + 555654 * lower238 + 124992 * lower239
      + 1045794 * lower241 + 513990 * lower242
      + 472326 * lower243 + 1452501 * lower246
      + 1034985 * lower247 + 617469 * lower248
      + 199953 * lower249 + 968334 * lower251
      + 550818 * lower252 + 484167 * lower253
      + 1001316 * lower256 + 607188 * lower257
      + 213060 * lower258 + 607188 * lower261
      + 213060 * lower262 + 213060 * lower263
      + 1746021 * lower266 + 1181745 * lower267
      + 617469 * lower268 + 199953 * lower269
      + 1115094 * lower271 + 550818 * lower272
      + 484167 * lower273 + 1001316 * lower276
      + 607188 * lower277 + 213060 * lower278
      + 607188 * lower281 + 213060 * lower282
      + 213060 * lower283 + 3263784 * lower286
      + 2368152 * lower287 + 1472520 * lower288
      + 576888 * lower289 + 2447838 * lower291
      + 1552206 * lower292 + 1631892 * lower293
      + 815946 * lower294 + 1423428 * lower296
      + 959616 * lower297 + 495804 * lower298
      + 247902 * lower299 + 917952 * lower301
      + 454140 * lower302 + 412476 * lower303
      + 122910 * lower304 + 1423428 * lower306
      + 959616 * lower307 + 495804 * lower308
      + 247902 * lower309 + 917952 * lower311
      + 454140 * lower312 + 412476 * lower313
      + 122910 * lower314
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
