/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch10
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

private abbrev L071 (c : Bool) : Finset Mask := if c then {3, 5, 7, 9, 11, 14} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_9_11_14 {K : Counts}
    (h : Admissible K L071) (hb : ProbeBounds K) : False := by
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
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r40 := edge_target h false 1 3
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r72 := edge_target h false 3 2
  have r76 := edge_target h false 3 3
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r99 := edge_source h false 5 0
  have r111 := edge_source h false 5 3
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r118 := edge_target h false 6 0
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r147 := edge_source h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r171 := edge_source h false 9 0
  have r179 := edge_source h false 9 2
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r190 := edge_target h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r212 := edge_target h false 11 1
  have r215 := edge_source h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r247 := edge_source h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r261 := edge_source h false 14 0
  have r265 := edge_source h false 14 1
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
  have r288 := edge_target h false 15 2
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
  have r302 := chosen_degree h true 0
  have r308 := edge_source h true 0 1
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
  have r408 := edge_target h true 5 3
  have r411 := chosen_degree h true 6
  have r412 := opposite_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r448 := chosen_degree h true 8
  have r449 := opposite_degree h true 8
  have r466 := chosen_degree h true 9
  have r467 := opposite_degree h true 9
  have r477 := edge_target h true 9 2
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r521 := chosen_degree h true 12
  have r522 := opposite_degree h true 12
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r557 := chosen_degree h true 14
  have r558 := opposite_degree h true 14
  have r564 := edge_target h true 14 1
  have r575 := chosen_degree h true 15
  have r576 := opposite_degree h true 15
  have r581 := edge_source h true 15 1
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
  have r615 := total_cap h 5
  have r619 := mixed_one_hot h 6 (by decide)
  have r620 := mixed_chosen h false 6 (by decide)
  have r621 := mixed_chosen h true 6 (by decide)
  have r622 := mixed_opposite_cap h 6 (by decide)
  have r623 := total_cap h 7
  have r627 := mixed_one_hot h 8 (by decide)
  have r628 := mixed_chosen h false 8 (by decide)
  have r629 := mixed_chosen h true 8 (by decide)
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
  have r648 := mixed_one_hot h 13 (by decide)
  have r649 := mixed_chosen h false 13 (by decide)
  have r650 := mixed_chosen h true 13 (by decide)
  have r651 := mixed_opposite_cap h 13 (by decide)
  have r652 := total_cap h 14
  have r653 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r656 := mixed_one_hot h 15 (by decide)
  have r657 := mixed_chosen h false 15 (by decide)
  have r658 := mixed_chosen h true 15 (by decide)
  have r659 := mixed_opposite_cap h 15 (by decide)
  have r660 := exposure_link false 0 3 (pure := L071) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 1 (pure := L071) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L071) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 1 (pure := L071) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L071) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 0 (pure := L071) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 3 (pure := L071) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 7 0 (pure := L071) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 9 0 (pure := L071) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 2 (pure := L071) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 11 0 (pure := L071) (K := K) (by decide) (by decide)
  have r680 := exposure_link true 11 2 (pure := L071) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 14 1 (pure := L071) (K := K) (by decide) (by decide)
  have r685 := exposure_link true 14 0 (pure := L071) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 9), (true, 11), (true, 14)}
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r693 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r695 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 9 8 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r698 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r794 := edge_overlap h true 7 2
  have r811 := edge_overlap h true 11 3
  have r820 := edge_overlap h true 14 0
  have r829 := mixed_free_selector h true 1 (by decide)
  have r830 := mixed_free_selector h false 2 (by decide)
  have r831 := mixed_free_selector h true 2 (by decide)
  have r833 := mixed_free_selector h true 4 (by decide)
  have r837 := mixed_free_selector h true 8 (by decide)
  have r841 := mixed_free_selector h true 12 (by decide)
  have r843 := mixed_free_selector h true 13 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper260 := mix_upper (K := K) (pure := L071) 6 1 5
  have upper280 := mix_upper (K := K) (pure := L071) 10 1 5
  have lower35 := eval_nonneg (K := K) (pure := L071) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L071) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L071) (.opposite false 7)
  have lower41 := eval_nonneg (K := K) (pure := L071) (.opposite false 9)
  have lower43 := eval_nonneg (K := K) (pure := L071) (.opposite false 11)
  have lower48 := eval_nonneg (K := K) (pure := L071) (.opposite true 0)
  have lower67 := eval_nonneg (K := K) (pure := L071) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L071) (.free false 5)
  have lower71 := eval_nonneg (K := K) (pure := L071) (.free false 7)
  have lower73 := eval_nonneg (K := K) (pure := L071) (.free false 9)
  have lower75 := eval_nonneg (K := K) (pure := L071) (.free false 11)
  have lower78 := eval_nonneg (K := K) (pure := L071) (.free false 14)
  have lower105 := eval_nonneg (K := K) (pure := L071) (.edge false 2 1)
  have lower112 := eval_nonneg (K := K) (pure := L071) (.edge false 4 0)
  have lower113 := eval_nonneg (K := K) (pure := L071) (.edge false 4 1)
  have lower114 := eval_nonneg (K := K) (pure := L071) (.edge false 4 2)
  have lower128 := eval_nonneg (K := K) (pure := L071) (.edge false 8 0)
  have lower129 := eval_nonneg (K := K) (pure := L071) (.edge false 8 1)
  have lower131 := eval_nonneg (K := K) (pure := L071) (.edge false 8 3)
  have lower145 := eval_nonneg (K := K) (pure := L071) (.edge false 12 1)
  have lower160 := eval_nonneg (K := K) (pure := L071) (.edge true 0 0)
  have lower165 := eval_nonneg (K := K) (pure := L071) (.edge true 1 1)
  have lower168 := eval_nonneg (K := K) (pure := L071) (.edge true 2 0)
  have lower176 := eval_nonneg (K := K) (pure := L071) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L071) (.edge true 4 2)
  have lower179 := eval_nonneg (K := K) (pure := L071) (.edge true 4 3)
  have lower181 := eval_nonneg (K := K) (pure := L071) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L071) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L071) (.edge true 6 3)
  have lower192 := eval_nonneg (K := K) (pure := L071) (.edge true 8 0)
  have lower194 := eval_nonneg (K := K) (pure := L071) (.edge true 8 2)
  have lower195 := eval_nonneg (K := K) (pure := L071) (.edge true 8 3)
  have lower197 := eval_nonneg (K := K) (pure := L071) (.edge true 9 1)
  have lower200 := eval_nonneg (K := K) (pure := L071) (.edge true 10 0)
  have lower202 := eval_nonneg (K := K) (pure := L071) (.edge true 10 2)
  have lower208 := eval_nonneg (K := K) (pure := L071) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L071) (.edge true 12 1)
  have lower212 := eval_nonneg (K := K) (pure := L071) (.edge true 13 0)
  have lower214 := eval_nonneg (K := K) (pure := L071) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L071) (.edge true 13 3)
  have lower220 := eval_nonneg (K := K) (pure := L071) (.edge true 15 0)
  have lower222 := eval_nonneg (K := K) (pure := L071) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L071) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L071) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L071) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L071) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L071) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L071) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L071) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L071) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L071) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L071) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L071) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L071) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L071) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L071) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L071) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L071) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L071) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L071) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L071) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L071) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L071) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L071) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L071) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L071) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L071) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L071) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L071) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L071) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L071) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L071) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L071) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L071) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L071) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L071) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L071) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L071) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L071) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L071) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L071) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L071) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L071) (.mix 10 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L071) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L071) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L071) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L071) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L071) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L071) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L071) (.mix 12 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L071) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L071) (.mix 13 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L071) (.mix 13 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L071) (.mix 13 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L071) (.mix 13 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L071) (.mix 13 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L071) (.mix 13 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L071) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L071) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L071) (.mix 15 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L071) (.mix 15 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L071) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L071) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L071) (.mix 15 3 1)
  have lower317 := eval_nonneg (K := K) (pure := L071) (.exposure true 3)
  have lower319 := eval_nonneg (K := K) (pure := L071) (.exposure true 7)
  have lower322 := eval_nonneg (K := K) (pure := L071) (.exposure true 14)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r27 r32 r36 r40 r43 r44 r61 r62 r63 r72 r76 r79 r80 r99 r111 r115 r116 r118 r121 r125 r134 r135 r140 r144 r147 r151 r152 r171 r179 r187 r188 r190 r193 r201 r206 r207 r212 r215 r220 r223 r224 r233 r237 r241 r243 r244 r247 r252 r256 r259 r260 r261 r265 r277 r278 r280 r284 r288 r292 r295 r296 r297 r298 r299 r302 r308 r320 r321 r338 r339 r356 r357 r360 r364 r375 r376 r393 r394 r408 r411 r412 r429 r430 r448 r449 r466 r467 r477 r484 r485 r502 r503 r521 r522 r539 r540 r557 r558 r564 r575 r576 r581 r593 r598 r599 r600 r601 r603 r604 r605 r606 r607 r611 r612 r613 r615 r619 r620 r621 r622 r623 r627 r628 r629 r631 r635 r636 r637 r638 r639 r643 r644 r645 r646 r648 r649 r650 r651 r652 r653 r656 r657 r658 r659 r660 r662 r663 r665 r666 r669 r670 r672 r675 r677 r679 r680 r683 r685 r687 r692 r693 r695 r697 r698 r794 r811 r820 r829 r830 r831 r833 r837 r841 r843 upper3 upper5 upper7 upper9 upper11 upper14 upper16 upper260 upper280 lower35 lower37 lower39 lower41 lower43 lower48 lower67 lower69 lower71 lower73 lower75 lower78 lower105 lower112 lower113 lower114 lower128 lower129 lower131 lower145 lower160 lower165 lower168 lower176 lower178 lower179 lower181 lower184 lower187 lower192 lower194 lower195 lower197 lower200 lower202 lower208 lower209 lower212 lower214 lower215 lower220 lower222 lower223 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower317 lower319 lower322
  have hbad : (0 : ℤ) ≤ -889645667 := by
    linear_combination
      772715559 * (-r0) + 257312106 * (-r1)
      + 3397065 * r2 + 52149450 * (-r3)
      + 22175559 * (-r4) + 23998751 * (-r5)
      + 23998751 * (-r6) + 17141276 * r7
      + 13744211 * (-r8) + 45291975 * r10
      + 111093030 * r14 + 124082358 * r18
      + 124082358 * r22 + 27395816 * r25
      + 23998751 * (-r26) + 65801055 * r27
      + 41969583 * r32 + 51394567 * r36
      + 51394567 * r40 + 44547658 * (-r43)
      + 71776195 * r44 + 1823192 * r61
      + 7601792 * (-r62) + 125748837 * r63
      + 3646384 * r72 + 3646384 * r76
      + 79545266 * (-r79) + 82942331 * r80
      + 135091781 * r99 + 23998751 * r111
      + 17151842 * (-r115) + 20548907 * r116
      + 12822049 * r118 + 87966048 * r121
      + 78623104 * r125 + 22175559 * (-r134)
      + 72698357 * r135 + 22175559 * r140
      + 16396959 * r144 + 27119303 * r147
      + 79545266 * (-r151) + 82942331 * r152
      + 135091781 * r171 + 23998751 * r179
      + 17151842 * (-r187) + 20548907 * r188
      + 12822049 * r190 + 87966048 * r193
      + 78623104 * r201 + 22175559 * (-r206)
      + 72698357 * r207 + 22175559 * r212
      + 27119303 * r215 + 16396959 * r220
      + 52149450 * (-r223) + 55546515 * r224
      + 54791632 * r233 + 54791632 * r237
      + 3397065 * r241 + 17622084 * r243
      + 93470946 * r244 + 28693176 * r247
      + 27395816 * r252 + 27395816 * r256
      + 44547658 * (-r259) + 6846909 * (-r260)
      + 10722344 * r261 + 33174416 * r265
      + 276513 * r277 + 3120552 * r278
      + 45579054 * r280 + 22452072 * r284
      + 2099705 * r288 + 2099705 * r292
      + 657651357 * (-r295) + 260333973 * (-r296)
      + 42588834 * (-r297) + 52285065 * r298
      + 21556196 * (-r299) + 42588834 * (-r302)
      + 43112392 * r308 + 52285065 * r320
      + 9696231 * (-r321) + 21556196 * (-r338)
      + 64145030 * r339 + 73317703 * r356
      + 115906537 * (-r357) + 85177668 * r360
      + 85177668 * r364 + 43112392 * (-r375)
      + 42588834 * r376 + 9696231 * r393
      + 52285065 * (-r394) + 9658488 * r408
      + 64145030 * (-r411) + 21556196 * r412
      + 30728869 * r429 + 73317703 * (-r430)
      + 43112392 * (-r448) + 42588834 * r449
      + 9696231 * r466 + 52285065 * (-r467)
      + 9658488 * r477 + 64145030 * (-r484)
      + 21556196 * r485 + 30728869 * r502
      + 73317703 * (-r503) + 42588834 * (-r521)
      + 38095233 * r522 + 9172673 * r539
      + 37743 * (-r540) + 21556196 * (-r557)
      + 21032638 * (-r558) + 38095233 * r564
      + 11859965 * (-r575) + 30728869 * (-r576)
      + 9658488 * r581 + 2936171291 * (-r593)
      + 5834418984 * r598 + 689509572 * r599
      + 689509572 * r600 + 216988284 * r601
      + 6573106806 * r603 + 977852949 * r604
      + 977852949 * r605 + 153076551 * r606
      + 437698248 * r607 + 3632915079 * r611
      + 746216415 * r612 + 648049419 * r613
      + 251211900 * r615 + 6965446630 * r619
      + 990760237 * r620 + 850086447 * r621
      + 195665385 * r622 + 480287082 * r623
      + 3632915079 * r627 + 746216415 * r628
      + 648049419 * r629 + 284621697 * r631
      + 6965446630 * r635 + 990760237 * r636
      + 850086447 * r637 + 195665385 * r638
      + 480287082 * r639 + 7080270827 * r643
      + 1038747173 * r644 + 899703558 * r645
      + 184143507 * r646 + 7098069084 * r648
      + 808839624 * r649 + 785304630 * r650
      + 279764178 * r651 + 29113959 * r652
      + 294317928 * r653 + 6517888770 * r656
      + 771886020 * r657 + 702889740 * r658
      + 247950450 * r659 + 227352603 * r660
      + 416166843 * r662 + 227352603 * r663
      + 255533004 * r665 + 600205431 * r666
      + 746216415 * r669 + 124655634 * r670
      + 599429467 * r672 + 746216415 * r675
      + 124655634 * r677 + 599429467 * r679
      + 271442582 * r680 + 670460159 * r683
      + 4542538 * r685 + 870872049 * r687
      + 45396228 * r692 + 33409797 * r693
      + 132567471 * r695 + 132567471 * r697
      + 78806025 * r698 + 85177668 * r794
      + 85177668 * r811 + 104570130 * r820
      + 85177668 * r829 + 23831472 * r830
      + 85177668 * r831 + 42065276 * r833
      + 42065276 * r837 + 38095233 * r841
      + 51723764 * r843 + 455296572 * upper3
      + 348639655 * upper5 + 392246137 * upper7
      + 382049452 * upper9 + 392246137 * upper11
      + 332505478 * upper14 + 231440773 * upper16
      + 36734307 * upper260 + 36734307 * upper280
      + 82817265 * lower35 + 58911120 * lower37
      + 137880161 * lower39 + 58911120 * lower41
      + 137880161 * lower43 + 38210766 * lower48
      + 9175665 * lower67 + 3397065 * lower69
      + 25572624 * lower71 + 3397065 * lower73
      + 25572624 * lower75 + 54791632 * lower78
      + 36116310 * lower105 + 27395816 * lower112
      + 36820800 * lower113 + 69290726 * lower114
      + 27395816 * lower128 + 36820800 * lower129
      + 69290726 * lower131 + 36820800 * lower145
      + 104570130 * lower160 + 42065276 * lower165
      + 189747798 * lower168 + 147682522 * lower176
      + 43112392 * lower178 + 5017159 * lower179
      + 42065276 * lower181 + 189747798 * lower184
      + 85177668 * lower187 + 147682522 * lower192
      + 5017159 * lower194 + 43112392 * lower195
      + 42065276 * lower197 + 189747798 * lower200
      + 85177668 * lower202 + 94911642 * lower208
      + 42065276 * lower209 + 5017159 * lower212
      + 43112392 * lower214 + 43112392 * lower215
      + 85177668 * lower220 + 85177668 * lower222
      + 85177668 * lower223 + 259248890 * lower224
      + 1200575580 * lower226 + 728054292 * lower227
      + 255533004 * lower228 + 728054292 * lower231
      + 255533004 * lower232 + 255533004 * lower233
      + 2321252643 * lower236 + 1496476245 * lower237
      + 671699847 * lower238 + 1496476245 * lower241
      + 671699847 * lower242 + 671699847 * lower243
      + 2238649245 * lower246 + 1590599826 * lower247
      + 942550407 * lower248 + 294500988 * lower249
      + 1492432830 * lower251 + 844383411 * lower252
      + 746216415 * lower253 + 2189619171 * lower256
      + 1535198109 * lower257 + 880777047 * lower258
      + 422021370 * lower259 + 1394524319 * lower261
      + 740103257 * lower262 + 599429467 * lower263
      + 2238649245 * lower266 + 1590599826 * lower267
      + 942550407 * lower268 + 294500988 * lower269
      + 1492432830 * lower271 + 844383411 * lower272
      + 746216415 * lower273 + 2189619171 * lower276
      + 1535198109 * lower277 + 880777047 * lower278
      + 422021370 * lower279 + 1394524319 * lower281
      + 740103257 * lower282 + 599429467 * lower283
      + 2379667491 * lower286 + 1664107440 * lower287
      + 948547389 * lower288 + 417130845 * lower289
      + 1525063825 * lower291 + 809503774 * lower292
      + 670460159 * lower293 + 1307462160 * lower296
      + 801921708 * lower297 + 296381256 * lower298
      + 70604982 * lower299 + 778386714 * lower301
      + 272846262 * lower302 + 249311268 * lower303
      + 1323856260 * lower306 + 868916970 * lower307
      + 413977680 * lower308 + 206988840 * lower309
      + 799920690 * lower311 + 344981400 * lower312
      + 275985120 * lower313 + 15133614 * lower317
      + 271442582 * lower319 + 195869352 * lower322
  omega

private abbrev L072 (c : Bool) : Finset Mask := if c then {3, 5, 10, 13, 14, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_10_13_14_15 {K : Counts}
    (h : Admissible K L072) (hb : ProbeBounds K) : False := by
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
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r97 := chosen_degree h false 5
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r148 := edge_target h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r211 := edge_source h false 11 1
  have r212 := edge_target h false 11 1
  have r216 := edge_target h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r226 := edge_target h false 12 0
  have r230 := edge_target h false 12 1
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r251 := edge_source h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r270 := edge_target h false 14 2
  have r273 := edge_source h false 14 3
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r320 := chosen_degree h true 1
  have r338 := chosen_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r395 := edge_target h true 5 0
  have r403 := edge_target h true 5 2
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r465 := opposite_degree h true 9
  have r482 := chosen_degree h true 10
  have r483 := opposite_degree h true 10
  have r489 := edge_target h true 10 1
  have r497 := edge_target h true 10 3
  have r500 := chosen_degree h true 11
  have r501 := opposite_degree h true 11
  have r518 := chosen_degree h true 12
  have r519 := opposite_degree h true 12
  have r536 := chosen_degree h true 13
  have r537 := opposite_degree h true 13
  have r540 := edge_target h true 13 0
  have r548 := edge_target h true 13 2
  have r555 := chosen_degree h true 14
  have r556 := opposite_degree h true 14
  have r563 := edge_target h true 14 1
  have r571 := edge_target h true 14 3
  have r574 := chosen_degree h true 15
  have r575 := opposite_degree h true 15
  have r586 := edge_target h true 15 2
  have r590 := edge_target h true 15 3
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
  have r638 := total_cap h 10
  have r642 := mixed_one_hot h 11 (by decide)
  have r643 := mixed_chosen h false 11 (by decide)
  have r644 := mixed_chosen h true 11 (by decide)
  have r645 := mixed_opposite_cap h 11 (by decide)
  have r647 := mixed_one_hot h 12 (by decide)
  have r648 := mixed_chosen h false 12 (by decide)
  have r649 := mixed_chosen h true 12 (by decide)
  have r650 := mixed_opposite_cap h 12 (by decide)
  have r651 := total_cap h 13
  have r654 := total_cap h 14
  have r657 := total_cap h 15
  have r660 := exposure_link false 0 3 (pure := L072) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 0 (pure := L072) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 1 (pure := L072) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 2 (pure := L072) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 1 (pure := L072) (K := K) (by decide) (by decide)
  have r666 := exposure_link true 3 0 (pure := L072) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 2 (pure := L072) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 5 0 (pure := L072) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 10 1 (pure := L072) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 10 3 (pure := L072) (K := K) (by decide) (by decide)
  have r678 := exposure_link true 13 2 (pure := L072) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 14 1 (pure := L072) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 14 3 (pure := L072) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 10), (true, 13), (true, 14), (true, 15)}
  have r691 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r695 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r699 := (midpoint_caps h 0 10 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r778 := edge_overlap h true 3 2
  have r779 := edge_overlap h true 3 3
  have r787 := edge_overlap h true 5 3
  have r806 := edge_overlap h true 10 2
  have r817 := edge_overlap h true 13 1
  have r820 := edge_overlap h true 14 0
  have r824 := edge_overlap h true 15 0
  have r825 := edge_overlap h true 15 1
  have r829 := mixed_free_selector h true 1 (by decide)
  have r831 := mixed_free_selector h true 2 (by decide)
  have r833 := mixed_free_selector h true 4 (by decide)
  have r835 := mixed_free_selector h true 6 (by decide)
  have r837 := mixed_free_selector h true 7 (by decide)
  have r839 := mixed_free_selector h true 8 (by decide)
  have r841 := mixed_free_selector h true 9 (by decide)
  have r843 := mixed_free_selector h true 11 (by decide)
  have r845 := mixed_free_selector h true 12 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L072) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L072) (.opposite false 5)
  have lower42 := eval_nonneg (K := K) (pure := L072) (.opposite false 10)
  have lower45 := eval_nonneg (K := K) (pure := L072) (.opposite false 13)
  have lower46 := eval_nonneg (K := K) (pure := L072) (.opposite false 14)
  have lower47 := eval_nonneg (K := K) (pure := L072) (.opposite false 15)
  have lower67 := eval_nonneg (K := K) (pure := L072) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L072) (.free false 5)
  have lower74 := eval_nonneg (K := K) (pure := L072) (.free false 10)
  have lower77 := eval_nonneg (K := K) (pure := L072) (.free false 13)
  have lower78 := eval_nonneg (K := K) (pure := L072) (.free false 14)
  have lower79 := eval_nonneg (K := K) (pure := L072) (.free false 15)
  have lower100 := eval_nonneg (K := K) (pure := L072) (.edge false 1 0)
  have lower101 := eval_nonneg (K := K) (pure := L072) (.edge false 1 1)
  have lower102 := eval_nonneg (K := K) (pure := L072) (.edge false 1 2)
  have lower104 := eval_nonneg (K := K) (pure := L072) (.edge false 2 0)
  have lower105 := eval_nonneg (K := K) (pure := L072) (.edge false 2 1)
  have lower107 := eval_nonneg (K := K) (pure := L072) (.edge false 2 3)
  have lower112 := eval_nonneg (K := K) (pure := L072) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L072) (.edge false 4 2)
  have lower115 := eval_nonneg (K := K) (pure := L072) (.edge false 4 3)
  have lower129 := eval_nonneg (K := K) (pure := L072) (.edge false 8 1)
  have lower130 := eval_nonneg (K := K) (pure := L072) (.edge false 8 2)
  have lower131 := eval_nonneg (K := K) (pure := L072) (.edge false 8 3)
  have lower160 := eval_nonneg (K := K) (pure := L072) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L072) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L072) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L072) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L072) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L072) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L072) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L072) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L072) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L072) (.edge true 2 3)
  have lower176 := eval_nonneg (K := K) (pure := L072) (.edge true 4 0)
  have lower178 := eval_nonneg (K := K) (pure := L072) (.edge true 4 2)
  have lower184 := eval_nonneg (K := K) (pure := L072) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L072) (.edge true 6 3)
  have lower189 := eval_nonneg (K := K) (pure := L072) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L072) (.edge true 7 2)
  have lower191 := eval_nonneg (K := K) (pure := L072) (.edge true 7 3)
  have lower193 := eval_nonneg (K := K) (pure := L072) (.edge true 8 1)
  have lower195 := eval_nonneg (K := K) (pure := L072) (.edge true 8 3)
  have lower197 := eval_nonneg (K := K) (pure := L072) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L072) (.edge true 9 2)
  have lower204 := eval_nonneg (K := K) (pure := L072) (.edge true 11 0)
  have lower206 := eval_nonneg (K := K) (pure := L072) (.edge true 11 2)
  have lower207 := eval_nonneg (K := K) (pure := L072) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L072) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L072) (.edge true 12 1)
  have lower220 := eval_nonneg (K := K) (pure := L072) (.edge true 15 0)
  have lower221 := eval_nonneg (K := K) (pure := L072) (.edge true 15 1)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L072) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L072) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L072) (.mix 1 1 3)
  have lower229 := eval_nonneg (K := K) (pure := L072) (.mix 1 1 4)
  have lower231 := eval_nonneg (K := K) (pure := L072) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L072) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L072) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L072) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L072) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L072) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L072) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L072) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L072) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L072) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L072) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L072) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L072) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L072) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L072) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L072) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L072) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L072) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L072) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L072) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L072) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L072) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L072) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L072) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L072) (.mix 7 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L072) (.mix 7 1 2)
  have lower270 := eval_nonneg (K := K) (pure := L072) (.mix 7 1 5)
  have lower271 := eval_nonneg (K := K) (pure := L072) (.mix 7 2 1)
  have lower276 := eval_nonneg (K := K) (pure := L072) (.mix 8 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L072) (.mix 8 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L072) (.mix 8 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L072) (.mix 8 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L072) (.mix 8 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L072) (.mix 8 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L072) (.mix 8 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L072) (.mix 9 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L072) (.mix 9 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L072) (.mix 9 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L072) (.mix 9 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L072) (.mix 9 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L072) (.mix 9 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L072) (.mix 9 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L072) (.mix 11 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L072) (.mix 11 1 2)
  have lower300 := eval_nonneg (K := K) (pure := L072) (.mix 11 1 5)
  have lower301 := eval_nonneg (K := K) (pure := L072) (.mix 11 2 1)
  have lower306 := eval_nonneg (K := K) (pure := L072) (.mix 12 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L072) (.mix 12 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L072) (.mix 12 1 3)
  have lower310 := eval_nonneg (K := K) (pure := L072) (.mix 12 1 5)
  have lower311 := eval_nonneg (K := K) (pure := L072) (.mix 12 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L072) (.mix 12 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L072) (.mix 12 3 1)
  have lower320 := eval_nonneg (K := K) (pure := L072) (.exposure true 13)
  have lower321 := eval_nonneg (K := K) (pure := L072) (.exposure true 14)
  have lower322 := eval_nonneg (K := K) (pure := L072) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r43 r44 r63 r67 r79 r80 r97 r99 r107 r115 r116 r121 r125 r133 r134 r135 r136 r140 r144 r148 r151 r152 r169 r170 r171 r183 r187 r193 r201 r205 r206 r208 r211 r212 r216 r220 r223 r224 r226 r230 r233 r237 r241 r251 r256 r259 r270 r273 r278 r280 r284 r295 r296 r297 r298 r299 r302 r303 r320 r338 r356 r357 r374 r375 r392 r393 r395 r403 r411 r428 r429 r446 r447 r465 r482 r483 r489 r497 r500 r501 r518 r519 r536 r537 r540 r548 r555 r556 r563 r571 r574 r575 r586 r590 r593 r598 r599 r600 r601 r603 r604 r605 r606 r607 r611 r612 r613 r614 r615 r619 r620 r621 r622 r624 r625 r626 r627 r629 r630 r631 r632 r634 r635 r636 r637 r638 r642 r643 r644 r645 r647 r648 r649 r650 r651 r654 r657 r660 r661 r662 r663 r665 r666 r670 r671 r674 r675 r678 r681 r682 r687 r691 r695 r699 r778 r779 r787 r806 r817 r820 r824 r825 r829 r831 r833 r835 r837 r839 r841 r843 r845 upper3 upper5 upper10 upper13 upper14 upper15 upper16 lower35 lower37 lower42 lower45 lower46 lower47 lower67 lower69 lower74 lower77 lower78 lower79 lower100 lower101 lower102 lower104 lower105 lower107 lower112 lower114 lower115 lower129 lower130 lower131 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower168 lower169 lower171 lower176 lower178 lower184 lower187 lower189 lower190 lower191 lower193 lower195 lower197 lower198 lower204 lower206 lower207 lower208 lower209 lower220 lower221 lower224 lower226 lower227 lower228 lower229 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower270 lower271 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower300 lower301 lower306 lower307 lower308 lower310 lower311 lower312 lower313 lower320 lower321 lower322
  have hbad : (0 : ℤ) ≤ -17807436 := by
    linear_combination
      55106940 * (-r0) + 25120104 * (-r1)
      + 584778 * r2 + 892032 * (-r3)
      + 892032 * (-r4) + 446016 * (-r5)
      + 446016 * (-r6) + 930600 * r7
      + 345822 * (-r8) + 3884220 * r10
      + 3884220 * r14 + 3884220 * r18
      + 3884220 * r22 + 1476810 * (-r25)
      + 2061588 * r26 + 1476810 * (-r43)
      + 2061588 * r44 + 2953620 * r63
      + 2953620 * r67 + 1922826 * (-r79)
      + 2507604 * r80 + 446016 * (-r97)
      + 2953620 * r99 + 2061588 * r107
      + 446016 * (-r115) + 1030794 * r116
      + 2953620 * r121 + 2061588 * r125
      + 1030794 * r133 + 446016 * (-r134)
      + 901746 * r135 + 2051874 * r136
      + 1922826 * r140 + 1476810 * r144
      + 160257 * r148 + 1922826 * (-r151)
      + 2507604 * r152 + 446016 * (-r169)
      + 1030794 * r170 + 2953620 * r171
      + 2061588 * r183 + 446016 * (-r187)
      + 2953620 * r193 + 2061588 * r201
      + 1030794 * r205 + 446016 * (-r206)
      + 1922826 * r208 + 901746 * r211
      + 2051874 * r212 + 160257 * r216
      + 1476810 * r220 + 1901331 * r223
      + 1316553 * (-r224) + 2793363 * r226
      + 2793363 * r230 + 4854951 * r233
      + 4854951 * r237 + 424521 * r241
      + 1901331 * r251 + 870537 * r256
      + 424521 * r259 + 870537 * r270
      + 1901331 * r273 + 1316553 * (-r278)
      + 892032 * r280 + 892032 * r284
      + 51187089 * (-r295) + 20471313 * (-r296)
      + 2478636 * (-r297) + 446016 * r298
      + 446016 * r299 + 583217 * (-r302)
      + 1895419 * (-r303) + 609300 * (-r320)
      + 609300 * (-r338) + 446016 * r356
      + 2924652 * (-r357) + 163284 * (-r374)
      + 446016 * r375 + 2348247 * r392
      + 4826883 * (-r393) + 2348247 * r395
      + 2348247 * r403 + 609300 * r411
      + 163284 * (-r428) + 1902231 * (-r429)
      + 163284 * (-r446) + 446016 * r447
      + 609300 * r465 + 2348247 * r482
      + 4826883 * (-r483) + 2348247 * r489
      + 2348247 * r497 + 163284 * (-r500)
      + 1902231 * (-r501) + 446016 * (-r518)
      + 163284 * r519 + 4826883 * r536
      + 7305519 * (-r537) + 4544151 * r540
      + 5436183 * r548 + 4826883 * r555
      + 7305519 * (-r556) + 4544151 * r563
      + 5436183 * r571 + 3638592 * r574
      + 6117228 * (-r575) + 1736361 * r586
      + 1736361 * r590 + 226476354 * (-r593)
      + 547787637 * r598 + 59537370 * r599
      + 58622997 * r600 + 22819560 * r601
      + 87374061 * r603 + 15688458 * r604
      + 14774085 * r605 + 895104 * r606
      + 11553927 * r607 + 450863955 * r611
      + 52409190 * r612 + 51494817 * r613
      + 17248398 * r614 + 30718848 * r615
      + 571167237 * r619 + 61460196 * r620
      + 60450897 * r621 + 24079596 * r622
      + 555621192 * r624 + 52916304 * r625
      + 52916304 * r626 + 26458152 * r627
      + 539759349 * r629 + 60875418 * r630
      + 59961045 * r631 + 21481512 * r632
      + 571167237 * r634 + 61460196 * r635
      + 60450897 * r636 + 24079596 * r637
      + 30718848 * r638 + 555621192 * r642
      + 52916304 * r643 + 52916304 * r644
      + 26458152 * r645 + 615331638 * r647
      + 59112849 * r648 + 59112849 * r649
      + 29069763 * r650 + 34970079 * r651
      + 34970079 * r654 + 35350275 * r657
      + 5970798 * r660 + 4632750 * r661
      + 4632750 * r662 + 5970798 * r663
      + 10603548 * r665 + 10603548 * r666
      + 3294702 * r670 + 17912394 * r671
      + 17912394 * r674 + 3294702 * r675
      + 13301004 * r678 + 973323 * r681
      + 13301004 * r682 + 21207096 * r687
      + 17691342 * r691 + 4233114 * r695
      + 4233114 * r699 + 1456215 * r778
      + 1456215 * r779 + 4957272 * r787
      + 4957272 * r806 + 1736361 * r817
      + 1736361 * r820 + 2460519 * r824
      + 2460519 * r825 + 1869336 * r829
      + 1869336 * r831 + 2761368 * r833
      + 3087936 * r835 + 413121 * r837
      + 2761368 * r839 + 3087936 * r841
      + 413121 * r843 + 2195904 * r845
      + 14077569 * upper3 + 22275120 * upper5
      + 22275120 * upper10 + 20764629 * upper13
      + 20764629 * upper14 + 19756665 * upper15
      + 621600 * upper16 + 1171545 * lower35
      + 7038495 * lower37 + 7038495 * lower42
      + 6164580 * lower45 + 6164580 * lower46
      + 5959998 * lower47 + 584778 * lower67
      + 1030794 * lower69 + 1030794 * lower74
      + 160257 * lower77 + 160257 * lower78
      + 1901331 * lower79 + 930600 * lower100
      + 584778 * lower101 + 1030794 * lower102
      + 584778 * lower104 + 930600 * lower105
      + 1030794 * lower107 + 1030794 * lower112
      + 1822632 * lower114 + 2793363 * lower115
      + 1030794 * lower129 + 2793363 * lower130
      + 1822632 * lower131 + 1029233 * lower160
      + 1029233 * lower161 + 137201 * lower162
      + 137201 * lower163 + 2950735 * lower164
      + 3979968 * lower165 + 5436183 * lower166
      + 3979968 * lower168 + 2950735 * lower169
      + 5436183 * lower171 + 5436183 * lower176
      + 2058703 * lower178 + 2348247 * lower184
      + 7305519 * lower187 + 5436183 * lower189
      + 3087936 * lower190 + 6280512 * lower191
      + 5436183 * lower193 + 2058703 * lower195
      + 2348247 * lower197 + 7305519 * lower198
      + 5436183 * lower204 + 6280512 * lower206
      + 3087936 * lower207 + 8197551 * lower208
      + 8197551 * lower209 + 1652424 * lower220
      + 1652424 * lower221 + 13956984 * lower224
      + 87333870 * lower226 + 51530433 * lower227
      + 15726996 * lower228 + 2743119 * lower229
      + 50616060 * lower231 + 14812623 * lower232
      + 13898250 * lower233 + 43484958 * lower236
      + 29605977 * lower237 + 15726996 * lower238
      + 2743119 * lower239 + 28691604 * lower241
      + 14812623 * lower242 + 13898250 * lower243
      + 88233978 * lower246 + 53987559 * lower247
      + 19741140 * lower248 + 2743119 * lower249
      + 53073186 * lower251 + 18826767 * lower252
      + 17912394 * lower253 + 88062204 * lower256
      + 51690903 * lower257 + 15319602 * lower258
      + 3027897 * lower259 + 50681604 * lower261
      + 14310303 * lower262 + 13301004 * lower263
      + 52916304 * lower266 + 26458152 * lower267
      + 1239363 * lower270 + 26458152 * lower271
      + 96700206 * lower276 + 58220673 * lower277
      + 19741140 * lower278 + 2743119 * lower279
      + 57306300 * lower281 + 18826767 * lower282
      + 17912394 * lower283 + 88062204 * lower286
      + 51690903 * lower287 + 15319602 * lower288
      + 3027897 * lower289 + 50681604 * lower291
      + 14310303 * lower292 + 13301004 * lower293
      + 52916304 * lower296 + 26458152 * lower297
      + 1239363 * lower300 + 26458152 * lower301
      + 61059495 * lower306 + 31016409 * lower307
      + 973323 * lower308 + 5614389 * lower310
      + 31016409 * lower311 + 973323 * lower312
      + 973323 * lower313 + 7906092 * lower320
      + 6932769 * lower321 + 21207096 * lower322
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
