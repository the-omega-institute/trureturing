/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch14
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

private abbrev L093 (c : Bool) : Finset Mask := if c then {3, 5, 6, 9, 11, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_9_11_15 {K : Counts}
    (h : Admissible K L093) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r2 := free_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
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
  have r49 := edge_source h false 2 1
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r76 := edge_target h false 3 3
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r86 := edge_target h false 4 1
  have r93 := edge_source h false 4 3
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r103 := edge_source h false 5 1
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r129 := edge_source h false 6 3
  have r133 := chosen_degree h false 7
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r144 := edge_target h false 7 2
  have r148 := edge_target h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r157 := edge_source h false 8 1
  have r158 := edge_target h false 8 1
  have r161 := edge_source h false 8 2
  have r169 := chosen_degree h false 9
  have r171 := edge_source h false 9 0
  have r176 := edge_target h false 9 1
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r207 := edge_source h false 11 0
  have r212 := edge_target h false 11 1
  have r216 := edge_target h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r230 := edge_target h false 12 1
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r248 := edge_target h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r265 := edge_source h false 14 1
  have r269 := edge_source h false 14 2
  have r270 := edge_target h false 14 2
  have r279 := edge_source h false 15 0
  have r283 := edge_source h false 15 1
  have r291 := edge_source h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r302 := chosen_degree h true 0
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r446 := chosen_degree h true 8
  have r447 := opposite_degree h true 8
  have r464 := chosen_degree h true 9
  have r465 := opposite_degree h true 9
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
  have r655 := total_cap h 15
  have r658 := exposure_link false 0 3 (pure := L093) (K := K) (by decide) (by decide)
  have r660 := exposure_link false 0 1 (pure := L093) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 2 (pure := L093) (K := K) (by decide) (by decide)
  have r664 := exposure_link true 3 0 (pure := L093) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 2 (pure := L093) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 5 2 (pure := L093) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 0 (pure := L093) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 3 (pure := L093) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 6 2 (pure := L093) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 1 (pure := L093) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 6 3 (pure := L093) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 0 (pure := L093) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 9 2 (pure := L093) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 11 0 (pure := L093) (K := K) (by decide) (by decide)
  have r684 := exposure_link true 15 0 (pure := L093) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 9), (true, 11), (true, 15)}
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r697 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r699 := (midpoint_caps h 0 6 4 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r783 := edge_overlap h true 3 3
  have r792 := edge_overlap h true 6 0
  have r805 := edge_overlap h true 9 1
  have r830 := edge_overlap h true 15 2
  have r833 := mixed_free_selector h true 1 (by decide)
  have r835 := mixed_free_selector h true 2 (by decide)
  have r837 := mixed_free_selector h true 4 (by decide)
  have r838 := mixed_free_selector h false 7 (by decide)
  have r839 := mixed_free_selector h true 7 (by decide)
  have r841 := mixed_free_selector h true 8 (by decide)
  have r843 := mixed_free_selector h true 10 (by decide)
  have r845 := mixed_free_selector h true 12 (by decide)
  have r847 := mixed_free_selector h true 13 (by decide)
  have r849 := mixed_free_selector h true 14 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper304 := mix_upper (K := K) (pure := L093) 13 4 1
  have lower35 := eval_nonneg (K := K) (pure := L093) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L093) (.opposite false 5)
  have lower41 := eval_nonneg (K := K) (pure := L093) (.opposite false 9)
  have lower43 := eval_nonneg (K := K) (pure := L093) (.opposite false 11)
  have lower47 := eval_nonneg (K := K) (pure := L093) (.opposite false 15)
  have lower67 := eval_nonneg (K := K) (pure := L093) (.free false 3)
  have lower69 := eval_nonneg (K := K) (pure := L093) (.free false 5)
  have lower70 := eval_nonneg (K := K) (pure := L093) (.free false 6)
  have lower79 := eval_nonneg (K := K) (pure := L093) (.free false 15)
  have lower104 := eval_nonneg (K := K) (pure := L093) (.edge false 2 0)
  have lower106 := eval_nonneg (K := K) (pure := L093) (.edge false 2 2)
  have lower114 := eval_nonneg (K := K) (pure := L093) (.edge false 4 2)
  have lower119 := eval_nonneg (K := K) (pure := L093) (.edge false 5 3)
  have lower128 := eval_nonneg (K := K) (pure := L093) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L093) (.edge false 8 3)
  have lower134 := eval_nonneg (K := K) (pure := L093) (.edge false 9 2)
  have lower136 := eval_nonneg (K := K) (pure := L093) (.edge false 10 0)
  have lower144 := eval_nonneg (K := K) (pure := L093) (.edge false 12 0)
  have lower152 := eval_nonneg (K := K) (pure := L093) (.edge false 14 0)
  have lower160 := eval_nonneg (K := K) (pure := L093) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L093) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L093) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L093) (.edge true 0 3)
  have lower165 := eval_nonneg (K := K) (pure := L093) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L093) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L093) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L093) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L093) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L093) (.edge true 2 2)
  have lower175 := eval_nonneg (K := K) (pure := L093) (.edge true 3 3)
  have lower176 := eval_nonneg (K := K) (pure := L093) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L093) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L093) (.edge true 4 2)
  have lower188 := eval_nonneg (K := K) (pure := L093) (.edge true 7 0)
  have lower189 := eval_nonneg (K := K) (pure := L093) (.edge true 7 1)
  have lower190 := eval_nonneg (K := K) (pure := L093) (.edge true 7 2)
  have lower191 := eval_nonneg (K := K) (pure := L093) (.edge true 7 3)
  have lower192 := eval_nonneg (K := K) (pure := L093) (.edge true 8 0)
  have lower195 := eval_nonneg (K := K) (pure := L093) (.edge true 8 3)
  have lower197 := eval_nonneg (K := K) (pure := L093) (.edge true 9 1)
  have lower200 := eval_nonneg (K := K) (pure := L093) (.edge true 10 0)
  have lower208 := eval_nonneg (K := K) (pure := L093) (.edge true 12 0)
  have lower213 := eval_nonneg (K := K) (pure := L093) (.edge true 13 1)
  have lower214 := eval_nonneg (K := K) (pure := L093) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L093) (.edge true 13 3)
  have lower216 := eval_nonneg (K := K) (pure := L093) (.edge true 14 0)
  have lower219 := eval_nonneg (K := K) (pure := L093) (.edge true 14 3)
  have lower222 := eval_nonneg (K := K) (pure := L093) (.edge true 15 2)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L093) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L093) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L093) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L093) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L093) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L093) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L093) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L093) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L093) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L093) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L093) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L093) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L093) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L093) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L093) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L093) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L093) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L093) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L093) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L093) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L093) (.mix 7 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L093) (.mix 7 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L093) (.mix 7 1 3)
  have lower261 := eval_nonneg (K := K) (pure := L093) (.mix 7 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L093) (.mix 7 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L093) (.mix 7 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L093) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L093) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L093) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L093) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L093) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L093) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L093) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L093) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L093) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L093) (.mix 10 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L093) (.mix 10 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L093) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L093) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L093) (.mix 10 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L093) (.mix 10 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L093) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L093) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L093) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L093) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L093) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L093) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L093) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L093) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L093) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L093) (.mix 13 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L093) (.mix 13 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L093) (.mix 13 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L093) (.mix 13 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L093) (.mix 13 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L093) (.mix 13 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L093) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L093) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L093) (.mix 14 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L093) (.mix 14 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L093) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L093) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L093) (.mix 14 3 1)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r4 r6 r7 r8 r10 r14 r18 r22 r25 r26 r27 r32 r36 r40 r43 r44 r49 r63 r67 r76 r79 r80 r86 r93 r97 r98 r99 r103 r115 r116 r121 r125 r129 r133 r136 r140 r144 r148 r151 r152 r157 r158 r161 r169 r171 r176 r183 r187 r188 r193 r201 r205 r207 r212 r216 r220 r223 r224 r230 r237 r241 r242 r243 r244 r248 r252 r256 r259 r260 r265 r269 r270 r279 r283 r291 r295 r296 r297 r298 r302 r320 r321 r338 r339 r356 r357 r374 r375 r392 r393 r410 r411 r428 r429 r446 r447 r464 r465 r482 r483 r500 r501 r504 r519 r520 r537 r538 r555 r556 r573 r574 r591 r596 r597 r598 r599 r601 r602 r603 r605 r609 r610 r611 r612 r613 r616 r620 r621 r622 r623 r625 r626 r627 r628 r629 r633 r634 r635 r636 r637 r641 r642 r643 r644 r646 r647 r648 r649 r651 r652 r653 r654 r655 r658 r660 r661 r664 r665 r667 r668 r669 r672 r673 r674 r677 r679 r681 r684 r687 r692 r697 r699 r783 r792 r805 r830 r833 r835 r837 r838 r839 r841 r843 r845 r847 r849 upper3 upper5 upper6 upper9 upper11 upper15 upper16 upper304 lower35 lower37 lower41 lower43 lower47 lower67 lower69 lower70 lower79 lower104 lower106 lower114 lower119 lower128 lower131 lower134 lower136 lower144 lower152 lower160 lower161 lower162 lower163 lower165 lower166 lower167 lower168 lower169 lower170 lower175 lower176 lower177 lower178 lower188 lower189 lower190 lower191 lower192 lower195 lower197 lower200 lower208 lower213 lower214 lower215 lower216 lower219 lower222 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower309 lower311 lower312 lower313
  have hbad : (0 : ℤ) ≤ -40407803 := by
    linear_combination
      25308498 * (-r0) + 6560334 * (-r1)
      + 550512 * r2 + 1039872 * (-r3)
      + 3799596 * (-r4) + 474066 * (-r6)
      + 1411970 * r7 + 861458 * (-r8)
      + 2087379 * r10 + 8612541 * r14
      + 2913147 * r18 + 3624246 * r22
      + 914975 * r25 + 364463 * (-r26)
      + 1093389 * r27 + 4714571 * r32
      + 825768 * r36 + 1389041 * r40
      + 2850463 * (-r43) + 3400975 * r44
      + 87675 * r49 + 4440847 * r63
      + 3435133 * r67 + 474066 * r76
      + 950665 * (-r79) + 1501177 * r80
      + 3650238 * r86 + 1812123 * r93
      + 364463 * r97 + 89207 * (-r98)
      + 2905512 * r99 + 4164059 * r103
      + 1039872 * (-r115) + 801307 * r116
      + 4260901 * r121 + 2361103 * r125
      + 1260079 * r129 + 888464 * r133
      + 2729643 * r136 + 4598853 * r140
      + 888464 * r144 + 1362530 * r148
      + 1187698 * (-r151) + 1738210 * r152
      + 1562170 * r157 + 3426125 * r158
      + 1101024 * r161 + 550512 * r169
      + 3328594 * r171 + 4350108 * r176
      + 660115 * r183 + 1825885 * (-r187)
      + 2376397 * r188 + 3711921 * r193
      + 2049156 * r201 + 550512 * r205
      + 3966781 * r207 + 4350108 * r212
      + 550512 * r216 + 1024578 * r220
      + 1738210 * (-r223) + 2288722 * r224
      + 3887271 * r230 + 237033 * r237
      + 1610768 * r241 + 1060256 * (-r242)
      + 4628424 * r243 + 310938 * r244
      + 5410364 * r248 + 1610768 * r252
      + 1995627 * r256 + 1275373 * (-r259)
      + 1825885 * r260 + 4812945 * r265
      + 442790 * r269 + 658234 * r270
      + 2865757 * r279 + 2739340 * r283
      + 474066 * r291 + 18687012 * (-r295)
      + 9144708 * (-r296) + 1855448 * (-r297)
      + 1590384 * r298 + 1855448 * (-r302)
      + 1590384 * r320 + 198798 * (-r321)
      + 3046534 * (-r338) + 1391586 * r339
      + 198798 * r356 + 2054246 * (-r357)
      + 3046534 * (-r374) + 1391586 * r375
      + 198798 * r392 + 2054246 * (-r393)
      + 1391586 * (-r410) + 463862 * (-r411)
      + 1855448 * r428 + 198798 * (-r429)
      + 3046534 * (-r446) + 1391586 * r447
      + 198798 * r464 + 2054246 * (-r465)
      + 1391586 * (-r482) + 3046534 * r483
      + 2054246 * r500 + 3909694 * (-r501)
      + 3510396 * r504 + 1391586 * (-r519)
      + 3046534 * r520 + 1456150 * (-r537)
      + 198798 * (-r538) + 3046534 * (-r555)
      + 1391586 * r556 + 198798 * r573
      + 2054246 * (-r574) + 91182016 * (-r591)
      + 194822040 * r596 + 23656962 * r597
      + 23656962 * r598 + 6957930 * r599
      + 114518862 * r601 + 24007662 * r602
      + 18488214 * r603 + 15307446 * r605
      + 115318110 * r609 + 21623100 * r610
      + 20078598 * r611 + 795192 * r612
      + 15307446 * r613 + 1391586 * r616
      + 190448484 * r620 + 23656962 * r621
      + 23656962 * r622 + 6560334 * r623
      + 209236708 * r625 + 31534786 * r626
      + 28428114 * r627 + 4969950 * r628
      + 15307446 * r629 + 224620350 * r633
      + 36547230 * r634 + 33392958 * r635
      + 3515502 * r636 + 12524274 * r637
      + 187239717 * r641 + 30760161 * r642
      + 33392958 * r643 + 5106 * r644
      + 230457846 * r646 + 25104618 * r647
      + 23656962 * r648 + 9741102 * r649
      + 220658972 * r651 + 34390352 * r652
      + 28428114 * r653 + 4969950 * r654
      + 15307446 * r655 + 8566698 * r658
      + 1328370 * r660 + 13253208 * r661
      + 13625838 * r664 + 9522438 * r665
      + 9741102 * r667 + 8568440 * r668
      + 4838734 * r669 + 10381824 * r672
      + 11464276 * r673 + 1302176 * r674
      + 21594886 * r677 + 1553390 * r679
      + 23148276 * r681 + 23148276 * r684
      + 23148276 * r687 + 2783172 * r692
      + 4969950 * r697 + 4174758 * r699
      + 2783172 * r783 + 3180768 * r792
      + 2783172 * r805 + 2783172 * r830
      + 3247034 * r833 + 200500 * r835
      + 200500 * r837 + 337952 * r838
      + 3512098 * r839 + 200500 * r841
      + 3510396 * r843 + 3510396 * r845
      + 200500 * r847 + 200500 * r849
      + 17877032 * upper3 + 15977234 * upper5
      + 16629195 * upper6 + 12338225 * upper9
      + 15099469 * upper11 + 16080215 * upper15
      + 5963940 * upper16 + 769710 * upper304
      + 2119499 * lower35 + 1059243 * lower37
      + 1397195 * lower41 + 1139766 * lower43
      + 1423706 * lower47 + 550512 * lower67
      + 275256 * lower69 + 789077 * lower70
      + 550512 * lower79 + 1810591 * lower104
      + 2049156 * lower106 + 1812123 * lower114
      + 221727 * lower119 + 147826 * lower128
      + 1575090 * lower131 + 509744 * lower134
      + 786013 * lower136 + 1758594 * lower144
      + 235501 * lower152 + 3644630 * lower160
      + 463862 * lower161 + 463862 * lower162
      + 463862 * lower163 + 463862 * lower165
      + 463862 * lower166 + 463862 * lower167
      + 6691164 * lower168 + 3046534 * lower169
      + 3510396 * lower170 + 927724 * lower175
      + 6691164 * lower176 + 3510396 * lower177
      + 3046534 * lower178 + 198798 * lower188
      + 198798 * lower189 + 198798 * lower190
      + 198798 * lower191 + 6691164 * lower192
      + 3046534 * lower195 + 927724 * lower197
      + 6891664 * lower200 + 3180768 * lower208
      + 3510396 * lower213 + 3510396 * lower214
      + 3510396 * lower215 + 6691164 * lower216
      + 3510396 * lower219 + 927724 * lower222
      + 6985454 * lower224 + 43139166 * lower226
      + 26440134 * lower227 + 9741102 * lower228
      + 26440134 * lower231 + 9741102 * lower232
      + 9741102 * lower233 + 72022986 * lower236
      + 53534772 * lower237 + 35046558 * lower238
      + 16558344 * lower239 + 48015324 * lower241
      + 29527110 * lower242 + 24007662 * lower243
      + 61688532 * lower246 + 42405126 * lower247
      + 23121720 * lower248 + 4633506 * lower249
      + 40860624 * lower251 + 21577218 * lower252
      + 20032716 * lower253 + 44729550 * lower256
      + 27632922 * lower257 + 10536294 * lower258
      + 27632922 * lower261 + 10536294 * lower262
      + 10536294 * lower263 + 74724558 * lower266
      + 51266394 * lower267 + 27808230 * lower268
      + 9320016 * lower269 + 48159722 * lower271
      + 24701558 * lower272 + 21594886 * lower273
      + 101947632 * lower276 + 72070176 * lower277
      + 42192720 * lower278 + 15830766 * lower279
      + 68915904 * lower281 + 39038448 * lower282
      + 35884176 * lower283 + 6367950 * lower284
      + 123010008 * lower286 + 89622156 * lower287
      + 56234304 * lower288 + 22851558 * lower289
      + 92254953 * lower291 + 58867101 * lower292
      + 61499898 * lower293 + 30749949 * lower294
      + 35579736 * lower296 + 21663876 * lower297
      + 7748016 * lower298 + 3573258 * lower299
      + 20216220 * lower301 + 6300360 * lower302
      + 4852704 * lower303 + 83291256 * lower306
      + 59833092 * lower307 + 36374928 * lower308
      + 17886714 * lower309 + 53870854 * lower311
      + 30412690 * lower312 + 24450452 * lower313
  omega

private abbrev L101 (c : Bool) : Finset Mask := if c then {3, 5, 7, 11, 14, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_11_14_15 {K : Counts}
    (h : Admissible K L101) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r2 := free_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r5 := edge_sum h false 2
  have r6 := edge_sum h false 3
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
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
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
  have r139 := edge_source h false 7 1
  have r140 := edge_target h false 7 1
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r190 := edge_target h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r211 := edge_source h false 11 1
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r241 := chosen_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r262 := edge_target h false 14 0
  have r265 := edge_source h false 14 1
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r283 := edge_source h false 15 1
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
  have r300 := edge_sum h true 2
  have r302 := chosen_degree h true 0
  have r312 := edge_source h true 0 2
  have r316 := edge_source h true 0 3
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r360 := edge_target h true 3 0
  have r375 := chosen_degree h true 4
  have r376 := opposite_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r411 := chosen_degree h true 6
  have r412 := opposite_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r433 := edge_target h true 7 0
  have r448 := chosen_degree h true 8
  have r449 := opposite_degree h true 8
  have r467 := opposite_degree h true 9
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r506 := edge_target h true 11 0
  have r510 := edge_target h true 11 1
  have r521 := chosen_degree h true 12
  have r522 := opposite_degree h true 12
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r557 := chosen_degree h true 14
  have r558 := opposite_degree h true 14
  have r568 := edge_target h true 14 2
  have r572 := edge_target h true 14 3
  have r575 := chosen_degree h true 15
  have r576 := opposite_degree h true 15
  have r579 := edge_target h true 15 0
  have r583 := edge_target h true 15 1
  have r587 := edge_target h true 15 2
  have r594 := direction_sum h
  have r599 := mixed_one_hot h 1 (by decide)
  have r600 := mixed_chosen h false 1 (by decide)
  have r601 := mixed_chosen h true 1 (by decide)
  have r604 := mixed_one_hot h 2 (by decide)
  have r605 := mixed_chosen h false 2 (by decide)
  have r606 := mixed_chosen h true 2 (by decide)
  have r607 := mixed_opposite_cap h 2 (by decide)
  have r608 := total_cap h 3
  have r612 := mixed_one_hot h 4 (by decide)
  have r613 := mixed_chosen h false 4 (by decide)
  have r614 := mixed_chosen h true 4 (by decide)
  have r615 := mixed_opposite_cap h 4 (by decide)
  have r620 := mixed_one_hot h 6 (by decide)
  have r621 := mixed_chosen h false 6 (by decide)
  have r622 := mixed_chosen h true 6 (by decide)
  have r623 := mixed_opposite_cap h 6 (by decide)
  have r624 := total_cap h 7
  have r628 := mixed_one_hot h 8 (by decide)
  have r629 := mixed_chosen h false 8 (by decide)
  have r630 := mixed_chosen h true 8 (by decide)
  have r631 := mixed_opposite_cap h 8 (by decide)
  have r633 := mixed_one_hot h 9 (by decide)
  have r634 := mixed_chosen h false 9 (by decide)
  have r635 := mixed_chosen h true 9 (by decide)
  have r636 := mixed_opposite_cap h 9 (by decide)
  have r638 := mixed_one_hot h 10 (by decide)
  have r639 := mixed_chosen h false 10 (by decide)
  have r640 := mixed_chosen h true 10 (by decide)
  have r641 := mixed_opposite_cap h 10 (by decide)
  have r642 := total_cap h 11
  have r646 := mixed_one_hot h 12 (by decide)
  have r647 := mixed_chosen h false 12 (by decide)
  have r648 := mixed_chosen h true 12 (by decide)
  have r649 := mixed_opposite_cap h 12 (by decide)
  have r651 := mixed_one_hot h 13 (by decide)
  have r652 := mixed_chosen h false 13 (by decide)
  have r653 := mixed_chosen h true 13 (by decide)
  have r654 := mixed_opposite_cap h 13 (by decide)
  have r655 := total_cap h 14
  have r656 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r658 := total_cap h 15
  have r659 := exposed_joint_cap h true 15 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r662 := exposure_link false 0 0 (pure := L101) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 1 (pure := L101) (K := K) (by decide) (by decide)
  have r664 := exposure_link false 0 2 (pure := L101) (K := K) (by decide) (by decide)
  have r665 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r666 := exposure_link true 3 1 (pure := L101) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 3 0 (pure := L101) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L101) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 11 1 (pure := L101) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 14 1 (pure := L101) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 15 1 (pure := L101) (K := K) (by decide) (by decide)
  have r684 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 11), (true, 14), (true, 15)}
  have r686 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r690 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r772 := edge_overlap h true 3 3
  have r778 := edge_overlap h true 5 1
  have r788 := edge_overlap h true 7 3
  have r804 := edge_overlap h true 11 3
  have r813 := edge_overlap h true 14 0
  have r820 := edge_overlap h true 15 3
  have r824 := mixed_free_selector h true 2 (by decide)
  have r825 := mixed_free_selector h false 4 (by decide)
  have r826 := mixed_free_selector h true 4 (by decide)
  have r828 := mixed_free_selector h true 6 (by decide)
  have r829 := mixed_free_selector h false 8 (by decide)
  have r830 := mixed_free_selector h true 8 (by decide)
  have r832 := mixed_free_selector h true 9 (by decide)
  have r836 := mixed_free_selector h true 12 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper275 := mix_upper (K := K) (pure := L101) 8 5 1
  have upper300 := mix_upper (K := K) (pure := L101) 12 1 5
  have lower35 := eval_nonneg (K := K) (pure := L101) (.opposite false 3)
  have lower39 := eval_nonneg (K := K) (pure := L101) (.opposite false 7)
  have lower43 := eval_nonneg (K := K) (pure := L101) (.opposite false 11)
  have lower46 := eval_nonneg (K := K) (pure := L101) (.opposite false 14)
  have lower47 := eval_nonneg (K := K) (pure := L101) (.opposite false 15)
  have lower48 := eval_nonneg (K := K) (pure := L101) (.opposite true 0)
  have lower102 := eval_nonneg (K := K) (pure := L101) (.edge false 1 2)
  have lower103 := eval_nonneg (K := K) (pure := L101) (.edge false 1 3)
  have lower104 := eval_nonneg (K := K) (pure := L101) (.edge false 2 0)
  have lower106 := eval_nonneg (K := K) (pure := L101) (.edge false 2 2)
  have lower107 := eval_nonneg (K := K) (pure := L101) (.edge false 2 3)
  have lower110 := eval_nonneg (K := K) (pure := L101) (.edge false 3 2)
  have lower111 := eval_nonneg (K := K) (pure := L101) (.edge false 3 3)
  have lower114 := eval_nonneg (K := K) (pure := L101) (.edge false 4 2)
  have lower119 := eval_nonneg (K := K) (pure := L101) (.edge false 5 3)
  have lower123 := eval_nonneg (K := K) (pure := L101) (.edge false 6 3)
  have lower127 := eval_nonneg (K := K) (pure := L101) (.edge false 7 3)
  have lower129 := eval_nonneg (K := K) (pure := L101) (.edge false 8 1)
  have lower131 := eval_nonneg (K := K) (pure := L101) (.edge false 8 3)
  have lower134 := eval_nonneg (K := K) (pure := L101) (.edge false 9 2)
  have lower138 := eval_nonneg (K := K) (pure := L101) (.edge false 10 2)
  have lower142 := eval_nonneg (K := K) (pure := L101) (.edge false 11 2)
  have lower144 := eval_nonneg (K := K) (pure := L101) (.edge false 12 0)
  have lower145 := eval_nonneg (K := K) (pure := L101) (.edge false 12 1)
  have lower151 := eval_nonneg (K := K) (pure := L101) (.edge false 13 3)
  have lower155 := eval_nonneg (K := K) (pure := L101) (.edge false 14 3)
  have lower160 := eval_nonneg (K := K) (pure := L101) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L101) (.edge true 0 1)
  have lower164 := eval_nonneg (K := K) (pure := L101) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L101) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L101) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L101) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L101) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L101) (.edge true 2 3)
  have lower174 := eval_nonneg (K := K) (pure := L101) (.edge true 3 2)
  have lower176 := eval_nonneg (K := K) (pure := L101) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L101) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L101) (.edge true 4 2)
  have lower181 := eval_nonneg (K := K) (pure := L101) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L101) (.edge true 6 0)
  have lower185 := eval_nonneg (K := K) (pure := L101) (.edge true 6 1)
  have lower187 := eval_nonneg (K := K) (pure := L101) (.edge true 6 3)
  have lower192 := eval_nonneg (K := K) (pure := L101) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L101) (.edge true 8 1)
  have lower195 := eval_nonneg (K := K) (pure := L101) (.edge true 8 3)
  have lower196 := eval_nonneg (K := K) (pure := L101) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L101) (.edge true 9 1)
  have lower199 := eval_nonneg (K := K) (pure := L101) (.edge true 9 3)
  have lower200 := eval_nonneg (K := K) (pure := L101) (.edge true 10 0)
  have lower201 := eval_nonneg (K := K) (pure := L101) (.edge true 10 1)
  have lower202 := eval_nonneg (K := K) (pure := L101) (.edge true 10 2)
  have lower206 := eval_nonneg (K := K) (pure := L101) (.edge true 11 2)
  have lower208 := eval_nonneg (K := K) (pure := L101) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L101) (.edge true 12 1)
  have lower212 := eval_nonneg (K := K) (pure := L101) (.edge true 13 0)
  have lower213 := eval_nonneg (K := K) (pure := L101) (.edge true 13 1)
  have lower215 := eval_nonneg (K := K) (pure := L101) (.edge true 13 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L101) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L101) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L101) (.mix 1 1 3)
  have lower229 := eval_nonneg (K := K) (pure := L101) (.mix 1 1 4)
  have lower231 := eval_nonneg (K := K) (pure := L101) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L101) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L101) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L101) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L101) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L101) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L101) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L101) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L101) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L101) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L101) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L101) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L101) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L101) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L101) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L101) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L101) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L101) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L101) (.mix 6 1 2)
  have lower260 := eval_nonneg (K := K) (pure := L101) (.mix 6 1 5)
  have lower261 := eval_nonneg (K := K) (pure := L101) (.mix 6 2 1)
  have lower266 := eval_nonneg (K := K) (pure := L101) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L101) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L101) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L101) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L101) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L101) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L101) (.mix 8 3 1)
  have lower274 := eval_nonneg (K := K) (pure := L101) (.mix 8 4 1)
  have lower276 := eval_nonneg (K := K) (pure := L101) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L101) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L101) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L101) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L101) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L101) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L101) (.mix 9 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L101) (.mix 10 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L101) (.mix 10 1 2)
  have lower291 := eval_nonneg (K := K) (pure := L101) (.mix 10 2 1)
  have lower296 := eval_nonneg (K := K) (pure := L101) (.mix 12 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L101) (.mix 12 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L101) (.mix 12 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L101) (.mix 12 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L101) (.mix 12 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L101) (.mix 12 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L101) (.mix 12 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L101) (.mix 12 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L101) (.mix 13 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L101) (.mix 13 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L101) (.mix 13 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L101) (.mix 13 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L101) (.mix 13 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L101) (.mix 13 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L101) (.mix 13 3 1)
  have lower319 := eval_nonneg (K := K) (pure := L101) (.exposure true 7)
  have lower320 := eval_nonneg (K := K) (pure := L101) (.exposure true 11)
  have lower322 := eval_nonneg (K := K) (pure := L101) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r3 r4 r5 r6 r8 r10 r14 r18 r22 r25 r26 r27 r43 r44 r49 r61 r62 r63 r67 r79 r80 r97 r98 r99 r104 r107 r115 r116 r118 r121 r125 r133 r134 r135 r139 r140 r151 r152 r169 r170 r171 r187 r188 r190 r193 r201 r205 r206 r207 r211 r223 r224 r241 r243 r244 r259 r260 r262 r265 r277 r278 r280 r283 r295 r296 r297 r298 r299 r300 r302 r312 r316 r320 r321 r338 r339 r356 r357 r360 r375 r376 r393 r394 r411 r412 r429 r430 r433 r448 r449 r467 r484 r485 r502 r503 r506 r510 r521 r522 r539 r540 r557 r558 r568 r572 r575 r576 r579 r583 r587 r594 r599 r600 r601 r604 r605 r606 r607 r608 r612 r613 r614 r615 r620 r621 r622 r623 r624 r628 r629 r630 r631 r633 r634 r635 r636 r638 r639 r640 r641 r642 r646 r647 r648 r649 r651 r652 r653 r654 r655 r656 r658 r659 r662 r663 r664 r665 r666 r667 r670 r675 r679 r682 r684 r686 r690 r692 r772 r778 r788 r804 r813 r820 r824 r825 r826 r828 r829 r830 r832 r836 upper3 upper5 upper7 upper11 upper14 upper15 upper16 upper275 upper300 lower35 lower39 lower43 lower46 lower47 lower48 lower102 lower103 lower104 lower106 lower107 lower110 lower111 lower114 lower119 lower123 lower127 lower129 lower131 lower134 lower138 lower142 lower144 lower145 lower151 lower155 lower160 lower161 lower164 lower165 lower166 lower168 lower169 lower171 lower174 lower176 lower177 lower178 lower181 lower184 lower185 lower187 lower192 lower193 lower195 lower196 lower197 lower199 lower200 lower201 lower202 lower206 lower208 lower209 lower212 lower213 lower215 lower224 lower226 lower227 lower228 lower229 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower260 lower261 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower274 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower291 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower319 lower320 lower322
  have hbad : (0 : ℤ) ≤ -933171652 := by
    linear_combination
      604398862 * (-r0) + 287900415 * (-r1)
      + 2965273 * (-r2) + 17526648 * (-r3)
      + 36260157 * (-r4) + 1107038 * r5
      + 3295154 * r6 + 2965273 * (-r8)
      + 27859386 * r10 + 58522507 * r14
      + 27859386 * r18 + 23483154 * r22
      + 13298011 * (-r25) + 10332738 * r26
      + 1263364 * r27 + 25227623 * (-r43)
      + 22262350 * r44 + 8067261 * r49
      + 19996873 * r61 + 22962146 * (-r62)
      + 59785871 * r63 + 66589768 * r67
      + 19410843 * (-r79) + 28966424 * r80
      + 4849468 * (-r97) + 1884195 * r98
      + 41643604 * r99 + 4376232 * r104
      + 4376232 * r107 + 13884041 * r115
      + 16849314 * (-r116) + 4376232 * r118
      + 79110622 * r121 + 35039353 * r125
      + 24069184 * r133 + 27034457 * (-r134)
      + 24746518 * r135 + 48407452 * r139
      + 13806084 * r140 + 21598959 * (-r151)
      + 26778308 * r152 + 7037584 * (-r169)
      + 4072311 * r170 + 37267372 * r171
      + 13258865 * r187 + 16224138 * (-r188)
      + 1562940 * r190 + 76297330 * r193
      + 32226061 * r201 + 26257300 * r205
      + 29222573 * (-r206) + 27559810 * r207
      + 66589768 * r211 + 25671270 * (-r223)
      + 22705997 * r224 + 2965273 * (-r241)
      + 33811465 * r243 + 3455907 * r244
      + 17331176 * r259 + 20296449 * (-r260)
      + 1562940 * r262 + 76297330 * r265
      + 30329611 * r277 + 33294884 * (-r278)
      + 27559810 * r280 + 66589768 * r283
      + 617987490 * (-r295) + 280385355 * (-r296)
      + 4493481 * (-r297) + 17904314 * r298
      + 52468199 * r299 + 729372 * (-r300)
      + 4493481 * (-r302) + 13410833 * r312
      + 11952089 * r316 + 3034737 * (-r320)
      + 1458744 * (-r321) + 15872299 * (-r338)
      + 18386056 * r339 + 53926943 * r356
      + 58420424 * (-r357) + 54408685 * r360
      + 19049008 * (-r375) + 17174942 * r376
      + 729372 * r393 + 5222853 * (-r394)
      + 19115428 * (-r411) + 15142927 * r412
      + 57691052 * r429 + 62184533 * (-r430)
      + 54929665 * r433 + 19778380 * (-r448)
      + 16445570 * r449 + 3034737 * r467
      + 18386056 * (-r484) + 13892575 * r485
      + 53835800 * r502 + 58329281 * (-r503)
      + 49824061 * r506 + 4402338 * r510
      + 17174942 * (-r521) + 19049008 * r522
      + 3764109 * (-r539) + 729372 * (-r540)
      + 33419191 * r557 + 37912672 * (-r558)
      + 48041138 * r568 + 48562118 * r572
      + 58524515 * r575 + 63017996 * (-r576)
      + 2707529 * r579 + 5326944 * r583
      + 924606 * r587 + 2647942799 * (-r594)
      + 361700867 * r599 + 76033085 * r600
      + 57568527 * r601 + 6515216661 * r604
      + 688148992 * r605 + 686626101 * r606
      + 279635872 * r607 + 450319683 * r608
      + 5748506803 * r612 + 676124659 * r613
      + 658923465 * r614 + 216825882 * r615
      + 7107415497 * r620 + 676896714 * r621
      + 676896714 * r622 + 338448357 * r623
      + 439587390 * r624 + 6173608612 * r628
      + 693629605 * r629 + 680804643 * r630
      + 231048645 * r631 + 6324206390 * r633
      + 662778986 * r634 + 640572144 * r635
      + 275683482 * r636 + 7068029409 * r638
      + 673145658 * r639 + 673145658 * r640
      + 336572829 * r641 + 451895466 * r642
      + 5899912963 * r646 + 681412672 * r647
      + 688614957 * r648 + 223238331 * r649
      + 6384608966 * r651 + 647106146 * r652
      + 629279817 * r653 + 287900415 * r654
      + 323435002 * r655 + 73395898 * r656
      + 394464633 * r658 + 22144647 * r659
      + 2174853 * r662 + 101763970 * r663
      + 165809874 * r664 + 10806394 * r665
      + 76033085 * r666 + 128877248 * r667
      + 204910333 * r670 + 111412022 * r675
      + 204910333 * r679 + 71305316 * r682
      + 204910333 * r684 + 742320 * r686
      + 284019267 * r690 + 12034647 * r692
      + 4402338 * r772 + 23691546 * r778
      + 5326944 * r788 + 4584624 * r804
      + 47503119 * r813 + 3660018 * r820
      + 7007238 * r824 + 12520854 * r825
      + 2619415 * r826 + 520980 * r828
      + 8144622 * r829 + 1160671 * r830
      + 7528218 * r832 + 6367547 * r836
      + 218979559 * upper3 + 72859274 * upper5
      + 165757890 * upper7 + 167881074 * upper11
      + 158475866 * upper14 + 141245870 * upper15
      + 63238387 * upper16 + 30347995 * upper275
      + 214616832 * upper300 + 94275150 * lower35
      + 61831140 * lower39 + 74764392 * lower43
      + 20481328 * lower46 + 27261273 * lower47
      + 16410879 * lower48 + 12520854 * lower102
      + 12520854 * lower103 + 30663121 * lower104
      + 43183975 * lower106 + 44746915 * lower107
      + 8144622 * lower110 + 12520854 * lower111
      + 23483154 * lower114 + 8144622 * lower119
      + 9707562 * lower123 + 12520854 * lower127
      + 1562940 * lower129 + 27859386 * lower131
      + 8144622 * lower134 + 8144622 * lower138
      + 8144622 * lower142 + 8144622 * lower144
      + 9707562 * lower145 + 4376232 * lower151
      + 2813292 * lower155 + 23856539 * lower160
      + 38575624 * lower161 + 20939051 * lower164
      + 113923360 * lower165 + 7528218 * lower166
      + 92197037 * lower168 + 68340498 * lower169
      + 1979724 * lower171 + 7528218 * lower174
      + 42176175 * lower176 + 56374280 * lower177
      + 18319636 * lower178 + 90231814 * lower181
      + 99204275 * lower184 + 54408685 * lower185
      + 57028100 * lower187 + 34647957 * lower192
      + 58354004 * lower193 + 19778380 * lower195
      + 1458744 * lower196 + 110797480 * lower197
      + 1458744 * lower199 + 94619651 * lower200
      + 54408685 * lower201 + 55569356 * lower202
      + 8452824 * lower206 + 35808628 * lower208
      + 107555813 * lower209 + 2619415 * lower212
      + 119250304 * lower213 + 8986962 * lower215
      + 93166010 * lower224 + 228099255 * lower226
      + 170530728 * lower227 + 112962201 * lower228
      + 55393674 * lower229 + 152066170 * lower231
      + 94497643 * lower232 + 76033085 * lower233
      + 945903488 * lower236 + 538913259 * lower237
      + 131923030 * lower238 + 4568673 * lower239
      + 537390368 * lower241 + 130400139 * lower242
      + 128877248 * lower243 + 1161070449 * lower246
      + 718972866 * lower247 + 276875283 * lower248
      + 51603582 * lower249 + 701771672 * lower251
      + 259674089 * lower252 + 242472895 * lower253
      + 676896714 * lower256 + 338448357 * lower257
      + 1562940 * lower260 + 338448357 * lower261
      + 1333444689 * lower266 + 883688691 * lower267
      + 433932693 * lower268 + 215225340 * lower269
      + 870863729 * lower271 + 421107731 * lower272
      + 408282769 * lower273 + 176750454 * lower274
      + 885603030 * lower276 + 520714368 * lower277
      + 155825706 * lower278 + 66620526 * lower279
      + 498507526 * lower281 + 133618864 * lower282
      + 111412022 * lower283 + 673145658 * lower286
      + 336572829 * lower287 + 336572829 * lower291
      + 1181310369 * lower296 + 715933743 * lower297
      + 250557117 * lower298 + 8418822 * lower299
      + 723136028 * lower301 + 257759402 * lower302
      + 264961687 * lower303 + 30025677 * lower304
      + 789716778 * lower306 + 448337376 * lower307
      + 106957974 * lower308 + 53478987 * lower309
      + 430511047 * lower311 + 89131645 * lower312
      + 71305316 * lower313 + 204910333 * lower319
      + 93498311 * lower320 + 133605017 * lower322
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
