/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch06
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

private abbrev L042 (c : Bool) : Finset Mask := if c then {3, 5, 6, 7, 9, 10} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_6_7_9_10 {K : Counts}
    (h : Admissible K L042) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r6 := edge_sum h false 3
  have r7 := chosen_degree h false 0
  have r8 := opposite_degree h false 0
  have r10 := edge_target h false 0 0
  have r14 := edge_target h false 0 1
  have r22 := edge_target h false 0 3
  have r40 := edge_target h false 1 3
  have r58 := edge_target h false 2 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r75 := edge_source h false 3 3
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r82 := edge_target h false 4 0
  have r86 := edge_target h false 4 1
  have r93 := edge_source h false 4 3
  have r111 := edge_source h false 5 3
  have r129 := edge_source h false 6 3
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r136 := edge_target h false 7 0
  have r140 := edge_target h false 7 1
  have r147 := edge_source h false 7 3
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r171 := edge_source h false 9 0
  have r175 := edge_source h false 9 1
  have r183 := edge_source h false 9 3
  have r187 := chosen_degree h false 10
  have r189 := edge_source h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r212 := edge_target h false 11 1
  have r215 := edge_source h false 11 2
  have r220 := edge_target h false 11 3
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r247 := edge_source h false 13 1
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r261 := edge_source h false 14 0
  have r265 := edge_source h false 14 1
  have r274 := edge_target h false 14 3
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r321 := opposite_degree h true 1
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r374 := chosen_degree h true 4
  have r375 := opposite_degree h true 4
  have r392 := chosen_degree h true 5
  have r393 := opposite_degree h true 5
  have r395 := edge_target h true 5 0
  have r410 := chosen_degree h true 6
  have r411 := opposite_degree h true 6
  have r417 := edge_target h true 6 1
  have r428 := chosen_degree h true 7
  have r429 := opposite_degree h true 7
  have r430 := opposite_zero_of_mixed_degree_le_two h true 7 (by decide) (by decide)
  have r444 := edge_target h true 7 3
  have r447 := chosen_degree h true 8
  have r448 := opposite_degree h true 8
  have r466 := opposite_degree h true 9
  have r468 := edge_target h true 9 0
  have r484 := opposite_degree h true 10
  have r490 := edge_target h true 10 1
  have r501 := chosen_degree h true 11
  have r519 := chosen_degree h true 12
  have r520 := opposite_degree h true 12
  have r537 := chosen_degree h true 13
  have r555 := chosen_degree h true 14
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
  have r619 := total_cap h 7
  have r620 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r623 := mixed_one_hot h 8 (by decide)
  have r624 := mixed_chosen h false 8 (by decide)
  have r625 := mixed_chosen h true 8 (by decide)
  have r626 := mixed_opposite_cap h 8 (by decide)
  have r627 := total_cap h 9
  have r630 := total_cap h 10
  have r634 := mixed_one_hot h 11 (by decide)
  have r635 := mixed_chosen h false 11 (by decide)
  have r636 := mixed_chosen h true 11 (by decide)
  have r637 := mixed_opposite_cap h 11 (by decide)
  have r639 := mixed_one_hot h 12 (by decide)
  have r640 := mixed_chosen h false 12 (by decide)
  have r641 := mixed_chosen h true 12 (by decide)
  have r642 := mixed_opposite_cap h 12 (by decide)
  have r644 := mixed_one_hot h 13 (by decide)
  have r645 := mixed_chosen h false 13 (by decide)
  have r646 := mixed_chosen h true 13 (by decide)
  have r647 := mixed_opposite_cap h 13 (by decide)
  have r649 := mixed_one_hot h 14 (by decide)
  have r650 := mixed_chosen h false 14 (by decide)
  have r651 := mixed_chosen h true 14 (by decide)
  have r652 := mixed_opposite_cap h 14 (by decide)
  have r654 := mixed_one_hot h 15 (by decide)
  have r655 := mixed_chosen h false 15 (by decide)
  have r656 := mixed_chosen h true 15 (by decide)
  have r657 := mixed_opposite_cap h 15 (by decide)
  have r658 := exposure_link false 0 3 (pure := L042) (K := K) (by decide) (by decide)
  have r663 := exposure_link true 3 1 (pure := L042) (K := K) (by decide) (by decide)
  have r664 := exposure_link true 3 0 (pure := L042) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 5 0 (pure := L042) (K := K) (by decide) (by decide)
  have r669 := exposure_link true 5 3 (pure := L042) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 6 1 (pure := L042) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 6 3 (pure := L042) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 7 3 (pure := L042) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 9 0 (pure := L042) (K := K) (by decide) (by decide)
  have r680 := exposure_link true 9 2 (pure := L042) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 10 1 (pure := L042) (K := K) (by decide) (by decide)
  have r687 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 6), (true, 7), (true, 9), (true, 10)}
  have r691 := (midpoint_caps h 0 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r693 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r697 := (midpoint_caps h 0 6 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r701 := (midpoint_caps h 0 9 8 3 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r705 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r786 := edge_overlap h true 3 2
  have r793 := edge_overlap h true 5 1
  have r796 := edge_overlap h true 6 0
  have r811 := edge_overlap h true 9 3
  have r815 := edge_overlap h true 10 3
  have r837 := mixed_free_selector h true 1 (by decide)
  have r839 := mixed_free_selector h true 2 (by decide)
  have r841 := mixed_free_selector h true 4 (by decide)
  have r843 := mixed_free_selector h true 8 (by decide)
  have r845 := mixed_free_selector h true 11 (by decide)
  have r847 := mixed_free_selector h true 12 (by decide)
  have r849 := mixed_free_selector h true 13 (by decide)
  have r851 := mixed_free_selector h true 14 (by decide)
  have r853 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper6 := chosen_zero_of_other_pure h false 6 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper27 := chosen_upper_mixed h true 11 (by decide)
  have upper270 := mix_upper (K := K) (pure := L042) 11 1 5
  have lower15 := chosen_lower_mixed h false 15 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L042) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L042) (.opposite false 5)
  have lower38 := eval_nonneg (K := K) (pure := L042) (.opposite false 6)
  have lower41 := eval_nonneg (K := K) (pure := L042) (.opposite false 9)
  have lower42 := eval_nonneg (K := K) (pure := L042) (.opposite false 10)
  have lower67 := eval_nonneg (K := K) (pure := L042) (.free false 3)
  have lower73 := eval_nonneg (K := K) (pure := L042) (.free false 9)
  have lower74 := eval_nonneg (K := K) (pure := L042) (.free false 10)
  have lower110 := eval_nonneg (K := K) (pure := L042) (.edge false 3 2)
  have lower128 := eval_nonneg (K := K) (pure := L042) (.edge false 8 0)
  have lower129 := eval_nonneg (K := K) (pure := L042) (.edge false 8 1)
  have lower144 := eval_nonneg (K := K) (pure := L042) (.edge false 12 0)
  have lower145 := eval_nonneg (K := K) (pure := L042) (.edge false 12 1)
  have lower150 := eval_nonneg (K := K) (pure := L042) (.edge false 13 2)
  have lower154 := eval_nonneg (K := K) (pure := L042) (.edge false 14 2)
  have lower158 := eval_nonneg (K := K) (pure := L042) (.edge false 15 2)
  have lower160 := eval_nonneg (K := K) (pure := L042) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L042) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L042) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L042) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L042) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L042) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L042) (.edge true 1 2)
  have lower167 := eval_nonneg (K := K) (pure := L042) (.edge true 1 3)
  have lower168 := eval_nonneg (K := K) (pure := L042) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L042) (.edge true 2 1)
  have lower170 := eval_nonneg (K := K) (pure := L042) (.edge true 2 2)
  have lower171 := eval_nonneg (K := K) (pure := L042) (.edge true 2 3)
  have lower176 := eval_nonneg (K := K) (pure := L042) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L042) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L042) (.edge true 4 2)
  have lower192 := eval_nonneg (K := K) (pure := L042) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L042) (.edge true 8 1)
  have lower195 := eval_nonneg (K := K) (pure := L042) (.edge true 8 3)
  have lower204 := eval_nonneg (K := K) (pure := L042) (.edge true 11 0)
  have lower205 := eval_nonneg (K := K) (pure := L042) (.edge true 11 1)
  have lower207 := eval_nonneg (K := K) (pure := L042) (.edge true 11 3)
  have lower208 := eval_nonneg (K := K) (pure := L042) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L042) (.edge true 12 1)
  have lower211 := eval_nonneg (K := K) (pure := L042) (.edge true 12 3)
  have lower214 := eval_nonneg (K := K) (pure := L042) (.edge true 13 2)
  have lower215 := eval_nonneg (K := K) (pure := L042) (.edge true 13 3)
  have lower218 := eval_nonneg (K := K) (pure := L042) (.edge true 14 2)
  have lower219 := eval_nonneg (K := K) (pure := L042) (.edge true 14 3)
  have lower223 := eval_nonneg (K := K) (pure := L042) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L042) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L042) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L042) (.mix 1 1 3)
  have lower230 := eval_nonneg (K := K) (pure := L042) (.mix 1 1 5)
  have lower231 := eval_nonneg (K := K) (pure := L042) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L042) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L042) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L042) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L042) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L042) (.mix 2 1 3)
  have lower240 := eval_nonneg (K := K) (pure := L042) (.mix 2 1 5)
  have lower241 := eval_nonneg (K := K) (pure := L042) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L042) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L042) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L042) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L042) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L042) (.mix 4 1 3)
  have lower250 := eval_nonneg (K := K) (pure := L042) (.mix 4 1 5)
  have lower251 := eval_nonneg (K := K) (pure := L042) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L042) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L042) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L042) (.mix 8 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L042) (.mix 8 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L042) (.mix 8 1 3)
  have lower261 := eval_nonneg (K := K) (pure := L042) (.mix 8 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L042) (.mix 8 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L042) (.mix 8 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L042) (.mix 11 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L042) (.mix 11 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L042) (.mix 11 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L042) (.mix 11 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L042) (.mix 11 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L042) (.mix 11 3 1)
  have lower274 := eval_nonneg (K := K) (pure := L042) (.mix 11 4 1)
  have lower276 := eval_nonneg (K := K) (pure := L042) (.mix 12 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L042) (.mix 12 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L042) (.mix 12 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L042) (.mix 12 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L042) (.mix 12 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L042) (.mix 12 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L042) (.mix 12 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L042) (.mix 12 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L042) (.mix 13 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L042) (.mix 13 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L042) (.mix 13 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L042) (.mix 13 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L042) (.mix 13 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L042) (.mix 13 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L042) (.mix 13 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L042) (.mix 13 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L042) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L042) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L042) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L042) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L042) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L042) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L042) (.mix 14 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L042) (.mix 14 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L042) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L042) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L042) (.mix 15 1 3)
  have lower311 := eval_nonneg (K := K) (pure := L042) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L042) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L042) (.mix 15 3 1)
  have lower314 := eval_nonneg (K := K) (pure := L042) (.mix 15 4 1)
  have lower316 := eval_nonneg (K := K) (pure := L042) (.exposure false 0)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r6 r7 r8 r10 r14 r22 r40 r58 r62 r63 r67 r75 r79 r80 r82 r86 r93 r111 r129 r133 r134 r136 r140 r147 r151 r152 r169 r171 r175 r183 r187 r189 r193 r201 r205 r206 r208 r212 r215 r220 r223 r224 r241 r242 r243 r247 r256 r259 r260 r261 r265 r274 r277 r278 r280 r284 r292 r295 r296 r297 r301 r302 r303 r321 r339 r356 r357 r374 r375 r392 r393 r395 r410 r411 r417 r428 r429 r430 r444 r447 r448 r466 r468 r484 r490 r501 r519 r520 r537 r555 r574 r591 r596 r597 r598 r599 r601 r602 r603 r604 r605 r609 r610 r611 r612 r613 r616 r619 r620 r623 r624 r625 r626 r627 r630 r634 r635 r636 r637 r639 r640 r641 r642 r644 r645 r646 r647 r649 r650 r651 r652 r654 r655 r656 r657 r658 r663 r664 r668 r669 r672 r673 r675 r677 r680 r682 r687 r691 r692 r693 r697 r701 r705 r786 r793 r796 r811 r815 r837 r839 r841 r843 r845 r847 r849 r851 r853 upper3 upper5 upper6 upper7 upper9 upper10 upper16 upper27 upper270 lower15 lower35 lower37 lower38 lower41 lower42 lower67 lower73 lower74 lower110 lower128 lower129 lower144 lower145 lower150 lower154 lower158 lower160 lower161 lower162 lower163 lower164 lower165 lower166 lower167 lower168 lower169 lower170 lower171 lower176 lower177 lower178 lower192 lower193 lower195 lower204 lower205 lower207 lower208 lower209 lower211 lower214 lower215 lower218 lower219 lower223 lower224 lower226 lower227 lower228 lower230 lower231 lower232 lower233 lower236 lower237 lower238 lower240 lower241 lower242 lower243 lower246 lower247 lower248 lower250 lower251 lower252 lower253 lower256 lower257 lower258 lower261 lower262 lower263 lower266 lower267 lower268 lower271 lower272 lower273 lower274 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower308 lower311 lower312 lower313 lower314 lower316
  have hbad : (0 : ℤ) ≤ -503280 := by
    linear_combination
      798384 * (-r0) + 347100 * (-r1)
      + 11460 * (-r3) + 11460 * (-r4)
      + 37872 * (-r6) + 11460 * r7
      + 11460 * (-r8) + 22920 * r10
      + 22920 * r14 + 75744 * r22
      + 37872 * r40 + 37872 * r58
      + 11460 * (-r62) + 11460 * r63
      + 11460 * r67 + 34440 * r75
      + 11460 * r79 + 11460 * (-r80)
      + 22920 * r82 + 22920 * r86
      + 75744 * r93 + 38250 * r111
      + 38250 * r129 + 11460 * r133
      + 11460 * (-r134) + 22920 * r136
      + 22920 * r140 + 49740 * r147
      + 26412 * (-r151) + 26412 * r152
      + 378 * (-r169) + 37494 * r171
      + 7650 * r175 + 37494 * r183
      + 378 * (-r187) + 7650 * r189
      + 37494 * r193 + 37494 * r201
      + 3432 * r205 + 3432 * (-r206)
      + 14892 * r208 + 14892 * r212
      + 3840 * r215 + 29844 * r220
      + 26412 * (-r223) + 26412 * r224
      + 378 * (-r241) + 378 * r242
      + 37494 * r243 + 11490 * r247
      + 37494 * r256 + 378 * (-r259)
      + 378 * r260 + 11490 * r261
      + 37494 * r265 + 37494 * r274
      + 408 * (-r277) + 408 * r278
      + 11430 * r280 + 11430 * r284
      + 26004 * r292 + 691752 * (-r295)
      + 357396 * (-r296) + 48168 * (-r297)
      + 12624 * r301 + 40140 * (-r302)
      + 8028 * (-r303) + 12624 * (-r321)
      + 12624 * (-r339) + 12624 * r356
      + 60792 * (-r357) + 17220 * (-r374)
      + 1164 * r375 + 12624 * r392
      + 60792 * (-r393) + 13788 * r395
      + 12624 * r410 + 60792 * (-r411)
      + 13788 * r417 + 60792 * r428
      + 108960 * (-r429) + 12216 * r430
      + 78012 * r444 + 29844 * (-r447)
      + 13788 * r448 + 48168 * (-r466)
      + 13788 * r468 + 48168 * (-r484)
      + 13788 * r490 + 29844 * (-r501)
      + 13788 * (-r519) + 29844 * r520
      + 29844 * (-r537) + 29844 * (-r555)
      + 29844 * r574 + 3375660 * (-r591)
      + 7699368 * r596 + 764928 * r597
      + 764928 * r598 + 352248 * r599
      + 7315716 * r601 + 727296 * r602
      + 727296 * r603 + 334476 * r604
      + 522000 * r605 + 8395020 * r609
      + 839748 * r610 + 839748 * r611
      + 381480 * r612 + 523044 * r613
      + 522000 * r616 + 281160 * r619
      + 114108 * r620 + 1254420 * r623
      + 219204 * r624 + 219204 * r625
      + 14400 * r626 + 337296 * r627
      + 337296 * r630 + 7993844 * r634
      + 791928 * r635 + 817640 * r636
      + 357396 * r637 + 7724664 * r639
      + 877620 * r640 + 925788 * r641
      + 267864 * r642 + 8191374 * r644
      + 848502 * r645 + 836256 * r646
      + 357396 * r647 + 8191374 * r649
      + 848502 * r650 + 836256 * r651
      + 357396 * r652 + 8404761 * r654
      + 896973 * r655 + 925788 * r656
      + 345876 * r657 + 94068 * r658
      + 60432 * r663 + 58344 * r664
      + 61968 * r668 + 56808 * r669
      + 14820 * r672 + 103956 * r673
      + 118776 * r675 + 71628 * r677
      + 47148 * r680 + 118776 * r682
      + 118776 * r687 + 17772 * r691
      + 1044 * r692 + 16728 * r693
      + 17772 * r697 + 164604 * r701
      + 164604 * r705 + 96336 * r786
      + 96336 * r793 + 96336 * r796
      + 25248 * r811 + 25248 * r815
      + 35544 * r837 + 35544 * r839
      + 32112 * r841 + 32112 * r843
      + 18324 * r845 + 64224 * r847
      + 18324 * r849 + 18324 * r851
      + 78012 * r853 + 298200 * upper3
      + 280134 * upper5 + 279090 * upper6
      + 304368 * upper7 + 215652 * upper9
      + 215652 * upper10 + 49212 * upper16
      + 18616 * upper27 + 47876 * upper270
      + 97365 * lower15 + 128448 * lower35
      + 109338 * lower37 + 109338 * lower38
      + 102036 * lower41 + 102036 * lower42
      + 11460 * lower67 + 378 * lower73
      + 378 * lower74 + 11460 * lower110
      + 14952 * lower128 + 14952 * lower129
      + 14574 * lower144 + 14574 * lower145
      + 378 * lower150 + 378 * lower154
      + 3840 * lower158 + 52764 * lower160
      + 52764 * lower161 + 38976 * lower162
      + 38976 * lower163 + 8028 * lower164
      + 60792 * lower165 + 60792 * lower166
      + 60792 * lower167 + 60792 * lower168
      + 8028 * lower169 + 60792 * lower170
      + 60792 * lower171 + 78012 * lower176
      + 78012 * lower177 + 25248 * lower178
      + 78012 * lower192 + 78012 * lower193
      + 50496 * lower195 + 78012 * lower204
      + 78012 * lower205 + 103260 * lower207
      + 13788 * lower208 + 13788 * lower209
      + 25248 * lower211 + 78012 * lower214
      + 103260 * lower215 + 78012 * lower218
      + 103260 * lower219 + 121584 * lower223
      + 121584 * lower224 + 885792 * lower226
      + 473112 * lower227 + 60432 * lower228
      + 46200 * lower230 + 473112 * lower231
      + 60432 * lower232 + 60432 * lower233
      + 843984 * lower236 + 451164 * lower237
      + 58344 * lower238 + 48288 * lower240
      + 451164 * lower241 + 58344 * lower242
      + 58344 * lower243 + 993324 * lower246
      + 535056 * lower247 + 76788 * lower248
      + 19548 * lower250 + 535056 * lower251
      + 76788 * lower252 + 76788 * lower253
      + 600012 * lower256 + 395208 * lower257
      + 190404 * lower258 + 395208 * lower261
      + 190404 * lower262 + 190404 * lower263
      + 1023336 * lower266 + 563092 * lower267
      + 102848 * lower268 + 588804 * lower271
      + 128560 * lower272 + 154272 * lower273
      + 77136 * lower274 + 1903296 * lower276
      + 1245372 * lower277 + 587448 * lower278
      + 197388 * lower279 + 1293540 * lower281
      + 635616 * lower282 + 683784 * lower283
      + 341892 * lower284 + 1145676 * lower286
      + 666816 * lower287 + 187956 * lower288
      + 66492 * lower289 + 654570 * lower291
      + 175710 * lower292 + 163464 * lower293
      + 29754 * lower294 + 1145676 * lower296
      + 666816 * lower297 + 187956 * lower298
      + 66492 * lower299 + 654570 * lower301
      + 175710 * lower302 + 163464 * lower303
      + 29754 * lower304 + 1393860 * lower306
      + 813948 * lower307 + 234036 * lower308
      + 842763 * lower311 + 262851 * lower312
      + 291666 * lower313 + 86445 * lower314
      + 24708 * lower316
  omega

private abbrev L043 (c : Bool) : Finset Mask := if c then {3, 7, 11, 12, 13, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_7_11_12_13_15 {K : Counts}
    (h : Admissible K L043) (hb : ProbeBounds K) : False := by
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
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r86 := edge_target h false 4 1
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r104 := edge_target h false 5 1
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r139 := edge_source h false 7 1
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r158 := edge_target h false 8 1
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r176 := edge_target h false 9 1
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r211 := edge_source h false 11 1
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r229 := edge_source h false 12 1
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r248 := edge_target h false 13 1
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r266 := edge_target h false 14 1
  have r269 := edge_source h false 14 2
  have r273 := edge_source h false 14 3
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r284 := edge_target h false 15 1
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r299 := edge_sum h true 1
  have r300 := edge_sum h true 2
  have r301 := edge_sum h true 3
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
  have r364 := edge_target h true 3 1
  have r376 := opposite_degree h true 4
  have r386 := edge_target h true 4 2
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r411 := chosen_degree h true 6
  have r412 := opposite_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r433 := edge_target h true 7 0
  have r437 := edge_target h true 7 1
  have r449 := opposite_degree h true 8
  have r463 := edge_target h true 8 3
  have r466 := chosen_degree h true 9
  have r467 := opposite_degree h true 9
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r506 := edge_target h true 11 0
  have r510 := edge_target h true 11 1
  have r522 := opposite_degree h true 12
  have r532 := edge_target h true 12 2
  have r536 := edge_target h true 12 3
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r551 := edge_target h true 13 2
  have r555 := edge_target h true 13 3
  have r558 := chosen_degree h true 14
  have r559 := opposite_degree h true 14
  have r576 := chosen_degree h true 15
  have r577 := opposite_degree h true 15
  have r580 := edge_target h true 15 0
  have r595 := direction_sum h
  have r597 := exposed_joint_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r600 := mixed_one_hot h 1 (by decide)
  have r601 := mixed_chosen h false 1 (by decide)
  have r602 := mixed_chosen h true 1 (by decide)
  have r603 := mixed_opposite_cap h 1 (by decide)
  have r605 := mixed_one_hot h 2 (by decide)
  have r606 := mixed_chosen h false 2 (by decide)
  have r607 := mixed_chosen h true 2 (by decide)
  have r608 := mixed_opposite_cap h 2 (by decide)
  have r609 := total_cap h 3
  have r613 := mixed_one_hot h 4 (by decide)
  have r614 := mixed_chosen h false 4 (by decide)
  have r615 := mixed_chosen h true 4 (by decide)
  have r616 := mixed_opposite_cap h 4 (by decide)
  have r618 := mixed_one_hot h 5 (by decide)
  have r619 := mixed_chosen h false 5 (by decide)
  have r620 := mixed_chosen h true 5 (by decide)
  have r621 := mixed_opposite_cap h 5 (by decide)
  have r623 := mixed_one_hot h 6 (by decide)
  have r624 := mixed_chosen h false 6 (by decide)
  have r625 := mixed_chosen h true 6 (by decide)
  have r626 := mixed_opposite_cap h 6 (by decide)
  have r627 := total_cap h 7
  have r631 := mixed_one_hot h 8 (by decide)
  have r632 := mixed_chosen h false 8 (by decide)
  have r633 := mixed_chosen h true 8 (by decide)
  have r636 := mixed_one_hot h 9 (by decide)
  have r637 := mixed_chosen h false 9 (by decide)
  have r638 := mixed_chosen h true 9 (by decide)
  have r639 := mixed_opposite_cap h 9 (by decide)
  have r641 := mixed_one_hot h 10 (by decide)
  have r642 := mixed_chosen h false 10 (by decide)
  have r643 := mixed_chosen h true 10 (by decide)
  have r644 := mixed_opposite_cap h 10 (by decide)
  have r645 := total_cap h 11
  have r651 := total_cap h 13
  have r652 := exposed_joint_cap h true 13 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r655 := mixed_one_hot h 14 (by decide)
  have r656 := mixed_chosen h false 14 (by decide)
  have r657 := mixed_chosen h true 14 (by decide)
  have r658 := mixed_opposite_cap h 14 (by decide)
  have r659 := total_cap h 15
  have r660 := exposed_joint_cap h true 15 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r662 := exposure_link false 0 3 (pure := L043) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 0 (pure := L043) (K := K) (by decide) (by decide)
  have r664 := exposure_link false 0 1 (pure := L043) (K := K) (by decide) (by decide)
  have r665 := exposure_link false 0 2 (pure := L043) (K := K) (by decide) (by decide)
  have r666 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r667 := exposure_link true 3 1 (pure := L043) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 3 0 (pure := L043) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 7 0 (pure := L043) (K := K) (by decide) (by decide)
  have r674 := exposure_link true 11 0 (pure := L043) (K := K) (by decide) (by decide)
  have r676 := exposure_link true 12 2 (pure := L043) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 12 3 (pure := L043) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 15 0 (pure := L043) (K := K) (by decide) (by decide)
  have r685 := exposure_sum h {(false, 0), (true, 3), (true, 7), (true, 11), (true, 12), (true, 13), (true, 15)}
  have r691 := (midpoint_caps h 0 12 8 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r693 := (midpoint_caps h 0 12 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r810 := edge_overlap h true 13 0
  have r811 := edge_overlap h true 13 1
  have r822 := mixed_free_selector h false 1 (by decide)
  have r824 := mixed_free_selector h false 2 (by decide)
  have r826 := mixed_free_selector h false 4 (by decide)
  have r827 := mixed_free_selector h true 4 (by decide)
  have r832 := mixed_free_selector h false 8 (by decide)
  have r833 := mixed_free_selector h true 8 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper12 := chosen_zero_of_other_pure h false 12 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper22 := chosen_upper_mixed h true 6 (by decide)
  have upper26 := chosen_upper_mixed h true 10 (by decide)
  have upper30 := chosen_upper_mixed h true 14 (by decide)
  have upper270 := mix_upper (K := K) (pure := L043) 6 1 5
  have upper300 := mix_upper (K := K) (pure := L043) 10 1 5
  have upper310 := mix_upper (K := K) (pure := L043) 14 1 5
  have lower35 := eval_nonneg (K := K) (pure := L043) (.opposite false 3)
  have lower39 := eval_nonneg (K := K) (pure := L043) (.opposite false 7)
  have lower43 := eval_nonneg (K := K) (pure := L043) (.opposite false 11)
  have lower47 := eval_nonneg (K := K) (pure := L043) (.opposite false 15)
  have lower102 := eval_nonneg (K := K) (pure := L043) (.edge false 1 2)
  have lower103 := eval_nonneg (K := K) (pure := L043) (.edge false 1 3)
  have lower104 := eval_nonneg (K := K) (pure := L043) (.edge false 2 0)
  have lower110 := eval_nonneg (K := K) (pure := L043) (.edge false 3 2)
  have lower111 := eval_nonneg (K := K) (pure := L043) (.edge false 3 3)
  have lower112 := eval_nonneg (K := K) (pure := L043) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L043) (.edge false 4 2)
  have lower115 := eval_nonneg (K := K) (pure := L043) (.edge false 4 3)
  have lower120 := eval_nonneg (K := K) (pure := L043) (.edge false 6 0)
  have lower123 := eval_nonneg (K := K) (pure := L043) (.edge false 6 3)
  have lower126 := eval_nonneg (K := K) (pure := L043) (.edge false 7 2)
  have lower127 := eval_nonneg (K := K) (pure := L043) (.edge false 7 3)
  have lower128 := eval_nonneg (K := K) (pure := L043) (.edge false 8 0)
  have lower130 := eval_nonneg (K := K) (pure := L043) (.edge false 8 2)
  have lower131 := eval_nonneg (K := K) (pure := L043) (.edge false 8 3)
  have lower136 := eval_nonneg (K := K) (pure := L043) (.edge false 10 0)
  have lower138 := eval_nonneg (K := K) (pure := L043) (.edge false 10 2)
  have lower142 := eval_nonneg (K := K) (pure := L043) (.edge false 11 2)
  have lower143 := eval_nonneg (K := K) (pure := L043) (.edge false 11 3)
  have lower144 := eval_nonneg (K := K) (pure := L043) (.edge false 12 0)
  have lower150 := eval_nonneg (K := K) (pure := L043) (.edge false 13 2)
  have lower151 := eval_nonneg (K := K) (pure := L043) (.edge false 13 3)
  have lower152 := eval_nonneg (K := K) (pure := L043) (.edge false 14 0)
  have lower158 := eval_nonneg (K := K) (pure := L043) (.edge false 15 2)
  have lower159 := eval_nonneg (K := K) (pure := L043) (.edge false 15 3)
  have lower160 := eval_nonneg (K := K) (pure := L043) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L043) (.edge true 0 1)
  have lower164 := eval_nonneg (K := K) (pure := L043) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L043) (.edge true 1 1)
  have lower168 := eval_nonneg (K := K) (pure := L043) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L043) (.edge true 2 1)
  have lower176 := eval_nonneg (K := K) (pure := L043) (.edge true 4 0)
  have lower180 := eval_nonneg (K := K) (pure := L043) (.edge true 5 0)
  have lower181 := eval_nonneg (K := K) (pure := L043) (.edge true 5 1)
  have lower183 := eval_nonneg (K := K) (pure := L043) (.edge true 5 3)
  have lower184 := eval_nonneg (K := K) (pure := L043) (.edge true 6 0)
  have lower185 := eval_nonneg (K := K) (pure := L043) (.edge true 6 1)
  have lower192 := eval_nonneg (K := K) (pure := L043) (.edge true 8 0)
  have lower196 := eval_nonneg (K := K) (pure := L043) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L043) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L043) (.edge true 9 2)
  have lower200 := eval_nonneg (K := K) (pure := L043) (.edge true 10 0)
  have lower201 := eval_nonneg (K := K) (pure := L043) (.edge true 10 1)
  have lower208 := eval_nonneg (K := K) (pure := L043) (.edge true 12 0)
  have lower216 := eval_nonneg (K := K) (pure := L043) (.edge true 14 0)
  have lower217 := eval_nonneg (K := K) (pure := L043) (.edge true 14 1)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L043) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L043) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L043) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L043) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L043) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L043) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L043) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L043) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L043) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L043) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L043) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L043) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L043) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L043) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L043) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L043) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L043) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L043) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L043) (.mix 5 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L043) (.mix 5 1 2)
  have lower261 := eval_nonneg (K := K) (pure := L043) (.mix 5 2 1)
  have lower266 := eval_nonneg (K := K) (pure := L043) (.mix 6 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L043) (.mix 6 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L043) (.mix 6 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L043) (.mix 6 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L043) (.mix 6 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L043) (.mix 6 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L043) (.mix 8 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L043) (.mix 8 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L043) (.mix 8 1 3)
  have lower281 := eval_nonneg (K := K) (pure := L043) (.mix 8 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L043) (.mix 8 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L043) (.mix 8 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L043) (.mix 9 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L043) (.mix 9 1 2)
  have lower291 := eval_nonneg (K := K) (pure := L043) (.mix 9 2 1)
  have lower296 := eval_nonneg (K := K) (pure := L043) (.mix 10 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L043) (.mix 10 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L043) (.mix 10 1 3)
  have lower301 := eval_nonneg (K := K) (pure := L043) (.mix 10 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L043) (.mix 10 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L043) (.mix 10 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L043) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L043) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L043) (.mix 14 1 3)
  have lower311 := eval_nonneg (K := K) (pure := L043) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L043) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L043) (.mix 14 3 1)
  have lower318 := eval_nonneg (K := K) (pure := L043) (.exposure true 7)
  have lower319 := eval_nonneg (K := K) (pure := L043) (.exposure true 11)
  have lower321 := eval_nonneg (K := K) (pure := L043) (.exposure true 13)
  have lower322 := eval_nonneg (K := K) (pure := L043) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r2 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r32 r43 r44 r62 r63 r67 r79 r80 r86 r97 r98 r99 r104 r115 r116 r121 r134 r135 r139 r151 r152 r158 r169 r170 r171 r176 r187 r188 r193 r206 r207 r211 r223 r224 r229 r242 r243 r244 r248 r259 r260 r266 r269 r273 r277 r278 r279 r284 r295 r296 r297 r298 r299 r300 r301 r302 r312 r316 r320 r321 r338 r339 r356 r357 r360 r364 r376 r386 r393 r394 r411 r412 r429 r430 r433 r437 r449 r463 r466 r467 r484 r485 r502 r503 r506 r510 r522 r532 r536 r539 r540 r551 r555 r558 r559 r576 r577 r580 r595 r597 r600 r601 r602 r603 r605 r606 r607 r608 r609 r613 r614 r615 r616 r618 r619 r620 r621 r623 r624 r625 r626 r627 r631 r632 r633 r636 r637 r638 r639 r641 r642 r643 r644 r645 r651 r652 r655 r656 r657 r658 r659 r660 r662 r663 r664 r665 r666 r667 r668 r671 r674 r676 r677 r683 r685 r691 r693 r810 r811 r822 r824 r826 r827 r832 r833 upper3 upper7 upper11 upper12 upper13 upper15 upper16 upper22 upper26 upper30 upper270 upper300 upper310 lower35 lower39 lower43 lower47 lower102 lower103 lower104 lower110 lower111 lower112 lower114 lower115 lower120 lower123 lower126 lower127 lower128 lower130 lower131 lower136 lower138 lower142 lower143 lower144 lower150 lower151 lower152 lower158 lower159 lower160 lower161 lower164 lower165 lower168 lower169 lower176 lower180 lower181 lower183 lower184 lower185 lower192 lower196 lower197 lower198 lower200 lower201 lower208 lower216 lower217 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower261 lower266 lower267 lower268 lower271 lower272 lower273 lower276 lower277 lower278 lower281 lower282 lower283 lower286 lower287 lower291 lower296 lower297 lower298 lower301 lower302 lower303 lower306 lower307 lower308 lower311 lower312 lower313 lower318 lower319 lower321 lower322
  have hbad : (0 : ℤ) ≤ -595866 := by
    linear_combination
      373152 * (-r0) + 177591 * (-r1)
      + 50 * (-r2) + 14676 * (-r4)
      + 2895 * r5 + 2895 * r6
      + 500 * r7 + 550 * (-r8)
      + 450 * r10 + 35142 * r14
      + 3495 * r18 + 3495 * r22
      + 550 * r25 + 50 * (-r26)
      + 15176 * r32 + 14126 * (-r43)
      + 19966 * r44 + 50 * (-r62)
      + 19966 * r63 + 14626 * r67
      + 5390 * (-r79) + 5890 * r80
      + 26307 * r86 + 2945 * r97
      + 2995 * (-r98) + 8835 * r99
      + 17571 * r104 + 17071 * (-r115)
      + 17021 * r116 + 3495 * r121
      + 50 * (-r134) + 17021 * r135
      + 11681 * r139 + 5390 * (-r151)
      + 5890 * r152 + 26307 * r158
      + 2945 * r169 + 2995 * (-r170)
      + 8835 * r171 + 17571 * r176
      + 17071 * (-r187) + 17021 * r188
      + 3495 * r193 + 50 * (-r206)
      + 17021 * r207 + 11681 * r211
      + 2995 * (-r223) + 2945 * r224
      + 19933 * r229 + 50 * (-r242)
      + 2679 * r243 + 266 * r244
      + 12032 * r248 + 8302 * (-r259)
      + 8252 * r260 + 9319 * r266
      + 5824 * r269 + 5824 * r273
      + 2594 * r277 + 2644 * (-r278)
      + 10846 * r279 + 17220 * r284
      + 356682 * (-r295) + 165171 * (-r296)
      + 7035 * (-r297) + 3795 * r298
      + 18471 * r299 + 7035 * (-r300)
      + 7035 * (-r301) + 7035 * (-r302)
      + 4395 * r312 + 4395 * r316
      + 5490 * (-r320) + 1545 * (-r321)
      + 25506 * (-r338) + 18471 * r339
      + 28401 * r356 + 35436 * (-r357)
      + 43077 * r360 + 8385 * r364
      + 4395 * r376 + 7035 * r386
      + 5490 * (-r393) + 1545 * (-r394)
      + 25506 * (-r411) + 18471 * r412
      + 28401 * r429 + 35436 * (-r430)
      + 43077 * r433 + 8385 * r437
      + 4395 * r449 + 7035 * r463
      + 5490 * (-r466) + 1545 * (-r467)
      + 25506 * (-r484) + 18471 * r485
      + 28401 * r502 + 35436 * (-r503)
      + 43077 * r506 + 8385 * r510
      + 7035 * (-r522) + 11430 * r532
      + 11430 * r536 + 2895 * r539
      + 9930 * (-r540) + 8385 * r551
      + 8385 * r555 + 25506 * (-r558)
      + 18471 * r559 + 28401 * r576
      + 35436 * (-r577) + 43077 * r580
      + 1592538 * (-r595) + 900 * r597
      + 3825861 * r600 + 373152 * r601
      + 373152 * r602 + 178191 * r603
      + 3847185 * r605 + 433200 * r606
      + 433200 * r607 + 152835 * r608
      + 271479 * r609 + 3439011 * r613
      + 361122 * r614 + 361122 * r615
      + 148491 * r616 + 3918096 * r618
      + 373152 * r619 + 373152 * r620
      + 186576 * r621 + 3820485 * r623
      + 427860 * r624 + 427860 * r625
      + 152835 * r626 + 271479 * r627
      + 320700 * r631 + 64140 * r632
      + 64140 * r633 + 3918096 * r636
      + 373152 * r637 + 373152 * r638
      + 186576 * r639 + 3820485 * r641
      + 427860 * r642 + 427860 * r643
      + 152835 * r644 + 271479 * r645
      + 100872 * r651 + 94089 * r652
      + 3729715 * r655 + 409706 * r656
      + 409706 * r657 + 152835 * r658
      + 169455 * r659 + 51012 * r660
      + 29850 * r662 + 16770 * r663
      + 127530 * r664 + 29850 * r665
      + 13170 * r666 + 15120 * r667
      + 109860 * r668 + 122190 * r671
      + 122190 * r674 + 62490 * r676
      + 62490 * r677 + 104036 * r683
      + 124980 * r685 + 163416 * r691
      + 14925 * r693 + 7935 * r810
      + 51012 * r811 + 550 * r822
      + 5890 * r824 + 550 * r826
      + 11430 * r827 + 550 * r832
      + 11430 * r833 + 136265 * upper3
      + 130375 * upper7 + 130375 * upper11
      + 45388 * upper12 + 86781 * upper13
      + 104737 * upper15 + 28095 * upper16
      + 5340 * upper22 + 5340 * upper26
      + 23494 * upper30 + 122190 * upper270
      + 122190 * upper300 + 104036 * upper310
      + 78562 * lower35 + 76167 * lower39
      + 76167 * lower43 + 22912 * lower47
      + 5340 * lower102 + 5340 * lower103
      + 14176 * lower104 + 2945 * lower110
      + 2945 * lower111 + 8385 * lower112
      + 8835 * lower114 + 5340 * lower115
      + 17121 * lower120 + 11714 * lower123
      + 2945 * lower126 + 5539 * lower127
      + 8385 * lower128 + 5340 * lower130
      + 8835 * lower131 + 17121 * lower136
      + 11714 * lower138 + 5539 * lower142
      + 2945 * lower143 + 3045 * lower144
      + 5890 * lower150 + 5890 * lower151
      + 10946 * lower152 + 351 * lower158
      + 351 * lower159 + 12375 * lower160
      + 7035 * lower161 + 9285 * lower164
      + 59397 * lower165 + 64737 * lower168
      + 43977 * lower169 + 5340 * lower176
      + 4890 * lower180 + 59397 * lower181
      + 8385 * lower183 + 64737 * lower184
      + 39582 * lower185 + 5340 * lower192
      + 4890 * lower196 + 59397 * lower197
      + 8385 * lower198 + 64737 * lower200
      + 39582 * lower201 + 13725 * lower208
      + 64737 * lower216 + 51012 * lower217
      + 68827 * lower224 + 406692 * lower226
      + 211731 * lower227 + 16770 * lower228
      + 211731 * lower231 + 16770 * lower232
      + 16770 * lower233 + 688260 * lower236
      + 407895 * lower237 + 127530 * lower238
      + 407895 * lower241 + 127530 * lower242
      + 127530 * lower243 + 489402 * lower246
      + 276771 * lower247 + 64140 * lower248
      + 276771 * lower251 + 64140 * lower252
      + 64140 * lower253 + 373152 * lower256
      + 186576 * lower257 + 186576 * lower261
      + 672240 * lower266 + 397215 * lower267
      + 122190 * lower268 + 397215 * lower271
      + 122190 * lower272 + 122190 * lower273
      + 192420 * lower276 + 128280 * lower277
      + 64140 * lower278 + 128280 * lower281
      + 64140 * lower282 + 64140 * lower283
      + 373152 * lower286 + 186576 * lower287
      + 186576 * lower291 + 672240 * lower296
      + 397215 * lower297 + 122190 * lower298
      + 397215 * lower301 + 122190 * lower302
      + 122190 * lower303 + 617778 * lower306
      + 360907 * lower307 + 104036 * lower308
      + 360907 * lower311 + 104036 * lower312
      + 104036 * lower313 + 2790 * lower318
      + 2790 * lower319 + 124980 * lower321
      + 20944 * lower322
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
