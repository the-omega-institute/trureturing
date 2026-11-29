/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch02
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

private abbrev L013 (c : Bool) : Finset Mask := if c then {3, 5, 7, 9, 11, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_9_11_15 {K : Counts}
    (h : Admissible K L013) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
  have r14 := edge_target h false 0 1
  have r18 := edge_target h false 0 2
  have r22 := edge_target h false 0 3
  have r25 := chosen_degree h false 1
  have r26 := opposite_degree h false 1
  have r27 := edge_source h false 1 0
  have r32 := edge_target h false 1 1
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r61 := chosen_degree h false 3
  have r62 := opposite_degree h false 3
  have r63 := edge_source h false 3 0
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r97 := chosen_degree h false 5
  have r98 := opposite_degree h false 5
  have r99 := edge_source h false 5 0
  have r104 := edge_target h false 5 1
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r176 := edge_target h false 9 1
  have r187 := chosen_degree h false 10
  have r188 := opposite_degree h false 10
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r207 := edge_source h false 11 0
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r248 := edge_target h false 13 1
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r265 := edge_source h false 14 1
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r295 := chosen_sum h true
  have r297 := free_sum h true
  have r298 := edge_sum h true 0
  have r300 := edge_sum h true 2
  have r301 := edge_sum h true 3
  have r302 := chosen_degree h true 0
  have r320 := chosen_degree h true 1
  have r321 := opposite_degree h true 1
  have r338 := chosen_degree h true 2
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r360 := edge_target h true 3 0
  have r364 := edge_target h true 3 1
  have r375 := chosen_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r411 := chosen_degree h true 6
  have r412 := opposite_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r433 := edge_target h true 7 0
  have r437 := edge_target h true 7 1
  have r448 := chosen_degree h true 8
  have r466 := chosen_degree h true 9
  have r467 := opposite_degree h true 9
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r506 := edge_target h true 11 0
  have r510 := edge_target h true 11 1
  have r521 := chosen_degree h true 12
  have r539 := chosen_degree h true 13
  have r540 := opposite_degree h true 13
  have r557 := chosen_degree h true 14
  have r558 := opposite_degree h true 14
  have r575 := chosen_degree h true 15
  have r576 := opposite_degree h true 15
  have r579 := edge_target h true 15 0
  have r583 := edge_target h true 15 1
  have r594 := direction_sum h
  have r599 := mixed_one_hot h 1 (by decide)
  have r600 := mixed_chosen h false 1 (by decide)
  have r601 := mixed_chosen h true 1 (by decide)
  have r602 := mixed_opposite_cap h 1 (by decide)
  have r604 := mixed_one_hot h 2 (by decide)
  have r605 := mixed_chosen h false 2 (by decide)
  have r606 := mixed_chosen h true 2 (by decide)
  have r607 := mixed_opposite_cap h 2 (by decide)
  have r608 := total_cap h 3
  have r612 := mixed_one_hot h 4 (by decide)
  have r613 := mixed_chosen h false 4 (by decide)
  have r614 := mixed_chosen h true 4 (by decide)
  have r616 := total_cap h 5
  have r620 := mixed_one_hot h 6 (by decide)
  have r621 := mixed_chosen h false 6 (by decide)
  have r622 := mixed_chosen h true 6 (by decide)
  have r623 := mixed_opposite_cap h 6 (by decide)
  have r624 := total_cap h 7
  have r628 := mixed_one_hot h 8 (by decide)
  have r629 := mixed_chosen h false 8 (by decide)
  have r630 := mixed_chosen h true 8 (by decide)
  have r632 := total_cap h 9
  have r636 := mixed_one_hot h 10 (by decide)
  have r637 := mixed_chosen h false 10 (by decide)
  have r638 := mixed_chosen h true 10 (by decide)
  have r639 := mixed_opposite_cap h 10 (by decide)
  have r640 := total_cap h 11
  have r644 := mixed_one_hot h 12 (by decide)
  have r645 := mixed_chosen h false 12 (by decide)
  have r646 := mixed_chosen h true 12 (by decide)
  have r648 := total_cap h 13
  have r649 := mixed_one_hot h 13 (by decide)
  have r650 := mixed_chosen h false 13 (by decide)
  have r651 := mixed_chosen h true 13 (by decide)
  have r652 := mixed_opposite_cap h 13 (by decide)
  have r654 := mixed_one_hot h 14 (by decide)
  have r655 := mixed_chosen h false 14 (by decide)
  have r656 := mixed_chosen h true 14 (by decide)
  have r657 := mixed_opposite_cap h 14 (by decide)
  have r658 := total_cap h 15
  have r661 := exposure_link false 0 3 (pure := L013) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 1 (pure := L013) (K := K) (by decide) (by decide)
  have r664 := exposure_link false 0 2 (pure := L013) (K := K) (by decide) (by decide)
  have r665 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r667 := exposure_link true 3 0 (pure := L013) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L013) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 7 0 (pure := L013) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 9 0 (pure := L013) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 11 0 (pure := L013) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 15 0 (pure := L013) (K := K) (by decide) (by decide)
  have r684 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 9), (true, 11), (true, 15)}
  have r689 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r690 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r696 := (midpoint_caps h 0 9 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r827 := mixed_free_selector h false 2 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper9 := chosen_zero_of_other_pure h false 9 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper22 := chosen_upper_mixed h true 6 (by decide)
  have upper26 := chosen_upper_mixed h true 10 (by decide)
  have upper30 := chosen_upper_mixed h true 14 (by decide)
  have upper260 := mix_upper (K := K) (pure := L013) 6 1 5
  have upper280 := mix_upper (K := K) (pure := L013) 10 1 5
  have upper310 := mix_upper (K := K) (pure := L013) 14 1 5
  have lower17 := chosen_lower_mixed h true 1 (by decide)
  have lower29 := chosen_lower_mixed h true 13 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L013) (.opposite false 3)
  have lower39 := eval_nonneg (K := K) (pure := L013) (.opposite false 7)
  have lower43 := eval_nonneg (K := K) (pure := L013) (.opposite false 11)
  have lower47 := eval_nonneg (K := K) (pure := L013) (.opposite false 15)
  have lower48 := eval_nonneg (K := K) (pure := L013) (.opposite true 0)
  have lower104 := eval_nonneg (K := K) (pure := L013) (.edge false 2 0)
  have lower105 := eval_nonneg (K := K) (pure := L013) (.edge false 2 1)
  have lower112 := eval_nonneg (K := K) (pure := L013) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L013) (.edge false 4 2)
  have lower120 := eval_nonneg (K := K) (pure := L013) (.edge false 6 0)
  have lower128 := eval_nonneg (K := K) (pure := L013) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L013) (.edge false 8 3)
  have lower136 := eval_nonneg (K := K) (pure := L013) (.edge false 10 0)
  have lower144 := eval_nonneg (K := K) (pure := L013) (.edge false 12 0)
  have lower152 := eval_nonneg (K := K) (pure := L013) (.edge false 14 0)
  have lower160 := eval_nonneg (K := K) (pure := L013) (.edge true 0 0)
  have lower165 := eval_nonneg (K := K) (pure := L013) (.edge true 1 1)
  have lower168 := eval_nonneg (K := K) (pure := L013) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L013) (.edge true 2 1)
  have lower176 := eval_nonneg (K := K) (pure := L013) (.edge true 4 0)
  have lower181 := eval_nonneg (K := K) (pure := L013) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L013) (.edge true 6 0)
  have lower185 := eval_nonneg (K := K) (pure := L013) (.edge true 6 1)
  have lower192 := eval_nonneg (K := K) (pure := L013) (.edge true 8 0)
  have lower197 := eval_nonneg (K := K) (pure := L013) (.edge true 9 1)
  have lower200 := eval_nonneg (K := K) (pure := L013) (.edge true 10 0)
  have lower201 := eval_nonneg (K := K) (pure := L013) (.edge true 10 1)
  have lower208 := eval_nonneg (K := K) (pure := L013) (.edge true 12 0)
  have lower213 := eval_nonneg (K := K) (pure := L013) (.edge true 13 1)
  have lower216 := eval_nonneg (K := K) (pure := L013) (.edge true 14 0)
  have lower217 := eval_nonneg (K := K) (pure := L013) (.edge true 14 1)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L013) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L013) (.mix 1 1 2)
  have lower231 := eval_nonneg (K := K) (pure := L013) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L013) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L013) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L013) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L013) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L013) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L013) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L013) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L013) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L013) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L013) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L013) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L013) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L013) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L013) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L013) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L013) (.mix 6 1 3)
  have lower261 := eval_nonneg (K := K) (pure := L013) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L013) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L013) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L013) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L013) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L013) (.mix 8 1 3)
  have lower271 := eval_nonneg (K := K) (pure := L013) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L013) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L013) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L013) (.mix 10 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L013) (.mix 10 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L013) (.mix 10 1 3)
  have lower281 := eval_nonneg (K := K) (pure := L013) (.mix 10 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L013) (.mix 10 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L013) (.mix 10 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L013) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L013) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L013) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L013) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L013) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L013) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L013) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L013) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L013) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L013) (.mix 13 1 2)
  have lower301 := eval_nonneg (K := K) (pure := L013) (.mix 13 2 1)
  have lower306 := eval_nonneg (K := K) (pure := L013) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L013) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L013) (.mix 14 1 3)
  have lower311 := eval_nonneg (K := K) (pure := L013) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L013) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L013) (.mix 14 3 1)
  have lower317 := eval_nonneg (K := K) (pure := L013) (.exposure true 3)
  have lower322 := eval_nonneg (K := K) (pure := L013) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r14 r18 r22 r25 r26 r27 r32 r43 r44 r61 r62 r63 r79 r80 r97 r98 r99 r104 r115 r116 r121 r125 r133 r134 r135 r151 r152 r169 r170 r171 r176 r187 r188 r193 r201 r205 r206 r207 r223 r224 r241 r242 r243 r244 r248 r259 r260 r265 r277 r278 r279 r295 r297 r298 r300 r301 r302 r320 r321 r338 r339 r356 r357 r360 r364 r375 r393 r394 r411 r412 r429 r430 r433 r437 r448 r466 r467 r484 r485 r502 r503 r506 r510 r521 r539 r540 r557 r558 r575 r576 r579 r583 r594 r599 r600 r601 r602 r604 r605 r606 r607 r608 r612 r613 r614 r616 r620 r621 r622 r623 r624 r628 r629 r630 r632 r636 r637 r638 r639 r640 r644 r645 r646 r648 r649 r650 r651 r652 r654 r655 r656 r657 r658 r661 r663 r664 r665 r667 r670 r673 r675 r679 r682 r684 r689 r690 r696 r827 upper3 upper5 upper7 upper9 upper11 upper15 upper16 upper22 upper26 upper30 upper260 upper280 upper310 lower17 lower29 lower35 lower39 lower43 lower47 lower48 lower104 lower105 lower112 lower114 lower120 lower128 lower131 lower136 lower144 lower152 lower160 lower165 lower168 lower169 lower176 lower181 lower184 lower185 lower192 lower197 lower200 lower201 lower208 lower213 lower216 lower217 lower224 lower226 lower227 lower231 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower251 lower252 lower253 lower256 lower257 lower258 lower261 lower262 lower263 lower266 lower267 lower268 lower271 lower272 lower273 lower276 lower277 lower278 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower301 lower306 lower307 lower308 lower311 lower312 lower313 lower317 lower322
  have hbad : (0 : ℤ) ≤ -576404 := by
    linear_combination
      119154 * (-r0) + 25032 * (-r1)
      + 14682 * (-r3) + 4470 * (-r4)
      + 18774 * r14 + 12516 * r18
      + 12516 * r22 + 14682 * r25
      + 14682 * (-r26) + 29364 * r27
      + 8940 * r32 + 8046 * (-r43)
      + 14304 * r44 + 10212 * r61
      + 10212 * (-r62) + 39198 * r63
      + 12516 * (-r79) + 12516 * r80
      + 14682 * r97 + 14682 * (-r98)
      + 41880 * r99 + 8940 * r104
      + 8046 * (-r115) + 8046 * r116
      + 8940 * r121 + 6258 * r125
      + 10212 * r133 + 10212 * (-r134)
      + 32940 * r135 + 12516 * (-r151)
      + 12516 * r152 + 14682 * r169
      + 14682 * (-r170) + 41880 * r171
      + 8940 * r176 + 8046 * (-r187)
      + 8046 * r188 + 8940 * r193
      + 6258 * r201 + 10212 * r205
      + 10212 * (-r206) + 32940 * r207
      + 12516 * (-r223) + 12516 * r224
      + 14682 * r241 + 14682 * (-r242)
      + 29364 * r243 + 12516 * r244
      + 8940 * r248 + 8046 * (-r259)
      + 8046 * r260 + 8940 * r265
      + 10212 * r277 + 10212 * (-r278)
      + 32940 * r279 + 152211 * (-r295)
      + 1497 * (-r297) + 20732 * r298
      + 1497 * (-r300) + 1497 * (-r301)
      + 1497 * (-r302) + 20732 * r320
      + 22229 * (-r321) + 2994 * (-r338)
      + 1497 * r339 + 24620 * r356
      + 26117 * (-r357) + 5385 * r360
      + 2391 * r364 + 1497 * (-r375)
      + 20732 * r393 + 22229 * (-r394)
      + 2994 * (-r411) + 1497 * r412
      + 24620 * r429 + 26117 * (-r430)
      + 5385 * r433 + 2391 * r437
      + 1497 * (-r448) + 20732 * r466
      + 22229 * (-r467) + 2994 * (-r484)
      + 1497 * r485 + 24620 * r502
      + 26117 * (-r503) + 5385 * r506
      + 2391 * r510 + 1497 * (-r521)
      + 20732 * r539 + 22229 * (-r540)
      + 2994 * (-r557) + 1497 * r558
      + 24620 * r575 + 26117 * (-r576)
      + 5385 * r579 + 2391 * r583
      + 446380 * (-r594) + 571284 * r599
      + 54408 * r600 + 54408 * r601
      + 27204 * r602 + 819291 * r604
      + 162066 * r605 + 161193 * r606
      + 894 * r607 + 78351 * r608
      + 783510 * r612 + 156702 * r613
      + 156702 * r614 + 64983 * r616
      + 802284 * r620 + 158490 * r621
      + 158490 * r622 + 894 * r623
      + 78351 * r624 + 783510 * r628
      + 156702 * r629 + 156702 * r630
      + 48141 * r632 + 802284 * r636
      + 158490 * r637 + 158490 * r638
      + 894 * r639 + 78351 * r640
      + 940212 * r644 + 156702 * r645
      + 156702 * r646 + 33684 * r648
      + 743274 * r649 + 70788 * r650
      + 70788 * r651 + 35394 * r652
      + 770994 * r654 + 152232 * r655
      + 152232 * r656 + 894 * r657
      + 78351 * r658 + 156702 * r661
      + 156786 * r663 + 156702 * r664
      + 52248 * r665 + 141504 * r667
      + 156702 * r670 + 156702 * r673
      + 156702 * r675 + 156702 * r679
      + 150444 * r682 + 156702 * r684
      + 16842 * r689 + 4095 * r690
      + 20937 * r696 + 6258 * r827
      + 49365 * upper3 + 43815 * upper5
      + 43107 * upper7 + 26973 * upper9
      + 43107 * upper11 + 43107 * upper15
      + 106638 * upper16 + 2703 * upper22
      + 2703 * upper26 + 8961 * upper30
      + 156702 * upper260 + 156702 * upper280
      + 150444 * upper310 + 14457 * lower17
      + 14457 * lower29 + 13743 * lower35
      + 13743 * lower39 + 13743 * lower43
      + 13743 * lower47 + 25032 * lower48
      + 3576 * lower104 + 3576 * lower105
      + 12516 * lower112 + 12516 * lower114
      + 3576 * lower120 + 12516 * lower128
      + 12516 * lower131 + 3576 * lower136
      + 12516 * lower144 + 3576 * lower152
      + 44458 * lower160 + 5385 * lower165
      + 49843 * lower168 + 2994 * lower169
      + 44458 * lower176 + 5385 * lower181
      + 49843 * lower184 + 2994 * lower185
      + 44458 * lower192 + 5385 * lower197
      + 49843 * lower200 + 2994 * lower201
      + 44458 * lower208 + 5385 * lower213
      + 49843 * lower216 + 2994 * lower217
      + 5330 * lower224 + 54408 * lower226
      + 27204 * lower227 + 27204 * lower231
      + 482622 * lower236 + 322323 * lower237
      + 162024 * lower238 + 2619 * lower239
      + 321450 * lower241 + 161151 * lower242
      + 160278 * lower243 + 470106 * lower246
      + 313404 * lower247 + 156702 * lower248
      + 313404 * lower251 + 156702 * lower252
      + 156702 * lower253 + 471894 * lower256
      + 314298 * lower257 + 156702 * lower258
      + 314298 * lower261 + 156702 * lower262
      + 156702 * lower263 + 470106 * lower266
      + 313404 * lower267 + 156702 * lower268
      + 313404 * lower271 + 156702 * lower272
      + 156702 * lower273 + 471894 * lower276
      + 314298 * lower277 + 156702 * lower278
      + 314298 * lower281 + 156702 * lower282
      + 156702 * lower283 + 626808 * lower286
      + 470106 * lower287 + 313404 * lower288
      + 156702 * lower289 + 470106 * lower291
      + 313404 * lower292 + 313404 * lower293
      + 156702 * lower294 + 70788 * lower296
      + 35394 * lower297 + 35394 * lower301
      + 453120 * lower306 + 301782 * lower307
      + 150444 * lower308 + 301782 * lower311
      + 150444 * lower312 + 150444 * lower313
      + 15198 * lower317 + 6258 * lower322
  omega

private abbrev L021 (c : Bool) : Finset Mask := if c then {3, 7, 11, 12, 13, 14} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_7_11_12_13_14 {K : Counts}
    (h : Admissible K L021) (hb : ProbeBounds K) : False := by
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
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r99 := edge_source h false 5 0
  have r107 := edge_source h false 5 2
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r171 := edge_source h false 9 0
  have r183 := edge_source h false 9 3
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r233 := edge_source h false 12 2
  have r237 := edge_source h false 12 3
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r277 := chosen_degree h false 15
  have r280 := edge_target h false 15 0
  have r284 := edge_target h false 15 1
  have r288 := edge_target h false 15 2
  have r292 := edge_target h false 15 3
  have r295 := chosen_sum h true
  have r296 := opposite_sum h true
  have r297 := free_sum h true
  have r302 := chosen_degree h true 0
  have r303 := opposite_degree h true 0
  have r321 := opposite_degree h true 1
  have r339 := opposite_degree h true 2
  have r356 := chosen_degree h true 3
  have r357 := opposite_degree h true 3
  have r360 := edge_target h true 3 0
  have r364 := edge_target h true 3 1
  have r376 := opposite_degree h true 4
  have r393 := chosen_degree h true 5
  have r411 := chosen_degree h true 6
  have r430 := opposite_degree h true 7
  have r448 := opposite_degree h true 8
  have r465 := chosen_degree h true 9
  have r483 := chosen_degree h true 10
  have r502 := opposite_degree h true 11
  have r519 := chosen_degree h true 12
  have r520 := opposite_degree h true 12
  have r531 := edge_target h true 12 2
  have r535 := edge_target h true 12 3
  have r539 := opposite_degree h true 13
  have r557 := opposite_degree h true 14
  have r574 := chosen_degree h true 15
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
  have r615 := mixed_one_hot h 5 (by decide)
  have r616 := mixed_chosen h false 5 (by decide)
  have r617 := mixed_chosen h true 5 (by decide)
  have r618 := mixed_opposite_cap h 5 (by decide)
  have r620 := mixed_one_hot h 6 (by decide)
  have r621 := mixed_chosen h false 6 (by decide)
  have r622 := mixed_chosen h true 6 (by decide)
  have r623 := mixed_opposite_cap h 6 (by decide)
  have r624 := total_cap h 7
  have r625 := exposed_joint_cap h true 7 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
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
  have r643 := exposed_joint_cap h true 11 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r645 := total_cap h 12
  have r648 := total_cap h 13
  have r649 := exposed_joint_cap h true 13 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r651 := total_cap h 14
  have r652 := exposed_joint_cap h true 14 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r655 := mixed_one_hot h 15 (by decide)
  have r656 := mixed_chosen h false 15 (by decide)
  have r657 := mixed_chosen h true 15 (by decide)
  have r658 := mixed_opposite_cap h 15 (by decide)
  have r659 := exposure_link false 0 3 (pure := L021) (K := K) (by decide) (by decide)
  have r660 := exposure_link false 0 0 (pure := L021) (K := K) (by decide) (by decide)
  have r661 := exposure_link false 0 1 (pure := L021) (K := K) (by decide) (by decide)
  have r662 := exposure_link false 0 2 (pure := L021) (K := K) (by decide) (by decide)
  have r664 := exposure_link true 3 1 (pure := L021) (K := K) (by decide) (by decide)
  have r665 := exposure_link true 3 0 (pure := L021) (K := K) (by decide) (by decide)
  have r668 := exposure_link true 7 0 (pure := L021) (K := K) (by decide) (by decide)
  have r671 := exposure_link true 11 1 (pure := L021) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 12 2 (pure := L021) (K := K) (by decide) (by decide)
  have r676 := exposure_link true 12 3 (pure := L021) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 13 3 (pure := L021) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 14 2 (pure := L021) (K := K) (by decide) (by decide)
  have r686 := exposure_sum h {(false, 0), (true, 3), (true, 7), (true, 11), (true, 12), (true, 13), (true, 14)}
  have r688 := (midpoint_caps h 0 3 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r692 := (midpoint_caps h 0 12 8 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r789 := edge_overlap h true 7 2
  have r806 := edge_overlap h true 11 3
  have r811 := edge_overlap h true 13 0
  have r816 := edge_overlap h true 14 1
  have r824 := mixed_free_selector h true 1 (by decide)
  have r826 := mixed_free_selector h true 2 (by decide)
  have r828 := mixed_free_selector h true 4 (by decide)
  have r830 := mixed_free_selector h true 5 (by decide)
  have r832 := mixed_free_selector h true 6 (by decide)
  have r834 := mixed_free_selector h true 8 (by decide)
  have r836 := mixed_free_selector h true 9 (by decide)
  have r838 := mixed_free_selector h true 10 (by decide)
  have r839 := mixed_free_selector h false 15 (by decide)
  have r840 := mixed_free_selector h true 15 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper12 := chosen_zero_of_other_pure h false 12 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper14 := chosen_zero_of_other_pure h false 14 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L021) (.opposite false 3)
  have lower39 := eval_nonneg (K := K) (pure := L021) (.opposite false 7)
  have lower43 := eval_nonneg (K := K) (pure := L021) (.opposite false 11)
  have lower44 := eval_nonneg (K := K) (pure := L021) (.opposite false 12)
  have lower45 := eval_nonneg (K := K) (pure := L021) (.opposite false 13)
  have lower46 := eval_nonneg (K := K) (pure := L021) (.opposite false 14)
  have lower71 := eval_nonneg (K := K) (pure := L021) (.free false 7)
  have lower75 := eval_nonneg (K := K) (pure := L021) (.free false 11)
  have lower77 := eval_nonneg (K := K) (pure := L021) (.free false 13)
  have lower78 := eval_nonneg (K := K) (pure := L021) (.free false 14)
  have lower100 := eval_nonneg (K := K) (pure := L021) (.edge false 1 0)
  have lower105 := eval_nonneg (K := K) (pure := L021) (.edge false 2 1)
  have lower114 := eval_nonneg (K := K) (pure := L021) (.edge false 4 2)
  have lower131 := eval_nonneg (K := K) (pure := L021) (.edge false 8 3)
  have lower160 := eval_nonneg (K := K) (pure := L021) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L021) (.edge true 0 1)
  have lower162 := eval_nonneg (K := K) (pure := L021) (.edge true 0 2)
  have lower163 := eval_nonneg (K := K) (pure := L021) (.edge true 0 3)
  have lower164 := eval_nonneg (K := K) (pure := L021) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L021) (.edge true 1 1)
  have lower168 := eval_nonneg (K := K) (pure := L021) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L021) (.edge true 2 1)
  have lower178 := eval_nonneg (K := K) (pure := L021) (.edge true 4 2)
  have lower179 := eval_nonneg (K := K) (pure := L021) (.edge true 4 3)
  have lower181 := eval_nonneg (K := K) (pure := L021) (.edge true 5 1)
  have lower183 := eval_nonneg (K := K) (pure := L021) (.edge true 5 3)
  have lower184 := eval_nonneg (K := K) (pure := L021) (.edge true 6 0)
  have lower187 := eval_nonneg (K := K) (pure := L021) (.edge true 6 3)
  have lower194 := eval_nonneg (K := K) (pure := L021) (.edge true 8 2)
  have lower195 := eval_nonneg (K := K) (pure := L021) (.edge true 8 3)
  have lower197 := eval_nonneg (K := K) (pure := L021) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L021) (.edge true 9 2)
  have lower200 := eval_nonneg (K := K) (pure := L021) (.edge true 10 0)
  have lower202 := eval_nonneg (K := K) (pure := L021) (.edge true 10 2)
  have lower220 := eval_nonneg (K := K) (pure := L021) (.edge true 15 0)
  have lower221 := eval_nonneg (K := K) (pure := L021) (.edge true 15 1)
  have lower222 := eval_nonneg (K := K) (pure := L021) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L021) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L021) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L021) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L021) (.mix 1 1 3)
  have lower231 := eval_nonneg (K := K) (pure := L021) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L021) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L021) (.mix 1 3 1)
  have lower234 := eval_nonneg (K := K) (pure := L021) (.mix 1 4 1)
  have lower236 := eval_nonneg (K := K) (pure := L021) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L021) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L021) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L021) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L021) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L021) (.mix 2 3 1)
  have lower244 := eval_nonneg (K := K) (pure := L021) (.mix 2 4 1)
  have lower246 := eval_nonneg (K := K) (pure := L021) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L021) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L021) (.mix 4 1 3)
  have lower251 := eval_nonneg (K := K) (pure := L021) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L021) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L021) (.mix 4 3 1)
  have lower254 := eval_nonneg (K := K) (pure := L021) (.mix 4 4 1)
  have lower256 := eval_nonneg (K := K) (pure := L021) (.mix 5 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L021) (.mix 5 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L021) (.mix 5 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L021) (.mix 5 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L021) (.mix 5 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L021) (.mix 5 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L021) (.mix 5 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L021) (.mix 6 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L021) (.mix 6 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L021) (.mix 6 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L021) (.mix 6 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L021) (.mix 6 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L021) (.mix 6 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L021) (.mix 6 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L021) (.mix 8 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L021) (.mix 8 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L021) (.mix 8 1 3)
  have lower281 := eval_nonneg (K := K) (pure := L021) (.mix 8 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L021) (.mix 8 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L021) (.mix 8 3 1)
  have lower284 := eval_nonneg (K := K) (pure := L021) (.mix 8 4 1)
  have lower286 := eval_nonneg (K := K) (pure := L021) (.mix 9 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L021) (.mix 9 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L021) (.mix 9 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L021) (.mix 9 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L021) (.mix 9 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L021) (.mix 9 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L021) (.mix 9 3 1)
  have lower296 := eval_nonneg (K := K) (pure := L021) (.mix 10 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L021) (.mix 10 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L021) (.mix 10 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L021) (.mix 10 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L021) (.mix 10 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L021) (.mix 10 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L021) (.mix 10 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L021) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L021) (.mix 15 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L021) (.mix 15 1 3)
  have lower311 := eval_nonneg (K := K) (pure := L021) (.mix 15 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L021) (.mix 15 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L021) (.mix 15 3 1)
  have lower316 := eval_nonneg (K := K) (pure := L021) (.exposure false 0)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r6 r7 r8 r10 r14 r18 r22 r25 r26 r43 r44 r63 r67 r79 r80 r99 r107 r121 r125 r133 r134 r151 r152 r171 r183 r193 r201 r205 r206 r233 r237 r241 r242 r259 r260 r277 r280 r284 r288 r292 r295 r296 r297 r302 r303 r321 r339 r356 r357 r360 r364 r376 r393 r411 r430 r448 r465 r483 r502 r519 r520 r531 r535 r539 r557 r574 r592 r597 r598 r599 r600 r602 r603 r604 r605 r606 r610 r611 r612 r613 r615 r616 r617 r618 r620 r621 r622 r623 r624 r625 r628 r629 r630 r631 r633 r634 r635 r636 r638 r639 r640 r641 r642 r643 r645 r648 r649 r651 r652 r655 r656 r657 r658 r659 r660 r661 r662 r664 r665 r668 r671 r675 r676 r679 r682 r686 r688 r692 r789 r806 r811 r816 r824 r826 r828 r830 r832 r834 r836 r838 r839 r840 upper3 upper7 upper11 upper12 upper13 upper14 lower35 lower39 lower43 lower44 lower45 lower46 lower71 lower75 lower77 lower78 lower100 lower105 lower114 lower131 lower160 lower161 lower162 lower163 lower164 lower165 lower168 lower169 lower178 lower179 lower181 lower183 lower184 lower187 lower194 lower195 lower197 lower198 lower200 lower202 lower220 lower221 lower222 lower223 lower224 lower226 lower227 lower228 lower231 lower232 lower233 lower234 lower236 lower237 lower238 lower241 lower242 lower243 lower244 lower246 lower247 lower248 lower251 lower252 lower253 lower254 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower281 lower282 lower283 lower284 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower311 lower312 lower313 lower316
  have hbad : (0 : ℤ) ≤ -538 := by
    linear_combination
      3898 * (-r0) + 1598 * (-r1)
      + 31 * (-r3) + 31 * (-r4)
      + 31 * (-r5) + 31 * (-r6)
      + 78 * r7 + 78 * (-r8)
      + 140 * r10 + 140 * r14
      + 140 * r18 + 140 * r22
      + 31 * (-r25) + 31 * r26
      + 31 * (-r43) + 31 * r44
      + 62 * r63 + 62 * r67
      + 31 * (-r79) + 31 * r80
      + 62 * r99 + 62 * r107
      + 62 * r121 + 62 * r125
      + 31 * (-r133) + 31 * (-r134)
      + 31 * (-r151) + 31 * r152
      + 62 * r171 + 62 * r183
      + 62 * r193 + 62 * r201
      + 31 * (-r205) + 31 * (-r206)
      + 62 * r233 + 62 * r237
      + 31 * (-r241) + 31 * (-r242)
      + 31 * (-r259) + 31 * (-r260)
      + 234 * r277 + 234 * r280
      + 234 * r284 + 234 * r288
      + 234 * r292 + 3379 * (-r295)
      + 1598 * (-r296) + 173 * (-r297)
      + 95 * (-r302) + 78 * (-r303)
      + 63 * r321 + 63 * r339
      + 173 * r356 + 346 * (-r357)
      + 236 * r360 + 236 * r364
      + 63 * r376 + 63 * (-r393)
      + 63 * (-r411) + 173 * (-r430)
      + 63 * r448 + 63 * (-r465)
      + 63 * (-r483) + 173 * (-r502)
      + 173 * r519 + 346 * (-r520)
      + 236 * r531 + 236 * r535
      + 173 * (-r539) + 173 * (-r557)
      + 61 * r574 + 15796 * (-r592)
      + 19198 * r597 + 2159 * r598
      + 2255 * r599 + 729 * r600
      + 38434 * r602 + 3991 * r603
      + 4087 * r604 + 1645 * r605
      + 1028 * r606 + 38434 * r610
      + 3991 * r611 + 4087 * r612
      + 1645 * r613 + 37564 * r615
      + 4022 * r616 + 3898 * r617
      + 1598 * r618 + 37564 * r620
      + 4022 * r621 + 3898 * r622
      + 1598 * r623 + 1201 * r624
      + 916 * r625 + 19198 * r628
      + 2159 * r629 + 2255 * r630
      + 729 * r631 + 37564 * r633
      + 4022 * r634 + 3898 * r635
      + 1598 * r636 + 37564 * r638
      + 4022 * r639 + 3898 * r640
      + 1598 * r641 + 1201 * r642
      + 916 * r643 + 1028 * r645
      + 1201 * r648 + 916 * r649
      + 1201 * r651 + 916 * r652
      + 37068 * r655 + 3898 * r656
      + 3898 * r657 + 1598 * r658
      + 89 * r659 + 89 * r660
      + 89 * r661 + 89 * r662
      + 413 * r664 + 413 * r665
      + 826 * r668 + 826 * r671
      + 413 * r675 + 413 * r676
      + 826 * r679 + 826 * r682
      + 826 * r686 + 916 * r688
      + 916 * r692 + 346 * r789
      + 346 * r806 + 346 * r811
      + 346 * r816 + 236 * r824
      + 236 * r826 + 236 * r828
      + 110 * r830 + 110 * r832
      + 236 * r834 + 110 * r836
      + 110 * r838 + 234 * r839
      + 234 * r840 + 1162 * upper3
      + 958 * upper7 + 958 * upper11
      + 1162 * upper12 + 958 * upper13
      + 958 * upper14 + 346 * lower35
      + 192 * lower39 + 192 * lower43
      + 346 * lower44 + 192 * lower45
      + 192 * lower46 + 62 * lower71
      + 62 * lower75 + 62 * lower77
      + 62 * lower78 + 78 * lower100
      + 78 * lower105 + 78 * lower114
      + 78 * lower131 + 32 * lower160
      + 32 * lower161 + 32 * lower162
      + 32 * lower163 + 78 * lower164
      + 346 * lower165 + 346 * lower168
      + 78 * lower169 + 78 * lower178
      + 346 * lower179 + 236 * lower181
      + 236 * lower183 + 236 * lower184
      + 236 * lower187 + 346 * lower194
      + 78 * lower195 + 236 * lower197
      + 236 * lower198 + 236 * lower200
      + 236 * lower202 + 112 * lower220
      + 112 * lower221 + 112 * lower222
      + 112 * lower223 + 816 * lower224
      + 3849 * lower226 + 2323 * lower227
      + 797 * lower228 + 2419 * lower231
      + 893 * lower232 + 989 * lower233
      + 288 * lower234 + 5681 * lower236
      + 3239 * lower237 + 797 * lower238
      + 3335 * lower241 + 893 * lower242
      + 989 * lower243 + 288 * lower244
      + 5681 * lower246 + 3239 * lower247
      + 797 * lower248 + 3335 * lower251
      + 893 * lower252 + 989 * lower253
      + 288 * lower254 + 5674 * lower256
      + 3374 * lower257 + 1074 * lower258
      + 372 * lower259 + 3250 * lower261
      + 950 * lower262 + 826 * lower263
      + 5674 * lower266 + 3374 * lower267
      + 1074 * lower268 + 372 * lower269
      + 3250 * lower271 + 950 * lower272
      + 826 * lower273 + 3849 * lower276
      + 2323 * lower277 + 797 * lower278
      + 2419 * lower281 + 893 * lower282
      + 989 * lower283 + 288 * lower284
      + 5674 * lower286 + 3374 * lower287
      + 1074 * lower288 + 372 * lower289
      + 3250 * lower291 + 950 * lower292
      + 826 * lower293 + 5674 * lower296
      + 3374 * lower297 + 1074 * lower298
      + 372 * lower299 + 3250 * lower301
      + 950 * lower302 + 826 * lower303
      + 5302 * lower306 + 3002 * lower307
      + 702 * lower308 + 3002 * lower311
      + 702 * lower312 + 702 * lower313
      + 470 * lower316
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
