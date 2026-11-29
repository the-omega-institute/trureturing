/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/ExposedRays/Batch08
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

private abbrev L053 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 11, 15} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_11_15 {K : Counts}
    (h : Admissible K L053) (hb : ProbeBounds K) : False := by
  have r0 := chosen_sum h false
  have r1 := opposite_sum h false
  have r3 := edge_sum h false 0
  have r4 := edge_sum h false 1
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
  have r99 := edge_source h false 5 0
  have r104 := edge_target h false 5 1
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
  have r140 := edge_target h false 7 1
  have r151 := chosen_degree h false 8
  have r152 := opposite_degree h false 8
  have r169 := chosen_degree h false 9
  have r170 := opposite_degree h false 9
  have r171 := edge_source h false 9 0
  have r190 := edge_target h false 10 0
  have r193 := edge_source h false 10 1
  have r201 := edge_source h false 10 3
  have r205 := chosen_degree h false 11
  have r206 := opposite_degree h false 11
  have r208 := edge_target h false 11 0
  have r211 := edge_source h false 11 1
  have r223 := chosen_degree h false 12
  have r224 := opposite_degree h false 12
  have r241 := chosen_degree h false 13
  have r242 := opposite_degree h false 13
  have r243 := edge_source h false 13 0
  have r244 := edge_target h false 13 0
  have r248 := edge_target h false 13 1
  have r252 := edge_target h false 13 2
  have r256 := edge_target h false 13 3
  have r259 := chosen_degree h false 14
  have r260 := opposite_degree h false 14
  have r262 := edge_target h false 14 0
  have r265 := edge_source h false 14 1
  have r266 := edge_target h false 14 1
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
  have r375 := chosen_degree h true 4
  have r376 := opposite_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r404 := edge_target h true 5 2
  have r408 := edge_target h true 5 3
  have r412 := opposite_degree h true 6
  have r429 := chosen_degree h true 7
  have r430 := opposite_degree h true 7
  have r433 := edge_target h true 7 0
  have r448 := chosen_degree h true 8
  have r449 := opposite_degree h true 8
  have r467 := opposite_degree h true 9
  have r484 := chosen_degree h true 10
  have r485 := opposite_degree h true 10
  have r495 := edge_target h true 10 2
  have r499 := edge_target h true 10 3
  have r502 := chosen_degree h true 11
  have r503 := opposite_degree h true 11
  have r510 := edge_target h true 11 1
  have r521 := chosen_degree h true 12
  have r522 := opposite_degree h true 12
  have r539 := chosen_degree h true 13
  have r557 := chosen_degree h true 14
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
  have r615 := mixed_opposite_cap h 4 (by decide)
  have r616 := total_cap h 5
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
  have r637 := total_cap h 10
  have r640 := total_cap h 11
  have r644 := mixed_one_hot h 12 (by decide)
  have r645 := mixed_chosen h false 12 (by decide)
  have r646 := mixed_chosen h true 12 (by decide)
  have r647 := mixed_opposite_cap h 12 (by decide)
  have r649 := mixed_one_hot h 13 (by decide)
  have r650 := mixed_chosen h false 13 (by decide)
  have r651 := mixed_chosen h true 13 (by decide)
  have r652 := mixed_opposite_cap h 13 (by decide)
  have r654 := mixed_one_hot h 14 (by decide)
  have r655 := mixed_chosen h false 14 (by decide)
  have r656 := mixed_chosen h true 14 (by decide)
  have r657 := mixed_opposite_cap h 14 (by decide)
  have r658 := total_cap h 15
  have r661 := exposure_link false 0 3 (pure := L053) (K := K) (by decide) (by decide)
  have r664 := exposure_link false 0 2 (pure := L053) (K := K) (by decide) (by decide)
  have r665 := exposure_cap h false 0 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r666 := exposure_link true 3 1 (pure := L053) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 3 0 (pure := L053) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L053) (K := K) (by decide) (by decide)
  have r673 := exposure_link true 7 0 (pure := L053) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 10 1 (pure := L053) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 11 1 (pure := L053) (K := K) (by decide) (by decide)
  have r681 := exposure_link true 15 1 (pure := L053) (K := K) (by decide) (by decide)
  have r682 := exposure_link true 15 0 (pure := L053) (K := K) (by decide) (by decide)
  have r684 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 10), (true, 11), (true, 15)}
  have r692 := (midpoint_caps h 0 5 4 2 0 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r694 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r782 := edge_overlap h true 5 1
  have r801 := edge_overlap h true 10 0
  have r826 := mixed_free_selector h true 1 (by decide)
  have r828 := mixed_free_selector h true 2 (by decide)
  have r832 := mixed_free_selector h true 6 (by decide)
  have r836 := mixed_free_selector h true 9 (by decide)
  have r838 := mixed_free_selector h true 12 (by decide)
  have r840 := mixed_free_selector h true 13 (by decide)
  have r842 := mixed_free_selector h true 14 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper15 := chosen_zero_of_other_pure h false 15 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have lower35 := eval_nonneg (K := K) (pure := L053) (.opposite false 3)
  have lower37 := eval_nonneg (K := K) (pure := L053) (.opposite false 5)
  have lower39 := eval_nonneg (K := K) (pure := L053) (.opposite false 7)
  have lower42 := eval_nonneg (K := K) (pure := L053) (.opposite false 10)
  have lower43 := eval_nonneg (K := K) (pure := L053) (.opposite false 11)
  have lower47 := eval_nonneg (K := K) (pure := L053) (.opposite false 15)
  have lower102 := eval_nonneg (K := K) (pure := L053) (.edge false 1 2)
  have lower107 := eval_nonneg (K := K) (pure := L053) (.edge false 2 3)
  have lower112 := eval_nonneg (K := K) (pure := L053) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L053) (.edge false 4 2)
  have lower119 := eval_nonneg (K := K) (pure := L053) (.edge false 5 3)
  have lower123 := eval_nonneg (K := K) (pure := L053) (.edge false 6 3)
  have lower129 := eval_nonneg (K := K) (pure := L053) (.edge false 8 1)
  have lower131 := eval_nonneg (K := K) (pure := L053) (.edge false 8 3)
  have lower134 := eval_nonneg (K := K) (pure := L053) (.edge false 9 2)
  have lower138 := eval_nonneg (K := K) (pure := L053) (.edge false 10 2)
  have lower144 := eval_nonneg (K := K) (pure := L053) (.edge false 12 0)
  have lower145 := eval_nonneg (K := K) (pure := L053) (.edge false 12 1)
  have lower160 := eval_nonneg (K := K) (pure := L053) (.edge true 0 0)
  have lower161 := eval_nonneg (K := K) (pure := L053) (.edge true 0 1)
  have lower164 := eval_nonneg (K := K) (pure := L053) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L053) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L053) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L053) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L053) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L053) (.edge true 2 3)
  have lower174 := eval_nonneg (K := K) (pure := L053) (.edge true 3 2)
  have lower175 := eval_nonneg (K := K) (pure := L053) (.edge true 3 3)
  have lower176 := eval_nonneg (K := K) (pure := L053) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L053) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L053) (.edge true 4 2)
  have lower181 := eval_nonneg (K := K) (pure := L053) (.edge true 5 1)
  have lower184 := eval_nonneg (K := K) (pure := L053) (.edge true 6 0)
  have lower185 := eval_nonneg (K := K) (pure := L053) (.edge true 6 1)
  have lower186 := eval_nonneg (K := K) (pure := L053) (.edge true 6 2)
  have lower192 := eval_nonneg (K := K) (pure := L053) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L053) (.edge true 8 1)
  have lower195 := eval_nonneg (K := K) (pure := L053) (.edge true 8 3)
  have lower196 := eval_nonneg (K := K) (pure := L053) (.edge true 9 0)
  have lower197 := eval_nonneg (K := K) (pure := L053) (.edge true 9 1)
  have lower199 := eval_nonneg (K := K) (pure := L053) (.edge true 9 3)
  have lower200 := eval_nonneg (K := K) (pure := L053) (.edge true 10 0)
  have lower208 := eval_nonneg (K := K) (pure := L053) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L053) (.edge true 12 1)
  have lower212 := eval_nonneg (K := K) (pure := L053) (.edge true 13 0)
  have lower213 := eval_nonneg (K := K) (pure := L053) (.edge true 13 1)
  have lower215 := eval_nonneg (K := K) (pure := L053) (.edge true 13 3)
  have lower216 := eval_nonneg (K := K) (pure := L053) (.edge true 14 0)
  have lower217 := eval_nonneg (K := K) (pure := L053) (.edge true 14 1)
  have lower218 := eval_nonneg (K := K) (pure := L053) (.edge true 14 2)
  have lower222 := eval_nonneg (K := K) (pure := L053) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L053) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L053) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L053) (.mix 1 1 2)
  have lower228 := eval_nonneg (K := K) (pure := L053) (.mix 1 1 3)
  have lower229 := eval_nonneg (K := K) (pure := L053) (.mix 1 1 4)
  have lower231 := eval_nonneg (K := K) (pure := L053) (.mix 1 2 1)
  have lower232 := eval_nonneg (K := K) (pure := L053) (.mix 1 2 2)
  have lower233 := eval_nonneg (K := K) (pure := L053) (.mix 1 3 1)
  have lower236 := eval_nonneg (K := K) (pure := L053) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L053) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L053) (.mix 2 1 3)
  have lower239 := eval_nonneg (K := K) (pure := L053) (.mix 2 1 4)
  have lower241 := eval_nonneg (K := K) (pure := L053) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L053) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L053) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L053) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L053) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L053) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L053) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L053) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L053) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L053) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L053) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L053) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L053) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L053) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L053) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L053) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L053) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L053) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L053) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L053) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L053) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L053) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L053) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L053) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L053) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L053) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L053) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L053) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L053) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L053) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L053) (.mix 9 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L053) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L053) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L053) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L053) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L053) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L053) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L053) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L053) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L053) (.mix 13 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L053) (.mix 13 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L053) (.mix 13 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L053) (.mix 13 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L053) (.mix 13 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L053) (.mix 13 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L053) (.mix 13 3 1)
  have lower306 := eval_nonneg (K := K) (pure := L053) (.mix 14 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L053) (.mix 14 1 2)
  have lower308 := eval_nonneg (K := K) (pure := L053) (.mix 14 1 3)
  have lower309 := eval_nonneg (K := K) (pure := L053) (.mix 14 1 4)
  have lower311 := eval_nonneg (K := K) (pure := L053) (.mix 14 2 1)
  have lower312 := eval_nonneg (K := K) (pure := L053) (.mix 14 2 2)
  have lower313 := eval_nonneg (K := K) (pure := L053) (.mix 14 3 1)
  have lower317 := eval_nonneg (K := K) (pure := L053) (.exposure true 3)
  have lower319 := eval_nonneg (K := K) (pure := L053) (.exposure true 7)
  have lower321 := eval_nonneg (K := K) (pure := L053) (.exposure true 11)
  have lower322 := eval_nonneg (K := K) (pure := L053) (.exposure true 15)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r10 r14 r18 r22 r25 r26 r27 r43 r44 r49 r61 r62 r63 r67 r79 r80 r99 r104 r107 r115 r116 r121 r133 r134 r135 r140 r151 r152 r169 r170 r171 r190 r193 r201 r205 r206 r208 r211 r223 r224 r241 r242 r243 r244 r248 r252 r256 r259 r260 r262 r265 r266 r270 r274 r277 r278 r279 r283 r295 r296 r297 r298 r299 r302 r303 r312 r316 r320 r321 r338 r339 r356 r357 r360 r364 r375 r376 r393 r394 r404 r408 r412 r429 r430 r433 r448 r449 r467 r484 r485 r495 r499 r502 r503 r510 r521 r522 r539 r557 r575 r576 r579 r583 r594 r599 r600 r601 r602 r604 r605 r606 r607 r608 r612 r613 r614 r615 r616 r620 r621 r622 r623 r624 r628 r629 r630 r631 r633 r634 r635 r636 r637 r640 r644 r645 r646 r647 r649 r650 r651 r652 r654 r655 r656 r657 r658 r661 r664 r665 r666 r667 r670 r673 r675 r679 r681 r682 r684 r692 r694 r782 r801 r826 r828 r832 r836 r838 r840 r842 upper3 upper5 upper7 upper10 upper11 upper15 upper16 lower35 lower37 lower39 lower42 lower43 lower47 lower102 lower107 lower112 lower114 lower119 lower123 lower129 lower131 lower134 lower138 lower144 lower145 lower160 lower161 lower164 lower165 lower166 lower168 lower169 lower171 lower174 lower175 lower176 lower177 lower178 lower181 lower184 lower185 lower186 lower192 lower193 lower195 lower196 lower197 lower199 lower200 lower208 lower209 lower212 lower213 lower215 lower216 lower217 lower218 lower222 lower223 lower224 lower226 lower227 lower228 lower229 lower231 lower232 lower233 lower236 lower237 lower238 lower239 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower306 lower307 lower308 lower309 lower311 lower312 lower313 lower317 lower319 lower321 lower322
  have hbad : (0 : ℤ) ≤ -3034930 := by
    linear_combination
      1346892 * (-r0) + 648660 * (-r1)
      + 61919 * (-r3) + 61919 * (-r4)
      + 70956 * r10 + 70956 * r14
      + 70956 * r18 + 70956 * r22
      + 9037 * (-r25) + 9037 * r26
      + 52882 * r27 + 9037 * (-r43)
      + 9037 * r44 + 52882 * r49
      + 52882 * r61 + 52882 * (-r62)
      + 123838 * r63 + 123838 * r67
      + 70956 * (-r79) + 70956 * r80
      + 132875 * r99 + 9037 * r104
      + 9037 * r107 + 9037 * (-r115)
      + 9037 * r116 + 123838 * r121
      + 52882 * r133 + 52882 * (-r134)
      + 123838 * r135 + 114801 * r140
      + 70956 * (-r151) + 70956 * r152
      + 9037 * (-r169) + 9037 * r170
      + 123838 * r171 + 9037 * r190
      + 132875 * r193 + 9037 * r201
      + 52882 * r205 + 52882 * (-r206)
      + 114801 * r208 + 123838 * r211
      + 70956 * (-r223) + 70956 * r224
      + 12473 * r241 + 12473 * (-r242)
      + 140974 * r243 + 4374 * r244
      + 21510 * r248 + 21510 * r252
      + 12473 * r256 + 12473 * r259
      + 12473 * (-r260) + 21510 * r262
      + 140974 * r265 + 4374 * r266
      + 12473 * r270 + 21510 * r274
      + 52882 * r277 + 52882 * (-r278)
      + 102328 * r279 + 102328 * r283
      + 1377201 * (-r295) + 595995 * (-r296)
      + 20736 * (-r297) + 74791 * r298
      + 74791 * r299 + 3181 * (-r302)
      + 17555 * (-r303) + 26568 * r312
      + 26568 * r316 + 9357 * (-r320)
      + 6426 * (-r321) + 9357 * (-r338)
      + 6426 * (-r339) + 119833 * r356
      + 140569 * (-r357) + 38616 * r360
      + 38616 * r364 + 50485 * (-r375)
      + 29749 * r376 + 45042 * r393
      + 65778 * (-r394) + 38616 * r404
      + 45042 * r408 + 9357 * r412
      + 140569 * r429 + 161305 * (-r430)
      + 75135 * r433 + 50485 * (-r448)
      + 29749 * r449 + 9357 * r467
      + 45042 * r484 + 65778 * (-r485)
      + 45042 * r495 + 38616 * r499
      + 140569 * r502 + 161305 * (-r503)
      + 75135 * r510 + 29749 * (-r521)
      + 50485 * r522 + 9357 * (-r539)
      + 9357 * (-r557) + 119833 * r575
      + 140569 * (-r576) + 45042 * r579
      + 45042 * r583 + 5873686 * (-r594)
      + 14745226 * r599 + 1426885 * r600
      + 1420131 * r601 + 692505 * r602
      + 14745226 * r604 + 1426885 * r605
      + 1420131 * r606 + 692505 * r607
      + 1017702 * r608 + 6530994 * r612
      + 911100 * r613 + 879996 * r614
      + 182418 * r615 + 468999 * r616
      + 14532493 * r620 + 1497841 * r621
      + 1467480 * r622 + 643059 * r623
      + 955494 * r624 + 6530994 * r628
      + 911100 * r629 + 879996 * r630
      + 182418 * r631 + 14532493 * r633
      + 1497841 * r634 + 1467480 * r635
      + 643059 * r636 + 468999 * r637
      + 955494 * r640 + 13390524 * r644
      + 1559760 * r645 + 1590864 * r646
      + 444540 * r647 + 14788066 * r649
      + 1450447 * r650 + 1439409 * r651
      + 686079 * r652 + 14788066 * r654
      + 1450447 * r655 + 1439409 * r656
      + 686079 * r657 + 1017702 * r658
      + 421848 * r661 + 421848 * r664
      + 49572 * r665 + 41875 * r666
      + 41875 * r667 + 546264 * r670
      + 211723 * r673 + 546264 * r675
      + 211723 * r679 + 78289 * r681
      + 78289 * r682 + 546264 * r684
      + 324330 * r692 + 324330 * r694
      + 124416 * r782 + 124416 * r801
      + 4953 * r826 + 4953 * r828
      + 30093 * r832 + 30093 * r836
      + 41472 * r838 + 11379 * r840
      + 11379 * r842 + 418220 * upper3
      + 371145 * upper5 + 356590 * upper7
      + 371145 * upper10 + 356590 * upper11
      + 375200 * upper15 + 142560 * upper16
      + 210396 * lower35 + 17395 * lower37
      + 139151 * lower39 + 17395 * lower42
      + 139151 * lower43 + 167376 * lower47
      + 9037 * lower102 + 9037 * lower107
      + 9037 * lower112 + 70956 * lower114
      + 12473 * lower119 + 21510 * lower123
      + 9037 * lower129 + 70956 * lower131
      + 21510 * lower134 + 12473 * lower138
      + 21510 * lower144 + 21510 * lower145
      + 84398 * lower160 + 84398 * lower161
      + 101703 * lower164 + 224717 * lower165
      + 75135 * lower166 + 224717 * lower168
      + 101703 * lower169 + 75135 * lower171
      + 41472 * lower174 + 41472 * lower175
      + 191054 * lower176 + 115919 * lower177
      + 68040 * lower178 + 66638 * lower181
      + 236096 * lower184 + 45042 * lower185
      + 6426 * lower186 + 115919 * lower192
      + 191054 * lower193 + 68040 * lower195
      + 45042 * lower196 + 236096 * lower197
      + 6426 * lower199 + 66638 * lower200
      + 104540 * lower208 + 104540 * lower209
      + 33663 * lower212 + 224717 * lower213
      + 75135 * lower215 + 224717 * lower216
      + 33663 * lower217 + 75135 * lower218
      + 41472 * lower222 + 41472 * lower223
      + 236808 * lower224 + 1510635 * lower226
      + 783009 * lower227 + 55383 * lower228
      + 20262 * lower229 + 776255 * lower231
      + 48629 * lower232 + 41875 * lower233
      + 1510635 * lower236 + 783009 * lower237
      + 55383 * lower238 + 20262 * lower239
      + 776255 * lower241 + 48629 * lower242
      + 41875 * lower243 + 2003628 * lower246
      + 1306050 * lower247 + 608472 * lower248
      + 93312 * lower249 + 1274946 * lower251
      + 577368 * lower252 + 546264 * lower253
      + 1921287 * lower256 + 1096866 * lower257
      + 272445 * lower258 + 91083 * lower259
      + 1066505 * lower261 + 242084 * lower262
      + 211723 * lower263 + 2003628 * lower266
      + 1306050 * lower267 + 608472 * lower268
      + 93312 * lower269 + 1274946 * lower271
      + 577368 * lower272 + 546264 * lower273
      + 1921287 * lower276 + 1096866 * lower277
      + 272445 * lower278 + 91083 * lower279
      + 1066505 * lower281 + 242084 * lower282
      + 211723 * lower283 + 3571800 * lower286
      + 2425476 * lower287 + 1279152 * lower288
      + 577368 * lower289 + 2456580 * lower291
      + 1310256 * lower292 + 1341360 * lower293
      + 670680 * lower294 + 1607025 * lower296
      + 853695 * lower297 + 100365 * lower298
      + 33114 * lower299 + 842657 * lower301
      + 89327 * lower302 + 78289 * lower303
      + 1607025 * lower306 + 853695 * lower307
      + 100365 * lower308 + 33114 * lower309
      + 842657 * lower311 + 89327 * lower312
      + 78289 * lower313 + 462514 * lower317
      + 334541 * lower319 + 334541 * lower321
      + 389686 * lower322
  omega

private abbrev L061 (c : Bool) : Finset Mask := if c then {3, 5, 7, 10, 11, 13} else {0}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 24000000 in
-- Combine one exact certificate's signed and nonnegative row weights.
theorem no_layout_3_5_7_10_11_13 {K : Counts}
    (h : Admissible K L061) (hb : ProbeBounds K) : False := by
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
  have r27 := edge_source h false 1 0
  have r32 := edge_target h false 1 1
  have r36 := edge_target h false 1 2
  have r43 := chosen_degree h false 2
  have r44 := opposite_degree h false 2
  have r46 := edge_target h false 2 0
  have r53 := edge_source h false 2 2
  have r54 := edge_target h false 2 2
  have r63 := edge_source h false 3 0
  have r67 := edge_source h false 3 1
  have r72 := edge_target h false 3 2
  have r79 := chosen_degree h false 4
  have r80 := opposite_degree h false 4
  have r86 := edge_target h false 4 1
  have r99 := edge_source h false 5 0
  have r104 := edge_target h false 5 1
  have r107 := edge_source h false 5 2
  have r115 := chosen_degree h false 6
  have r116 := opposite_degree h false 6
  have r121 := edge_source h false 6 1
  have r125 := edge_source h false 6 2
  have r133 := chosen_degree h false 7
  have r134 := opposite_degree h false 7
  have r135 := edge_source h false 7 0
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
  have r190 := edge_target h false 10 0
  have r193 := edge_source h false 10 1
  have r197 := edge_source h false 10 2
  have r208 := edge_target h false 11 0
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
  have r266 := edge_target h false 14 1
  have r277 := chosen_degree h false 15
  have r278 := opposite_degree h false 15
  have r279 := edge_source h false 15 0
  have r280 := edge_target h false 15 0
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
  have r375 := chosen_degree h true 4
  have r376 := opposite_degree h true 4
  have r393 := chosen_degree h true 5
  have r394 := opposite_degree h true 5
  have r397 := edge_target h true 5 0
  have r412 := chosen_degree h true 6
  have r413 := opposite_degree h true 6
  have r430 := chosen_degree h true 7
  have r431 := opposite_degree h true 7
  have r434 := edge_target h true 7 0
  have r449 := chosen_degree h true 8
  have r450 := opposite_degree h true 8
  have r467 := chosen_degree h true 9
  have r468 := opposite_degree h true 9
  have r486 := opposite_degree h true 10
  have r492 := edge_target h true 10 1
  have r496 := edge_target h true 10 2
  have r500 := edge_target h true 10 3
  have r503 := chosen_degree h true 11
  have r504 := opposite_degree h true 11
  have r505 := opposite_zero_of_mixed_degree_le_two h true 11 (by decide) (by decide)
  have r511 := edge_target h true 11 1
  have r522 := chosen_degree h true 12
  have r523 := opposite_degree h true 12
  have r540 := chosen_degree h true 13
  have r541 := opposite_degree h true 13
  have r543 := edge_target h true 13 0
  have r558 := chosen_degree h true 14
  have r559 := opposite_degree h true 14
  have r576 := chosen_degree h true 15
  have r577 := opposite_degree h true 15
  have r578 := edge_source h true 15 0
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
  have r615 := mixed_opposite_cap h 4 (by decide)
  have r616 := total_cap h 5
  have r620 := mixed_one_hot h 6 (by decide)
  have r621 := mixed_chosen h false 6 (by decide)
  have r622 := mixed_chosen h true 6 (by decide)
  have r623 := mixed_opposite_cap h 6 (by decide)
  have r624 := total_cap h 7
  have r628 := mixed_one_hot h 8 (by decide)
  have r629 := mixed_chosen h false 8 (by decide)
  have r630 := mixed_chosen h true 8 (by decide)
  have r633 := mixed_one_hot h 9 (by decide)
  have r634 := mixed_chosen h false 9 (by decide)
  have r635 := mixed_chosen h true 9 (by decide)
  have r636 := mixed_opposite_cap h 9 (by decide)
  have r637 := total_cap h 10
  have r640 := total_cap h 11
  have r644 := mixed_one_hot h 12 (by decide)
  have r645 := mixed_chosen h false 12 (by decide)
  have r646 := mixed_chosen h true 12 (by decide)
  have r647 := mixed_opposite_cap h 12 (by decide)
  have r648 := total_cap h 13
  have r649 := exposed_joint_cap h true 13 (by decide) (by unfold Q9SevenPureNumericalProfile.exposed; decide)
  have r652 := mixed_one_hot h 14 (by decide)
  have r653 := mixed_chosen h false 14 (by decide)
  have r654 := mixed_chosen h true 14 (by decide)
  have r655 := mixed_opposite_cap h 14 (by decide)
  have r657 := mixed_one_hot h 15 (by decide)
  have r658 := mixed_chosen h false 15 (by decide)
  have r659 := mixed_chosen h true 15 (by decide)
  have r660 := mixed_opposite_cap h 15 (by decide)
  have r661 := exposure_link false 0 3 (pure := L061) (K := K) (by decide) (by decide)
  have r663 := exposure_link false 0 1 (pure := L061) (K := K) (by decide) (by decide)
  have r664 := exposure_link false 0 2 (pure := L061) (K := K) (by decide) (by decide)
  have r667 := exposure_link true 3 0 (pure := L061) (K := K) (by decide) (by decide)
  have r670 := exposure_link true 5 0 (pure := L061) (K := K) (by decide) (by decide)
  have r672 := exposure_link true 7 0 (pure := L061) (K := K) (by decide) (by decide)
  have r675 := exposure_link true 10 1 (pure := L061) (K := K) (by decide) (by decide)
  have r677 := exposure_link true 10 2 (pure := L061) (K := K) (by decide) (by decide)
  have r679 := exposure_link true 11 1 (pure := L061) (K := K) (by decide) (by decide)
  have r683 := exposure_link true 13 0 (pure := L061) (K := K) (by decide) (by decide)
  have r686 := exposure_sum h {(false, 0), (true, 3), (true, 5), (true, 7), (true, 10), (true, 11), (true, 13)}
  have r691 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
  have r692 := (midpoint_caps h 0 5 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r696 := (midpoint_caps h 0 10 8 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r698 := (midpoint_caps h 0 10 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2
  have r777 := edge_overlap h true 3 2
  have r792 := edge_overlap h true 7 1
  have r793 := edge_overlap h true 7 2
  have r803 := edge_overlap h true 10 0
  have r810 := edge_overlap h true 11 3
  have r818 := edge_overlap h true 13 3
  have r830 := mixed_free_selector h true 2 (by decide)
  have r832 := mixed_free_selector h true 4 (by decide)
  have r834 := mixed_free_selector h true 6 (by decide)
  have r836 := mixed_free_selector h true 8 (by decide)
  have r838 := mixed_free_selector h true 9 (by decide)
  have r840 := mixed_free_selector h true 12 (by decide)
  have r842 := mixed_free_selector h true 14 (by decide)
  have upper3 := chosen_zero_of_other_pure h false 3 (by decide)
  have upper5 := chosen_zero_of_other_pure h false 5 (by decide)
  have upper7 := chosen_zero_of_other_pure h false 7 (by decide)
  have upper10 := chosen_zero_of_other_pure h false 10 (by decide)
  have upper11 := chosen_zero_of_other_pure h false 11 (by decide)
  have upper13 := chosen_zero_of_other_pure h false 13 (by decide)
  have upper16 := chosen_zero_of_other_pure h true 0 (by decide)
  have upper290 := mix_upper (K := K) (pure := L061) 12 1 5
  have lower39 := eval_nonneg (K := K) (pure := L061) (.opposite false 7)
  have lower42 := eval_nonneg (K := K) (pure := L061) (.opposite false 10)
  have lower45 := eval_nonneg (K := K) (pure := L061) (.opposite false 13)
  have lower48 := eval_nonneg (K := K) (pure := L061) (.opposite true 0)
  have lower71 := eval_nonneg (K := K) (pure := L061) (.free false 7)
  have lower74 := eval_nonneg (K := K) (pure := L061) (.free false 10)
  have lower107 := eval_nonneg (K := K) (pure := L061) (.edge false 2 3)
  have lower112 := eval_nonneg (K := K) (pure := L061) (.edge false 4 0)
  have lower114 := eval_nonneg (K := K) (pure := L061) (.edge false 4 2)
  have lower120 := eval_nonneg (K := K) (pure := L061) (.edge false 6 0)
  have lower127 := eval_nonneg (K := K) (pure := L061) (.edge false 7 3)
  have lower128 := eval_nonneg (K := K) (pure := L061) (.edge false 8 0)
  have lower131 := eval_nonneg (K := K) (pure := L061) (.edge false 8 3)
  have lower144 := eval_nonneg (K := K) (pure := L061) (.edge false 12 0)
  have lower152 := eval_nonneg (K := K) (pure := L061) (.edge false 14 0)
  have lower154 := eval_nonneg (K := K) (pure := L061) (.edge false 14 2)
  have lower160 := eval_nonneg (K := K) (pure := L061) (.edge true 0 0)
  have lower164 := eval_nonneg (K := K) (pure := L061) (.edge true 1 0)
  have lower165 := eval_nonneg (K := K) (pure := L061) (.edge true 1 1)
  have lower166 := eval_nonneg (K := K) (pure := L061) (.edge true 1 2)
  have lower168 := eval_nonneg (K := K) (pure := L061) (.edge true 2 0)
  have lower169 := eval_nonneg (K := K) (pure := L061) (.edge true 2 1)
  have lower171 := eval_nonneg (K := K) (pure := L061) (.edge true 2 3)
  have lower174 := eval_nonneg (K := K) (pure := L061) (.edge true 3 2)
  have lower175 := eval_nonneg (K := K) (pure := L061) (.edge true 3 3)
  have lower176 := eval_nonneg (K := K) (pure := L061) (.edge true 4 0)
  have lower177 := eval_nonneg (K := K) (pure := L061) (.edge true 4 1)
  have lower178 := eval_nonneg (K := K) (pure := L061) (.edge true 4 2)
  have lower184 := eval_nonneg (K := K) (pure := L061) (.edge true 6 0)
  have lower186 := eval_nonneg (K := K) (pure := L061) (.edge true 6 2)
  have lower192 := eval_nonneg (K := K) (pure := L061) (.edge true 8 0)
  have lower193 := eval_nonneg (K := K) (pure := L061) (.edge true 8 1)
  have lower195 := eval_nonneg (K := K) (pure := L061) (.edge true 8 3)
  have lower197 := eval_nonneg (K := K) (pure := L061) (.edge true 9 1)
  have lower198 := eval_nonneg (K := K) (pure := L061) (.edge true 9 2)
  have lower200 := eval_nonneg (K := K) (pure := L061) (.edge true 10 0)
  have lower208 := eval_nonneg (K := K) (pure := L061) (.edge true 12 0)
  have lower209 := eval_nonneg (K := K) (pure := L061) (.edge true 12 1)
  have lower210 := eval_nonneg (K := K) (pure := L061) (.edge true 12 2)
  have lower216 := eval_nonneg (K := K) (pure := L061) (.edge true 14 0)
  have lower218 := eval_nonneg (K := K) (pure := L061) (.edge true 14 2)
  have lower221 := eval_nonneg (K := K) (pure := L061) (.edge true 15 1)
  have lower222 := eval_nonneg (K := K) (pure := L061) (.edge true 15 2)
  have lower223 := eval_nonneg (K := K) (pure := L061) (.edge true 15 3)
  have lower224 := direction_lower h false
  have lower226 := eval_nonneg (K := K) (pure := L061) (.mix 1 1 1)
  have lower227 := eval_nonneg (K := K) (pure := L061) (.mix 1 1 2)
  have lower231 := eval_nonneg (K := K) (pure := L061) (.mix 1 2 1)
  have lower236 := eval_nonneg (K := K) (pure := L061) (.mix 2 1 1)
  have lower237 := eval_nonneg (K := K) (pure := L061) (.mix 2 1 2)
  have lower238 := eval_nonneg (K := K) (pure := L061) (.mix 2 1 3)
  have lower241 := eval_nonneg (K := K) (pure := L061) (.mix 2 2 1)
  have lower242 := eval_nonneg (K := K) (pure := L061) (.mix 2 2 2)
  have lower243 := eval_nonneg (K := K) (pure := L061) (.mix 2 3 1)
  have lower246 := eval_nonneg (K := K) (pure := L061) (.mix 4 1 1)
  have lower247 := eval_nonneg (K := K) (pure := L061) (.mix 4 1 2)
  have lower248 := eval_nonneg (K := K) (pure := L061) (.mix 4 1 3)
  have lower249 := eval_nonneg (K := K) (pure := L061) (.mix 4 1 4)
  have lower251 := eval_nonneg (K := K) (pure := L061) (.mix 4 2 1)
  have lower252 := eval_nonneg (K := K) (pure := L061) (.mix 4 2 2)
  have lower253 := eval_nonneg (K := K) (pure := L061) (.mix 4 3 1)
  have lower256 := eval_nonneg (K := K) (pure := L061) (.mix 6 1 1)
  have lower257 := eval_nonneg (K := K) (pure := L061) (.mix 6 1 2)
  have lower258 := eval_nonneg (K := K) (pure := L061) (.mix 6 1 3)
  have lower259 := eval_nonneg (K := K) (pure := L061) (.mix 6 1 4)
  have lower261 := eval_nonneg (K := K) (pure := L061) (.mix 6 2 1)
  have lower262 := eval_nonneg (K := K) (pure := L061) (.mix 6 2 2)
  have lower263 := eval_nonneg (K := K) (pure := L061) (.mix 6 3 1)
  have lower266 := eval_nonneg (K := K) (pure := L061) (.mix 8 1 1)
  have lower267 := eval_nonneg (K := K) (pure := L061) (.mix 8 1 2)
  have lower268 := eval_nonneg (K := K) (pure := L061) (.mix 8 1 3)
  have lower269 := eval_nonneg (K := K) (pure := L061) (.mix 8 1 4)
  have lower271 := eval_nonneg (K := K) (pure := L061) (.mix 8 2 1)
  have lower272 := eval_nonneg (K := K) (pure := L061) (.mix 8 2 2)
  have lower273 := eval_nonneg (K := K) (pure := L061) (.mix 8 3 1)
  have lower276 := eval_nonneg (K := K) (pure := L061) (.mix 9 1 1)
  have lower277 := eval_nonneg (K := K) (pure := L061) (.mix 9 1 2)
  have lower278 := eval_nonneg (K := K) (pure := L061) (.mix 9 1 3)
  have lower279 := eval_nonneg (K := K) (pure := L061) (.mix 9 1 4)
  have lower281 := eval_nonneg (K := K) (pure := L061) (.mix 9 2 1)
  have lower282 := eval_nonneg (K := K) (pure := L061) (.mix 9 2 2)
  have lower283 := eval_nonneg (K := K) (pure := L061) (.mix 9 3 1)
  have lower286 := eval_nonneg (K := K) (pure := L061) (.mix 12 1 1)
  have lower287 := eval_nonneg (K := K) (pure := L061) (.mix 12 1 2)
  have lower288 := eval_nonneg (K := K) (pure := L061) (.mix 12 1 3)
  have lower289 := eval_nonneg (K := K) (pure := L061) (.mix 12 1 4)
  have lower291 := eval_nonneg (K := K) (pure := L061) (.mix 12 2 1)
  have lower292 := eval_nonneg (K := K) (pure := L061) (.mix 12 2 2)
  have lower293 := eval_nonneg (K := K) (pure := L061) (.mix 12 3 1)
  have lower294 := eval_nonneg (K := K) (pure := L061) (.mix 12 4 1)
  have lower296 := eval_nonneg (K := K) (pure := L061) (.mix 14 1 1)
  have lower297 := eval_nonneg (K := K) (pure := L061) (.mix 14 1 2)
  have lower298 := eval_nonneg (K := K) (pure := L061) (.mix 14 1 3)
  have lower299 := eval_nonneg (K := K) (pure := L061) (.mix 14 1 4)
  have lower301 := eval_nonneg (K := K) (pure := L061) (.mix 14 2 1)
  have lower302 := eval_nonneg (K := K) (pure := L061) (.mix 14 2 2)
  have lower303 := eval_nonneg (K := K) (pure := L061) (.mix 14 3 1)
  have lower304 := eval_nonneg (K := K) (pure := L061) (.mix 14 4 1)
  have lower306 := eval_nonneg (K := K) (pure := L061) (.mix 15 1 1)
  have lower307 := eval_nonneg (K := K) (pure := L061) (.mix 15 1 2)
  have lower311 := eval_nonneg (K := K) (pure := L061) (.mix 15 2 1)
  have lower317 := eval_nonneg (K := K) (pure := L061) (.exposure true 3)
  have lower319 := eval_nonneg (K := K) (pure := L061) (.exposure true 7)
  have lower321 := eval_nonneg (K := K) (pure := L061) (.exposure true 11)
  simp [Q9ProfileRows.joint, Q9ProfileRows.total, Q9ProfileRows.totalChosen,
    Q9ProfileRows.totalOpposite, mixedPairs, mixedChosenWeight, mixedOppositeBudget,
    mixedLargePairs_false, mixedLargePairs_true, Fin.sum_univ_succ, maskFlip,
    Finset.sum_insert] at r0 r1 r3 r4 r5 r7 r8 r10 r14 r18 r22 r25 r26 r27 r32 r36 r43 r44 r46 r53 r54 r63 r67 r72 r79 r80 r86 r99 r104 r107 r115 r116 r121 r125 r133 r134 r135 r140 r144 r151 r152 r158 r162 r169 r170 r171 r176 r180 r187 r190 r193 r197 r208 r211 r215 r223 r224 r229 r243 r247 r251 r259 r260 r266 r277 r278 r279 r280 r284 r288 r295 r296 r297 r298 r299 r300 r301 r302 r312 r316 r320 r321 r338 r339 r356 r357 r360 r364 r375 r376 r393 r394 r397 r412 r413 r430 r431 r434 r449 r450 r467 r468 r486 r492 r496 r500 r503 r504 r505 r511 r522 r523 r540 r541 r543 r558 r559 r576 r577 r578 r594 r599 r600 r601 r602 r604 r605 r606 r607 r608 r612 r613 r614 r615 r616 r620 r621 r622 r623 r624 r628 r629 r630 r633 r634 r635 r636 r637 r640 r644 r645 r646 r647 r648 r649 r652 r653 r654 r655 r657 r658 r659 r660 r661 r663 r664 r667 r670 r672 r675 r677 r679 r683 r686 r691 r692 r696 r698 r777 r792 r793 r803 r810 r818 r830 r832 r834 r836 r838 r840 r842 upper3 upper5 upper7 upper10 upper11 upper13 upper16 upper290 lower39 lower42 lower45 lower48 lower71 lower74 lower107 lower112 lower114 lower120 lower127 lower128 lower131 lower144 lower152 lower154 lower160 lower164 lower165 lower166 lower168 lower169 lower171 lower174 lower175 lower176 lower177 lower178 lower184 lower186 lower192 lower193 lower195 lower197 lower198 lower200 lower208 lower209 lower210 lower216 lower218 lower221 lower222 lower223 lower224 lower226 lower227 lower231 lower236 lower237 lower238 lower241 lower242 lower243 lower246 lower247 lower248 lower249 lower251 lower252 lower253 lower256 lower257 lower258 lower259 lower261 lower262 lower263 lower266 lower267 lower268 lower269 lower271 lower272 lower273 lower276 lower277 lower278 lower279 lower281 lower282 lower283 lower286 lower287 lower288 lower289 lower291 lower292 lower293 lower294 lower296 lower297 lower298 lower299 lower301 lower302 lower303 lower304 lower306 lower307 lower311 lower317 lower319 lower321
  have hbad : (0 : ℤ) ≤ -12356942260 := by
    linear_combination
      10670213964 * (-r0) + 2356746414 * (-r1)
      + 629582571 * (-r3) + 919764108 * (-r4)
      + 1010808462 * (-r5) + 656645391 * r7
      + 656645391 * (-r8) + 711056691 * r10
      + 1839528216 * r14 + 3044512734 * r18
      + 1022895810 * r22 + 575171271 * r25
      + 575171271 * (-r26) + 548108451 * r27
      + 1494935379 * r32 + 1585979733 * r36
      + 263118717 * (-r43) + 263118717 * r44
      + 366463854 * r46 + 5941992 * r53
      + 1818209097 * r54 + 892701288 * r63
      + 344592837 * r67 + 260434923 * r72
      + 1377058881 * (-r79) + 1377058881 * r80
      + 619166571 * r86 + 2006641452 * r99
      + 169390569 * r104 + 435637191 * r107
      + 1076461344 * (-r115) + 1076461344 * r116
      + 1220361645 * r121 + 197465835 * r125
      + 422699580 * r133 + 750373539 * (-r134)
      + 2128743495 * r135 + 1342463688 * r140
      + 1433508042 * r144 + 366250419 * (-r151)
      + 366250419 * r152 + 553513689 * r158
      + 2021616924 * r162 + 575171271 * r169
      + 575171271 * (-r170) + 1571004261 * r171
      + 1494935379 * r176 + 1585979733 * r180
      + 263118717 * (-r187) + 366463854 * r190
      + 1022895810 * r193 + 1824151089 * r197
      + 629582571 * r208 + 344592837 * r211
      + 260434923 * r215 + 1377058881 * (-r223)
      + 1377058881 * r224 + 619166571 * r229
      + 2006641452 * r243 + 169390569 * r247
      + 435637191 * r251 + 1076461344 * (-r259)
      + 1076461344 * r260 + 1220361645 * r266
      + 750373539 * r277 + 750373539 * (-r278)
      + 796640715 * r279 + 1659776739 * r280
      + 1670137647 * r284 + 1761182001 * r288
      + 9009234096 * (-r295) + 3090311526 * (-r296)
      + 431503080 * (-r297) + 555708736 * r298
      + 44246823 * (-r299) + 481359981 * r300
      + 141436533 * (-r301) + 431503080 * (-r302)
      + 95232861 * r312 + 136767144 * r316
      + 161191502 * (-r320) + 270311578 * (-r321)
      + 185780040 * (-r338) + 387256257 * r339
      + 1118135413 * r356 + 1549638493 * (-r357)
      + 949682934 * r360 + 892070658 * r364
      + 905766264 * (-r375) + 1008095922 * r376
      + 751671559 * r393 + 1183174639 * (-r394)
      + 1204058745 * r397 + 1052342745 * (-r412)
      + 667140021 * r413 + 364415302 * r430
      + 795918382 * (-r431) + 475846587 * r434
      + 282969750 * (-r449) + 426833691 * r450
      + 128875045 * r467 + 19754969 * r468
      + 431503080 * (-r486) + 471080514 * r492
      + 429546231 * r496 + 528692790 * r500
      + 987211816 * r503 + 1418714896 * (-r504)
      + 352719144 * r505 + 1051213608 * r511
      + 1149532455 * (-r522) + 764329731 * r523
      + 461605012 * r540 + 893108092 * (-r541)
      + 670226007 * r543 + 808576554 * (-r558)
      + 910906212 * r559 + 74348755 * r576
      + 505851835 * (-r577) + 429546231 * r578
      + 37604766905 * (-r594) + 69810034014 * r599
      + 6648574668 * r600 + 6648574668 * r601
      + 3324287334 * r602 + 81706496091 * r604
      + 10218162801 * r605 + 10218162801 * r606
      + 2783243826 * r607 + 5651653689 * r608
      + 86504501085 * r612 + 14801390607 * r613
      + 13328031102 * r614 + 1270082505 * r615
      + 3863072868 * r616 + 90786983853 * r620
      + 15317425476 * r621 + 12305163399 * r622
      + 1564738050 * r623 + 5474892504 * r624
      + 35851195623 * r628 + 7207183287 * r629
      + 7022462475 * r630 + 97330688388 * r633
      + 10515704412 * r634 + 10363008243 * r635
      + 4082260227 * r636 + 1480255146 * r637
      + 5626608504 * r640 + 90646227882 * r644
      + 15420557178 * r645 + 12596732529 * r646
      + 1467548340 * r647 + 4494985638 * r648
      + 1274650164 * r649 + 84564661731 * r652
      + 13899597996 * r653 + 13036461972 * r654
      + 787139121 * r655 + 96765207651 * r657
      + 9215734062 * r658 + 9215734062 * r659
      + 4607867031 * r660 + 4742198976 * r661
      + 2752737258 * r663 + 4766289363 * r664
      + 4651675149 * r667 + 12261225597 * r670
      + 12187949376 * r672 + 7207183287 * r675
      + 5054042310 * r677 + 2351183958 * r679
      + 12261225597 * r683 + 12261225597 * r686
      + 46912617 * r691 + 1422116967 * r692
      + 2280890967 * r696 + 623674653 * r698
      + 3174168 * r777 + 774512514 * r792
      + 1666583172 * r793 + 1719847710 * r803
      + 420990144 * r810 + 580133094 * r818
      + 632979297 * r830 + 533832738 * r832
      + 46300356 * r834 + 575367021 * r836
      + 580133094 * r838 + 46300356 * r840
      + 533832738 * r842 + 6255854400 * upper3
      + 6405185805 * upper5 + 6055966215 * upper7
      + 7017230628 * upper10 + 5648633220 * upper11
      + 6237597210 * upper13 + 1882378167 * upper16
      + 827025933 * upper290 + 437199981 * lower39
      + 844978092 * lower42 + 156772008 * lower45
      + 1236371061 * lower48 + 327673959 * lower71
      + 263118717 * lower74 + 263118717 * lower107
      + 747476310 * lower112 + 1022895810 * lower114
      + 1197252312 * lower120 + 327673959 * lower127
      + 311839119 * lower128 + 1022895810 * lower131
      + 747476310 * lower144 + 1197252312 * lower152
      + 65652882 * lower154 + 1257523394 * lower160
      + 716900238 * lower164 + 1666583172 * lower165
      + 1825726122 * lower166 + 2291127269 * lower168
      + 141533217 * lower169 + 475846587 * lower171
      + 155968782 * lower174 + 159142950 * lower175
      + 2644649639 * lower176 + 194379420 * lower177
      + 1387126245 * lower178 + 2403969863 * lower184
      + 1146446469 * lower186 + 818923517 * lower192
      + 670226007 * lower193 + 141533217 * lower195
      + 1245593028 * lower197 + 1245593028 * lower198
      + 254575922 * lower200 + 2598349283 * lower208
      + 194379420 * lower209 + 1204058745 * lower210
      + 1870137125 * lower216 + 1721439615 * lower218
      + 774512514 * lower221 + 1825726122 * lower222
      + 580133094 * lower223 + 4036269370 * lower224
      + 6648574668 * lower226 + 3324287334 * lower227
      + 3324287334 * lower231 + 19521513099 * lower236
      + 12086594124 * lower237 + 4651675149 * lower238
      + 12086594124 * lower241 + 4651675149 * lower242
      + 4651675149 * lower243 + 39323841801 * lower246
      + 27265893204 * lower247 + 15207944607 * lower248
      + 4420078515 * lower249 + 25792533699 * lower251
      + 13734585102 * lower252 + 12261225597 * lower253
      + 39693324228 * lower256 + 28952898879 * lower257
      + 18212473530 * lower258 + 9036786231 * lower259
      + 25940636802 * lower261 + 15200211453 * lower262
      + 12187949376 * lower263 + 21621549861 * lower266
      + 14599087386 * lower267 + 7576624911 * lower268
      + 554162436 * lower269 + 14414366574 * lower271
      + 7391904099 * lower272 + 7207183287 * lower273
      + 15218072328 * lower276 + 8937324312 * lower277
      + 2656576296 * lower278 + 458088507 * lower279
      + 8784628143 * lower281 + 2503880127 * lower282
      + 2351183958 * lower283 + 40615713075 * lower286
      + 29486528886 * lower287 + 18357344697 * lower288
      + 8695708848 * lower289 + 26662704237 * lower291
      + 15533520048 * lower292 + 12709695399 * lower293
      + 224234901 * lower294 + 45821514948 * lower296
      + 33572192097 * lower297 + 21322869246 * lower298
      + 9860685516 * lower299 + 32709056073 * lower301
      + 20459733222 * lower302 + 19596597198 * lower303
      + 7271277444 * lower304 + 9215734062 * lower306
      + 4607867031 * lower307 + 4607867031 * lower311
      + 7609550448 * lower317 + 73276221 * lower319
      + 9910041639 * lower321
  omega

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
