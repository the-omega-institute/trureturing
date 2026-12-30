/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/EvenAxisCutoffLowerBound
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/EvenAxisCutoffLowerBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five threshold rows force a linear lower bound for uniform physical cutoffs in even dimension. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound

open Finset D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalGroupedScore IntervalRowFiber IntervalThresholdObstruction
open MembershipParityFill ParityScoreRounding
open GroupedRounding.FiniteOddRadiusOnset GroupedRounding.FourAxisOddRadiusOnset
open GroupedRounding.RealAxisScores GroupedRounding.OddRadiusOneExceptionEventual

private def bits : Fin 5 → Fin 5 → Bool :=
  ![![true, true, false, false, false], ![true, false, true, false, false],
    ![false, true, true, true, false], ![true, false, false, true, false],
    ![true, false, false, false, true]]

private def kind (t : ℕ) : Fin (t + 4) → Fin 5 :=
  Fin.addCases (fun _ => 4) Fin.castSucc

private def rep {t : ℕ} (ht : 0 < t) : Fin 5 → Fin (t + 4) :=
  ![Fin.natAdd t 0, Fin.natAdd t 1, Fin.natAdd t 2, Fin.natAdd t 3,
    Fin.castAdd 4 ⟨0, ht⟩]

private theorem kind_rep {t : ℕ} (ht : 0 < t) (i : Fin 5) : kind t (rep ht i) = i := by
  fin_cases i
  · change kind t (Fin.natAdd t 0) = 0
    simp [kind]
  · change kind t (Fin.natAdd t 1) = 1
    simp [kind]
  · change kind t (Fin.natAdd t 2) = 2
    simp [kind]
  · change kind t (Fin.natAdd t 3) = 3
    simp [kind]
  · change kind t (Fin.castAdd 4 ⟨0, ht⟩) = 4
    simp only [kind, Fin.addCases_left]

private def listed (t : ℕ) (j : Fin 5) : Finset (Fin (t + 4)) :=
  univ.filter fun i => bits j (kind t i)

private theorem mem_listed {t : ℕ} (j : Fin 5) (i : Fin (t + 4)) :
    (i ∈ listed t j) ↔ bits j (kind t i) = true := by
  simp [listed]

private def cover (t : ℕ) : Finset (Finset (Fin (t + 4))) := univ.image (listed t)

private def order (t : ℕ) (j : Fin 5) : ↥(cover t) :=
  ⟨listed t j, mem_image_of_mem _ (mem_univ j)⟩

private theorem complete {t : ℕ} (ht : 0 < t) : Function.Bijective (order t) := by
  constructor
  · intro j k hjk
    have equal (i : Fin 5) : bits j i = bits k i := by
      have same := congrArg (fun row : ↥(cover t) => decide (rep ht i ∈ row.val)) hjk
      simpa only [order, mem_listed, kind_rep, Bool.decide_coe] using same
    exact (show Function.Injective bits by
      unfold Function.Injective
      decide +kernel) (funext equal)
  · intro S
    obtain ⟨j, _, hj⟩ := mem_image.mp S.property
    exact ⟨j, Subtype.ext hj⟩

private def group {t : ℕ} (i : Fin (t + 4)) : ↥(groups (cover t)) :=
  ⟨mask (cover t) i, mem_image_of_mem _ (mem_univ i)⟩

private theorem pattern {t : ℕ} (j : Fin 5) (i : Fin (t + 4)) :
    groupMember (order t) j (group i) = bits j (kind t i) := by
  have h : listed t j ∈ cover t := (order t j).property
  simp [groupMember, order, group, mask, mem_listed, h]

private theorem group_eq_iff {t : ℕ} (a b : Fin (t + 4)) :
    group a = group b ↔ kind t a = kind t b := by
  constructor
  · intro h
    apply (show Function.Injective (fun i : Fin 5 => fun j => bits j i) by
      unfold Function.Injective
      decide +kernel)
    funext j
    have same := congrArg (groupMember (order t) j) h
    simpa only [pattern] using same
  · intro same
    apply Subtype.ext
    ext S
    by_cases hS : S ∈ cover t
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      simp [group, mask, mem_listed, same]
    · simp [group, mask, hS]

private theorem variation {t : ℕ} (ht : 0 < t)
    (g : ↥(groups (cover t))) (other : g ≠ group (rep ht 1)) :
    (changes (groupMember (order t)) g).card ≤ 2 := by
  obtain ⟨i, _, h⟩ := mem_image.mp g.property
  have hg : group i = g := Subtype.ext h
  subst g
  have hk : kind t i ≠ 1 := by
    intro hi
    exact other ((group_eq_iff _ _).mpr (hi.trans (kind_rep ht _).symm))
  have same : changes (groupMember (order t)) (group i) = changes bits (kind t i) := by
    ext j
    simp [changes, pattern]
  rw [same]
  exact (show ∀ a : Fin 5, a ≠ 1 → (changes bits a).card ≤ 2 by decide +kernel) _ hk

private theorem exceptional_varies {t : ℕ} (ht : 0 < t) :
    ∃ j, groupMember (order t) j (group (rep ht 1)) ≠
      groupMember (order t) 0 (group (rep ht 1)) := by
  refine ⟨1, ?_⟩
  simp [pattern, kind_rep, bits]

private theorem index_sum {t : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin (t + 4) → R) :
    ∑ i, f i = (∑ i : Fin t, f (Fin.castAdd 4 i)) +
      (f (Fin.natAdd t 0) + f (Fin.natAdd t 1) + f (Fin.natAdd t 2) + f (Fin.natAdd t 3)) := by
  rw [Fin.sum_univ_add]
  simp [Fin.sum_univ_succ, add_assoc]

private def rowScore {R : Type*} [Ring R] (a b c d x : R) : Fin 5 → R :=
  ![a + b - c - d - x, a - b + c - d - x, -a + b + c + d - x,
    a - b - c + d - x, a - b - c - d + x]

private theorem score {t : ℕ} {R : Type*} [Ring R] (x : Fin (t + 4) → R) (j : Fin 5) :
    signedAxisScore (listed t j) x =
      rowScore (x (Fin.natAdd t 0)) (x (Fin.natAdd t 1))
        (x (Fin.natAdd t 2)) (x (Fin.natAdd t 3)) (∑ i : Fin t, x (Fin.castAdd 4 i)) j := by
  rw [signedAxisScore, index_sum]
  simp only [mem_listed, kind, Fin.addCases_left, Fin.addCases_right]
  fin_cases j <;> simp [bits, rowScore, sum_neg_distrib] <;> abel

private theorem obstruction (t a b c d x : ℤ) (bottom : t ≤ x)
    (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hd : d % 2 = 1) (hx : x % 2 = 0) (top : a ≤ 2 * t + 1)
    (bounds : ∀ j, -1 ≤ rowScore a b c d x j) : False := by
  have nonnegative (j : Fin 5) : 0 ≤ rowScore a b c d x j := by
    have h := bounds j
    fin_cases j <;> norm_num [rowScore] at h ⊢ <;> omega
  have first := nonnegative 0
  have second := nonnegative 1
  have third := nonnegative 2
  have fourth := nonnegative 3
  have fifth := nonnegative 4
  norm_num [rowScore] at first second third fourth fifth
  omega

private def blockCount {t : ℕ} (S : Finset (Fin (t + 4))) : ℕ :=
  (univ.filter fun i : Fin t => Fin.castAdd 4 i ∈ S).card

private theorem blockCount_le {t : ℕ} (S : Finset (Fin (t + 4))) : blockCount S ≤ t := by
  simpa [blockCount] using (card_filter_le
    (s := (univ : Finset (Fin t))) (p := fun i => Fin.castAdd 4 i ∈ S))

private theorem block_full {t : ℕ} (S : Finset (Fin (t + 4))) :
    (∀ i : Fin t, Fin.castAdd 4 i ∈ S) ↔ blockCount S = t := by
  have h := card_eq_iff_eq_univ (univ.filter fun i : Fin t => Fin.castAdd 4 i ∈ S)
  rw [Fintype.card_fin] at h
  rw [blockCount, h]
  simp [Finset.ext_iff]

private def weights (t : ℕ) : Fin (t + 4) → ℕ :=
  Fin.addCases (fun _ => 1) ![2 * t + 3, t + 1, t + 1, t + 1]

private theorem weight_sum {t : ℕ} (S : Finset (Fin (t + 4))) :
    (∑ i ∈ S, weights t i) =
      blockCount S + ((if Fin.natAdd t 0 ∈ S then 2 * t + 3 else 0) +
        (if Fin.natAdd t 1 ∈ S then t + 1 else 0) +
        (if Fin.natAdd t 2 ∈ S then t + 1 else 0) +
        (if Fin.natAdd t 3 ∈ S then t + 1 else 0)) := by
  have sumFilter : (∑ i ∈ S, weights t i) =
      ∑ i : Fin (t + 4), if i ∈ S then weights t i else 0 := by
    rw [← sum_filter]
    simp
  rw [sumFilter, index_sum]
  simp only [weights, Fin.addCases_left, Fin.addCases_right]
  congr 1
  rw [blockCount, ← sum_filter]
  simp

private theorem row_subset {t : ℕ} (S : Finset (Fin (t + 4))) (j : Fin 5) :
    listed t j ⊆ S ↔
      (if bits j 4 then blockCount S = t else True) ∧
      (if bits j 0 then Fin.natAdd t 0 ∈ S else True) ∧
      (if bits j 1 then Fin.natAdd t 1 ∈ S else True) ∧
      (if bits j 2 then Fin.natAdd t 2 ∈ S else True) ∧
      (if bits j 3 then Fin.natAdd t 3 ∈ S else True) := by
  change (∀ a, a ∈ listed t j → a ∈ S) ↔ _
  rw [Fin.forall_fin_add]
  fin_cases j <;> simp [mem_listed, kind, bits, Fin.forall_fin_succ, block_full]

private theorem threshold {t : ℕ} (ht : 2 ≤ t) : NaturalThreshold (cover t) := by
  refine ⟨weights t, 3 * t + 3, fun S => ?_⟩
  have allRows : (∃ U ∈ cover t, U ⊆ S) ↔ ∃ j, listed t j ⊆ S := by
    constructor
    · rintro ⟨U, hU, h⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hU
      exact ⟨j, h⟩
    · rintro ⟨j, h⟩
      exact ⟨listed t j, (order t j).property, h⟩
  have countBound := blockCount_le S
  rw [allRows, winning, weight_sum]
  simp only [Fin.exists_fin_succ, row_subset]
  by_cases ha : Fin.natAdd t 0 ∈ S <;> by_cases hb : Fin.natAdd t 1 ∈ S <;>
    by_cases hc : Fin.natAdd t 2 ∈ S <;> by_cases hd : Fin.natAdd t 3 ∈ S <;>
    simp [bits, ha, hb, hc, hd] <;> omega

private noncomputable def groupIndex {t : ℕ} (ht : 0 < t) : Fin 5 ≃ ↥(groups (cover t)) :=
  Equiv.ofBijective (fun i => group (rep ht i)) ⟨
    fun i j h => by simpa only [kind_rep] using (group_eq_iff (rep ht i) (rep ht j)).mp h,
    fun g => by
      obtain ⟨i, _, hi⟩ := mem_image.mp g.property
      exact ⟨kind t i, ((group_eq_iff _ _).mpr (kind_rep ht _)).trans (Subtype.ext hi)⟩⟩

private theorem fiber_card {t : ℕ} (ht : 0 < t) (j : Fin 5) :
    (axesAt (cover t) (group (rep ht j)).val).card = if j = 4 then t else 1 := by
  have fiber :
      axesAt (cover t) (group (rep ht j)).val = univ.filter (fun i => kind t i = j) := by
    ext i
    simp only [axesAt, mem_filter, mem_univ, true_and]
    change ((group i).val = (group (rep ht j)).val) ↔ _
    rw [← Subtype.ext_iff, group_eq_iff, kind_rep]
  rw [fiber, card_filter, index_sum]
  simp only [kind, Fin.addCases_left, Fin.addCases_right]
  fin_cases j <;> simp

private theorem score_upper {t : ℕ} (ht : 0 < t) (r : ℕ) (z : ℝ)
    (feasible : z ∈ realScores (cover t) r (order t)) : z ≤ 0 := by
  obtain ⟨x, _, rows⟩ :=
    (real_score_iff_axis_labels _ _ _ (complete ht).surjective _).mp feasible
  have third := rows (order t 2).val (order t 2).property
  have fifth := rows (order t 4).val (order t 4).property
  change z ≤ signedAxisScore (listed t 2) x at third
  change z ≤ signedAxisScore (listed t 4) x at fifth
  rw [score] at third fifth
  norm_num [rowScore] at third fifth
  linarith

private def axisLabels {R : Type*} [One R] (t : ℕ) (a b : R) : Fin (t + 4) → R :=
  Fin.addCases (fun _ => 1) ![a, b, b, b]

private theorem score_labels {t : ℕ} {R : Type*} [Ring R] (a b : R) (j : Fin 5) :
    signedAxisScore (listed t j) (axisLabels t a b) = rowScore a b b b (t : R) j := by
  rw [score]
  simp [axisLabels, Fin.addCases_left, Fin.addCases_right]

private theorem real_at_start {t : ℕ} (ht : 2 ≤ t) :
    IsGreatest (realScores (cover t) (2 * t + 1) (order t)) (0 : ℝ) := by
  have positive : 0 < t := by omega
  have tr : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have odd : (2 * t + 1) % 2 = 1 := by omega
  refine ⟨(real_score_iff_axis_labels _ _ _ (complete positive).surjective _).mpr ?_,
    fun _ feasible => score_upper positive _ _ feasible⟩
  refine ⟨axisLabels t ((2 : ℝ) * t) (t : ℝ), ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simp [axisLabels, odd]
    · fin_cases j <;> simp [axisLabels, odd] <;>
        first | linarith | (constructor <;> linarith)
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    rw [score_labels]
    fin_cases j <;> simp [rowScore] <;> linarith

private theorem grid_at_start {t : ℕ} (ht : 2 ≤ t) (even : t % 2 = 0) :
    achieves (groupedBest (cover t) (2 * t + 1) (order t)) (-2) := by
  have positive : 0 < t := by omega
  have evenInt : (t : ℤ) % 2 = 0 := by exact_mod_cast even
  have odd : (2 * t + 1) % 2 = 1 := by omega
  apply grouped_grid_score_of_axis_labels _ _ _ (complete positive).surjective _
    (axisLabels t ((2 : ℤ) * t - 1) ((t : ℤ) - 1))
  · intro i
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simp [axisLabels, odd, parityOK]
    · fin_cases j <;> simp [axisLabels, odd, parityOK] <;> omega
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    rw [score_labels]
    fin_cases j <;> norm_num [rowScore] <;> omega

private theorem grid_at_next {t : ℕ} (ht : 2 ≤ t) (even : t % 2 = 0) :
    achieves (groupedBest (cover t) (2 * t + 1 + 4) (order t)) 0 := by
  have positive : 0 < t := by omega
  have evenInt : (t : ℤ) % 2 = 0 := by exact_mod_cast even
  have odd : (2 * t + 1 + 4) % 2 = 1 := by omega
  apply grouped_grid_score_of_axis_labels _ _ _ (complete positive).surjective _
    (axisLabels t ((2 : ℤ) * t + 3) ((t : ℤ) + 1))
  · intro i
    refine Fin.addCases (fun _ => ?_) (fun j => ?_) i
    · simp [axisLabels, odd, parityOK]
      omega
    · fin_cases j <;> simp [axisLabels, odd, parityOK] <;> omega
  · intro S hS
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    rw [score_labels]
    fin_cases j <;> norm_num [rowScore] <;> omega

private theorem no_grid_above_minus_two {t : ℕ} (ht : 2 ≤ t) (even : t % 2 = 0) :
    ¬ achieves (groupedBest (cover t) (2 * t + 1) (order t)) (-1) := by
  intro witness
  have positive : 0 < t := by omega
  have odd : (2 * t + 1) % 2 = 1 := by omega
  have evenInt : (t : ℤ) % 2 = 0 := by exact_mod_cast even
  obtain ⟨y, box, scoreBounds⟩ :=
    (groupedBest_correct _ _ _ (complete positive).surjective _).mp witness
  let x (j : Fin 5) : ℤ := y (group (rep positive j)).val
  have low_eq (j : Fin 5) :
      low (cover t) (2 * t + 1) (group (rep positive j)).val =
        if j = 4 then (t : ℤ) else 1 := by
    simp [low, fiber_card, odd]
  have high_eq : high (cover t) (2 * t + 1) (group (rep positive 0)).val =
      (2 * t + 1 : ℕ) := by
    simp [high, fiber_card]
  have legal (j : Fin 5) :
      (if j = 4 then (t : ℤ) else 1) ≤ x j ∧
        x j ≤ high (cover t) (2 * t + 1) (group (rep positive j)).val ∧
        (x j - (if j = 4 then (t : ℤ) else 1)) % 2 = 0 := by
    simpa only [x, low_eq] using
      box (group (rep positive j)).val (group (rep positive j)).property
  have bounds (j : Fin 5) : -1 ≤ rowScore (x 0) (x 1) (x 2) (x 3) (x 4) j := by
    have h := scoreBounds (order t j).val (order t j).property
    rw [← Finset.sum_coe_sort, ← (groupIndex positive).sum_comp] at h
    change -1 ≤ ∑ i : Fin 5,
      (if (order t j).val ∈ (group (rep positive i)).val then (1 : ℤ) else -1) * x i at h
    have member (i : Fin 5) :
        ((order t j).val ∈ (group (rep positive i)).val) ↔ bits j i = true := by
      have same := pattern j (rep positive i)
      rw [kind_rep] at same
      rw [← same]
      simp [groupMember]
    simp_rw [member] at h
    have expression :
        (∑ i : Fin 5, (if bits j i = true then (1 : ℤ) else -1) * x i) =
          rowScore (x 0) (x 1) (x 2) (x 3) (x 4) j := by
      fin_cases j <;> simp [bits, rowScore, Fin.sum_univ_succ] <;> ring
    rwa [expression] at h
  have h0 := legal 0
  have h1 := (legal 1).2.2
  have h2 := (legal 2).2.2
  have h3 := (legal 3).2.2
  have h4 := legal 4
  norm_num [high_eq] at h0 h1 h2 h3 h4
  apply obstruction (t : ℤ) (x 0) (x 1) (x 2) (x 3) (x 4) h4.1
    _ _ _ _ _ _ bounds <;> omega

private theorem gap_start {t : ℕ} (ht : 2 ≤ t) (even : t % 2 = 0) :
    floorGap (cover t) (order t) (2 * t + 1) = 1 := by
  obtain ⟨p, hp, ge⟩ := grid_at_start ht even
  have noHigher : ¬ (-1 ≤ p) := fun h => no_grid_above_minus_two ht even ⟨p, hp, h⟩
  have exactScore : p = -2 := by omega
  rw [floorGap, hp, exactScore, (real_at_start ht).csSup_eq]
  norm_num

private theorem gap_next {t : ℕ} (ht : 2 ≤ t) (even : t % 2 = 0) :
    floorGap (cover t) (order t) (2 * t + 1 + 4) = 0 := by
  have positive : 0 < t := by omega
  obtain ⟨p, hp, ge⟩ := grid_at_next ht even
  have feasible :=
    grid_threshold_real (cover t) (order t) (2 * t + 1 + 4)
      (complete positive).surjective p ⟨p, hp, le_rfl⟩
  have upper := score_upper positive _ _ feasible
  have exactScore : p = 0 := by
    exact_mod_cast le_antisymm upper (show (0 : ℝ) ≤ (p : ℝ) by exact_mod_cast ge)
  have realZero : IsGreatest (realScores (cover t) (2 * t + 1 + 4) (order t)) (0 : ℝ) :=
    ⟨by simpa only [exactScore, Int.cast_zero] using feasible,
      fun _ hz => score_upper positive _ _ hz⟩
  rw [floorGap, hp, exactScore, realZero.csSup_eq]
  norm_num

/-- With an even block of at least two additional axes, a valid cutoff is at least twice
    the block size plus two. -/
theorem physical_cutoff_lower_bound :
    ∀ t : ℕ, 2 ≤ t → t % 2 = 0 → ∀ cut : ℕ, PhysicalCutoff (t + 4) cut → 2 * t + 2 ≤ cut := by
  intro t ht even cut cutoff
  by_contra h
  have positive : 0 < t := by omega
  have card : 5 = (cover t).card := by
    simpa using Fintype.card_congr (Equiv.ofBijective (order t) (complete positive))
  have compare := (uniform_physical_cutoff_iff_finite_window (t + 4) cut).mp cutoff
    (cover t) 4 (order t) (group (rep positive 1)) (threshold ht) card (by omega)
    (complete positive) (variation positive) (exceptional_varies positive)
    (2 * t + 1) (by omega) (by omega) (by omega)
  rw [gap_start ht even, gap_next ht even] at compare
  omega

end D5.S3.Combinatorics.Polycubes.GroupedRounding.EvenAxisCutoffLowerBound
