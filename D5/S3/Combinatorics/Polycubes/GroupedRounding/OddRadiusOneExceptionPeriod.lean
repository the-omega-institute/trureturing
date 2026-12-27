/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionPeriod
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionPeriod
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionPeriod.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionPeriod.refutes_one_exception_odd_floor; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusOneExceptionPeriod.claim
   digest: A five-axis rectangle has a one-tick floor error exactly at radii congruent to three modulo four. -/
import D5.S3.Combinatorics.Polycubes.ThresholdOddRadiusTick

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod

namespace FixedScores

private def rows {A : Type*} [Ring A] (x : Fin 5 → A) : Fin 4 → A :=
  ![x 0 + x 1 + x 2 - x 3 - x 4,
    -x 0 + x 1 - x 2 + x 3 - x 4,
    -x 0 - x 1 + x 2 + x 3 - x 4,
    x 0 - x 1 - x 2 + x 3 + x 4]

private theorem real_optimum (h : ℤ) (hh : 1 ≤ h) :
    IsGreatest {s : ℝ | ∃ x : Fin 5 → ℝ,
      (∀ i, 1 ≤ x i ∧ x i ≤ 2 * (h : ℝ) + 1) ∧ ∀ j, s ≤ rows x j} (h : ℝ) := by
  have hpos : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  constructor
  · let x : Fin 5 → ℝ := ![(h : ℝ), (h : ℝ) + 1, (h : ℝ) + 1, 2 * (h : ℝ) + 1, 1]
    refine ⟨x, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [x] <;> (first | linarith | constructor <;> linarith)
    · intro j
      fin_cases j <;> simp [rows, x] <;> linarith
  · rintro s ⟨x, box, lower⟩
    have h0 := lower 0
    have h1 := lower 1
    have h2 := lower 2
    have h3 := lower 3
    simp [rows] at h0 h1 h2 h3
    linarith [(box 3).2, (box 4).1]

private theorem grid_optimum (h : ℤ) (hh : 1 ≤ h) :
    IsGreatest {s : ℤ | ∃ x : Fin 5 → ℤ,
      (∀ i, 1 ≤ x i ∧ x i ≤ 2 * h + 1 ∧ x i % 2 = 1) ∧ ∀ j, s ≤ rows x j}
      (h - if h % 2 = 0 then 1 else 2) := by
  constructor
  · by_cases he : h % 2 = 0
    · let x : Fin 5 → ℤ := ![h - 1, h + 1, h + 1, 2 * h + 1, 1]
      refine ⟨x, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [x] <;> omega
      · intro j
        fin_cases j <;> simp [rows, x, he] <;> omega
    · let x : Fin 5 → ℤ := ![h, h, h, 2 * h + 1, 1]
      refine ⟨x, ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [x] <;> omega
      · intro j
        fin_cases j <;> simp [rows, x, he] <;> omega
  · rintro s ⟨x, box, lower⟩
    have parity (j : Fin 4) : rows x j % 2 = 1 := by
      have p0 := (box 0).2.2
      have p1 := (box 1).2.2
      have p2 := (box 2).2.2
      have p3 := (box 3).2.2
      have p4 := (box 4).2.2
      fin_cases j <;> simp [rows] <;> omega
    have h0 := lower 0
    have h1 := lower 1
    have h2 := lower 2
    have h3 := lower 3
    have p0 := parity 0
    have p1 := parity 1
    have p2 := parity 2
    have p3 := parity 3
    have hi := (box 3).2.1
    have lo := (box 4).1
    by_cases he : h % 2 = 0
    · simp [he]
      simp [rows] at h0 h1 h2 h3 p0 p1 p2 p3
      omega
    · simp [he]
      by_contra! gap
      have near0 : h ≤ rows x 0 := by omega
      have near1 : h ≤ rows x 1 := by omega
      have near2 : h ≤ rows x 2 := by omega
      have near3 : h ≤ rows x 3 := by omega
      simp [rows] at near0 near1 near2 near3
      have even : x 1 = h + 1 := by omega
      have odd := (box 1).2.2
      omega

end FixedScores

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill

private def rows : Fin 4 → Finset (Fin 5) :=
  ![{0,1,2}, {1,3}, {2,3}, {0,3,4}]

private def weights : Fin 5 → ℕ := ![2,3,3,5,1]

open IntervalThresholdObstruction

private instance decideMinimal (S : Finset (Fin 5)) : Decidable (minimalWinner weights 8 S) := by
  unfold minimalWinner winning
  infer_instance

private def cover : Finset (Finset (Fin 5)) := univ.image rows

private def order (i : Fin 4) : ↥cover := ⟨rows i, mem_image_of_mem _ (mem_univ i)⟩

private theorem complete : Function.Surjective order := by
  intro a
  obtain ⟨i, _, eqn⟩ := mem_image.mp a.property
  exact ⟨i, Subtype.ext eqn⟩

private def axisBit (i : Fin 4) (a : Fin 5) : Bool := decide (a ∈ rows i)

private theorem threshold_complete :
    ∀ S : Finset (Fin 5), S ∈ cover ↔ minimalWinner weights 8 S := by
  decide +kernel

private theorem change_counts :
    ∀ i : Fin 5, (changes axisBit i).card = (![2,1,3,1,1] : Fin 5 → ℕ) i := by
  decide +kernel

private theorem injective_mask : Function.Injective (mask cover) := by
  decide +kernel

private def score {R : Type*} [Ring R] (S : Finset (Fin 5)) (x : Fin 5 → R) : R :=
  ∑ i, (if i ∈ S then (1 : R) else -1) * x i

private def asGroup (i : Fin 5) : ↥(groups cover) :=
  ⟨mask cover i, mem_image_of_mem _ (mem_univ i)⟩

private noncomputable def axisGroups : Fin 5 ≃ ↥(groups cover) :=
  Equiv.ofBijective asGroup
    ⟨fun _ _ h => injective_mask (congrArg Subtype.val h),
      fun g => by
        obtain ⟨i, _, hi⟩ := mem_image.mp g.property
        exact ⟨i, Subtype.ext hi⟩⟩

private theorem axesAt_eq (i : Fin 5) : axesAt cover (asGroup i).val = {i} := by
  ext a
  simp [axesAt, asGroup, injective_mask.eq_iff]

private theorem cap_eq_at (h : ℕ) (i : Fin 5) : groupCapacity (2*h+1) (asGroup i) = h := by
  simp only [groupCapacity, axesAt_eq, card_singleton, one_mul]
  congr 1
  omega

private theorem low_eq_at (h : ℕ) (i : Fin 5) : low cover (2*h+1) (asGroup i).val = 1 := by
  have odd : (2*h+1) % 2 = 1 := by omega
  simp [low, axesAt_eq, odd]

private theorem bit_eq (j : Fin 4) (i : Fin 5) :
    groupMember order j (asGroup i) = axisBit j i := by
  have mem : rows j ∈ cover := (order j).property
  simp [groupMember, axisBit, asGroup, mask, order, mem]

private theorem group_label_score (S : Finset (Fin 5)) (hS : S ∈ cover)
    (y : Finset (Finset (Fin 5)) → ℤ) :
    (∑ W ∈ groups cover, (if S ∈ W then 1 else -1) * y W) =
      score S (fun i => y (asGroup i).val) := by
  rw [← Finset.sum_coe_sort, ← axisGroups.sum_comp]
  unfold score
  apply sum_congr rfl
  intro i _
  have eq : S ∈ (asGroup i).val ↔ i ∈ S := by simp [asGroup, mask, hS]
  change (if S ∈ (asGroup i).val then 1 else -1) * y (asGroup i).val = _
  simp only [eq]

private theorem score_eq {A : Type*} [CommRing A] (x : Fin 5 → A) (j : Fin 4) :
    score (rows j) x = FixedScores.rows x j := by
  fin_cases j <;> norm_num [score, rows, Fin.sum_univ_succ, FixedScores.rows] <;> ring

private theorem row_offset_at (h : ℕ) (j : Fin 4) :
    rowOffset cover (2*h+1) (fun j => (order j).val) j =
      ∑ i : Fin 5, if i ∈ rows j then (1 : ℤ) else -1 := by
  unfold rowOffset
  rw [← Finset.sum_attach]
  change (∑ g : ↥(groups cover), rowSign (fun j => (order j).val) g.val j *
    low cover (2*h+1) g.val) = _
  rw [← axisGroups.sum_comp]
  apply sum_congr rfl
  intro i _
  change (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) *
    low cover (2*h+1) (asGroup i).val = _
  rw [low_eq_at, mul_one]
  have hmem : (order j).val ∈ (asGroup i).val ↔ i ∈ rows j := by
    have hr : rows j ∈ cover := (order j).property
    simp [order, asGroup, mask, hr]
  simp only [hmem]

private theorem exact_score_at (h : ℕ) (x : ↥(groups cover) → ℝ) (j : Fin 4) :
    originalRows (groupMember order) (rowOffset cover (2*h+1) (fun i => (order i).val)) x j =
      score (rows j) (fun i => 1 + 2 * x (asGroup i)) := by
  unfold originalRows score
  rw [row_offset_at, ← axisGroups.sum_comp]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_neg]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (if i ∈ rows j then 1 else -1) +
    2 * ((coeff (groupMember order j (asGroup i)) : ℝ) * x (asGroup i)) = _
  rw [bit_eq]
  by_cases h : i ∈ rows j <;> (simp [axisBit, coeff, h]; try ring)

private theorem real_optimum_at (h : ℕ) (positive : 1 ≤ h) :
    IsGreatest (realScores cover (2*h+1) order) (h : ℝ) := by
  have hp : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast positive
  have best := FixedScores.real_optimum h hp
  constructor
  · obtain ⟨y, box, rowsBound⟩ := best.1
    let x (g : ↥(groups cover)) := (y (axisGroups.symm g) - 1) / 2
    refine ⟨x, ?_, ?_⟩
    · intro g
      obtain ⟨i, rfl⟩ := axisGroups.surjective g
      have hc : groupCapacity (2*h+1) (axisGroups i) = h := cap_eq_at h i
      rw [hc]
      dsimp [x]
      rw [Equiv.symm_apply_apply]
      have hy := box i
      push_cast at hy
      change (0 : ℝ) ≤ (y i - 1) / 2 ∧ (y i - 1) / 2 ≤ (h : ℝ)
      constructor <;> linarith [hy.1, hy.2]
    · intro j
      rw [exact_score_at, score_eq]
      have labels (i : Fin 5) : 1 + 2 * x (asGroup i) = y i := by
        change 1 + 2 * ((y (axisGroups.symm (axisGroups i)) - 1) / 2) = _
        rw [Equiv.symm_apply_apply]
        ring
      simp_rw [labels]
      exact rowsBound j
  · rintro s ⟨x, box, bounds⟩
    apply best.2
    refine ⟨fun i => 1 + 2 * x (asGroup i), ?_, ?_⟩
    · intro i
      have hi := box (asGroup i)
      rw [cap_eq_at] at hi
      push_cast at hi
      push_cast
      constructor <;> linarith [hi.1, hi.2]
    · intro j
      have hj := bounds j
      rw [exact_score_at, score_eq] at hj
      exact hj

private theorem grid_iff_at (h : ℕ) (s : ℤ) :
    achieves (groupedBest cover (2*h+1) order) s ↔
      ∃ y : Fin 5 → ℤ, (∀ i, 1 ≤ y i ∧ y i ≤ 2 * (h : ℤ) + 1 ∧ y i % 2 = 1) ∧
        ∀ j, s ≤ FixedScores.rows y j := by
  classical
  have upper (i : Fin 5) : high cover (2*h+1) (asGroup i).val = 2 * (h : ℤ) + 1 := by
    simp [high, axesAt_eq]
  rw [groupedBest_correct cover (2*h+1) order complete]
  constructor
  · rintro ⟨x, box, rowsBound⟩
    refine ⟨fun i => x (asGroup i).val, ?_, ?_⟩
    · intro i
      have hi := box (asGroup i).val (asGroup i).property
      rw [upper, low_eq_at] at hi
      have parity := hi.2.2
      refine ⟨hi.1, hi.2.1, ?_⟩
      change x (asGroup i).val % 2 = 1
      omega
    · intro j
      have hS : rows j ∈ cover := (order j).property
      have statement := rowsBound (rows j) hS
      rw [group_label_score (rows j) hS, score_eq] at statement
      exact statement
  · rintro ⟨y, box, bounds⟩
    let x (W : Finset (Finset (Fin 5))) : ℤ :=
      if hw : W ∈ groups cover then y (axisGroups.symm ⟨W, hw⟩) else 0
    have xeq (i : Fin 5) : x (asGroup i).val = y i := by
      change x (axisGroups i).val = _
      simp [x]
    refine ⟨x, ?_, ?_⟩
    · intro W hW
      obtain ⟨i, eq⟩ := axisGroups.surjective ⟨W, hW⟩
      have hv : (asGroup i).val = W := congrArg Subtype.val eq
      rw [← hv, xeq, upper, low_eq_at]
      obtain ⟨lo, hi, parity⟩ := box i
      exact ⟨lo, hi, by omega⟩
    · intro S hS
      rw [group_label_score S hS]
      obtain ⟨i, _, rfl⟩ := mem_image.mp hS
      simp_rw [xeq]
      rw [score_eq]
      exact bounds i

private theorem grid_optimum_at (h : ℕ) (positive : 1 ≤ h) :
    groupedBest cover (2*h+1) order = some ((h : ℤ) - if h % 2 = 0 then 1 else 2) := by
  have hp : (1 : ℤ) ≤ (h : ℤ) := by exact_mod_cast positive
  let value : ℤ := (h : ℤ) - if h % 2 = 0 then 1 else 2
  have best := FixedScores.grid_optimum h hp
  have opt : (h : ℤ) - (if (h : ℤ) % 2 = 0 then 1 else 2) = value := by
    have parity : (h : ℤ) % 2 = 0 ↔ h % 2 = 0 := by omega
    simp [value, parity]
  rw [opt] at best
  obtain ⟨g, eq, hvg⟩ := (grid_iff_at h value).mpr best.1
  have hgv := best.2 ((grid_iff_at h g).mp ⟨g, eq, le_rfl⟩)
  exact eq.trans (congrArg some (le_antisymm hgv hvg))

open CooperativeFillTime ConvexFillRate OrderedFillProbe FillTimePeriodicity OddBoundaryCapacity

private def L : Fin 5 → ℕ := fun _ => 1
private def R : Fin 5 → ℕ := ![3,4,4,6,2]

private theorem all_axes (i : Fin 5) : i ∈ bilateralAxes L R := by
  fin_cases i <;> decide +kernel

private def e : Fin 5 ≃ Axis L R where
  toFun i := ⟨i, all_axes i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem weight_eq (i : Fin 5) : marginGap L R (e i) = (weights i : ℤ) := by
  fin_cases i <;> decide +kernel

private theorem base_eq : baseCapacity L R = 24 := by
  decide +kernel

private theorem sign_nonempty : (signFamily L R 13).Nonempty := by
  refine ⟨reversedSign L R (fun _ => true), mem_signFamily.mpr ⟨fun _ => true, ?_, rfl⟩⟩
  unfold feasible
  decide +kernel

private theorem count_axes : (bilateralAxes L R).card = 5 := by
  decide +kernel

private theorem winning_pos {S : Finset (Fin 5)} :
    S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (13 : ℤ) - baseCapacity L R)).image posSet
      ↔ winning weights 8 S := by
  have eq : marginGap L R ∘ e = fun i => (weights i : ℤ) := funext weight_eq
  rw [eq, base_eq]
  have cases_bool (b : Fin 5 → Bool) :
      (2 : ℤ) ≤ weighted (fun i => (weights i : ℤ)) (fun i => if b i then 1 else -1) ↔
      winning weights 8 (posSet (fun i => if b i then 1 else -1)) := by
    have result : ∀ b : Fin 5 → Bool,
        (2 : ℤ) ≤ weighted (fun i => (weights i : ℤ)) (fun i => if b i then 1 else -1) ↔
        winning weights 8 (posSet (fun i => if b i then 1 else -1)) := by
      unfold winning
      decide +kernel
    exact result b
  constructor
  · rintro membership
    obtain ⟨f, hf, rfl⟩ := mem_image.mp membership
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hf
    exact (cases_bool b).mp (by simpa using (mem_filter.mp hb).2)
  · intro win
    let b : Fin 5 → Bool := fun i => decide (i ∈ S)
    have same : posSet (fun i => if b i then 1 else -1) = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [posSet, b, hi]
    refine mem_image.mpr ⟨_, mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩, same⟩
    have wt := (cases_bool b).mpr (same.symm ▸ win)
    simpa using wt

namespace RectangleData
export D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod (cover order L R)
end RectangleData

/-- Exact grouped scores and the gap between the relaxed and actual tick for the fixed rectangle. -/
theorem actual_period (h : ℕ) (positive : 1 ≤ h) :
    groupedBest cover (2*h+1) order = some ((h : ℤ) - if h % 2 = 0 then 1 else 2) ∧
    IsGreatest (realScores cover (2*h+1) order) (h : ℝ) ∧
    ∃ n : ℕ, IsLeast {n | AttainableBy L R (2*h+2) 13 n} n ∧
      ⌊(2 * (((2*h+1 : ℕ) : ℝ) + 1) * 13 - (5 : ℝ) * ((2*h+1 : ℕ) : ℝ) + (h : ℝ)) / 2⌋.toNat = n + h % 2 := by
  let floor := (43*h+47)/2
  have hk : (bilateralAxes L R).card ≤ 13 := by rw [count_axes]; decide
  have subset : cover ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (13 : ℤ) - baseCapacity L R)).image posSet := by
    intro S hs
    exact winning_pos.mpr ((threshold_complete S).mp hs).1
  have cov : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (13 : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ cover, U ⊆ S := by
    intro S hs
    obtain ⟨U, hU, win⟩ := minimal_inside (winning_pos.mp hs)
    exact ⟨U, (threshold_complete U).mpr win, hU⟩
  let grid : ℤ := (h : ℤ) - if h % 2 = 0 then 1 else 2
  have thresholds (z : ℤ) :
      z ≤ gridLevel (signFamily L R 13) sign_nonempty (2*h+1) ↔ z ≤ grid := by
    rw [compressed_rectangle_scores L R 13 (2*h+1) e sign_nonempty hk cover z subset cov,
      ← groupedBest_correct cover (2*h+1) order complete, grid_optimum_at h positive]
    simp [achieves, grid]
  have level : gridLevel (signFamily L R 13) sign_nonempty (2*h+1) = grid :=
    le_antisymm ((thresholds _).mp le_rfl) ((thresholds _).mpr le_rfl)
  have width : 2*h+2 = (2*h+1)+1 := by omega
  refine ⟨grid_optimum_at h positive, real_optimum_at h positive, floor - h % 2, ⟨?_, ?_⟩, ?_⟩
  · rw [width]
    apply (exact_timing_inequality L R 13 (2*h+1) (floor - h%2) hk sign_nonempty).mpr
    rw [level, count_axes]
    dsimp [floor, grid]
    split_ifs <;> omega
  · intro n hn
    rw [width] at hn
    have bound := (exact_timing_inequality L R 13 (2*h+1) n hk sign_nonempty).mp hn
    rw [level, count_axes] at bound
    dsimp [floor, grid] at *
    split_ifs at bound <;> omega
  · have floor_eq : ⌊((43 * (h : ℝ) + 47) / 2)⌋ = ((43 * (h : ℤ) + 47) / 2) := by
      apply Int.floor_eq_iff.mpr
      have low : 2 * ((43 * (h : ℤ) + 47) / 2) ≤ 43 * (h : ℤ) + 47 := by omega
      have high : 43 * (h : ℤ) + 47 < 2 * (((43 * (h : ℤ) + 47) / 2) + 1) := by omega
      have lowR : ((2 * ((43 * (h : ℤ) + 47) / 2) : ℤ) : ℝ) ≤ 43 * (h : ℝ) + 47 := by
        exact_mod_cast low
      have highR : 43 * (h : ℝ) + 47 < ((2 * (((43 * (h : ℤ) + 47) / 2) + 1) : ℤ) : ℝ) := by
        exact_mod_cast high
      push_cast at lowR highR
      constructor <;> linarith
    have identity :
        (2 * (((2*h+1 : ℕ) : ℝ) + 1) * 13 - (5 : ℝ) * ((2*h+1 : ℕ) : ℝ) + (h : ℝ)) / 2 =
        (43 * (h : ℝ) + 47) / 2 := by push_cast; ring
    rw [identity, floor_eq]
    dsimp [floor]
    omega

private theorem regular (g : ↥(groups cover)) (hg : g ≠ asGroup 2) :
    (changes (groupMember order) g).card ≤ 2 := by
  obtain ⟨i, rfl⟩ := axisGroups.surjective g
  have grouped : changes (groupMember order) (asGroup i) = changes axisBit i := by
    unfold changes
    congr 1
    funext j
    rw [bit_eq, bit_eq]
  change (changes (groupMember order) (asGroup i)).card ≤ 2
  rw [grouped, change_counts]
  have ne : i ≠ 2 := fun eq => hg (congrArg asGroup eq)
  fin_cases i <;> first | contradiction | decide +kernel

/-- The proposed odd-radius floor formula for a natural threshold cover with one exceptional pattern. -/
def claim : Prop :=
  ∀ {d k m r : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (w : Fin k → ℕ) (q : ℕ) (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M),
    (∀ S, S ∈ M ↔ minimalWinner w q S) →
    (∀ S, winning w q S ↔
      S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet) →
    Function.Surjective rows → r % 2 = 1 → (bilateralAxes L R).card ≤ D →
    ∀ exception : ↥(groups M), (∀ g, g ≠ exception → (changes (groupMember rows) g).card ≤ 2) →
      ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
        IsLeast {n | AttainableBy L R (r + 1) D n}
          (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat)

/-- At radius three the least attainable tick is 44 and the floored relaxation gives 45. -/
theorem refutes_one_exception_odd_floor : ¬ claim := by
  intro law
  obtain ⟨s, hs, tick⟩ := law (r := 3) L R 13 e weights 8 cover order
    threshold_complete (fun _ => winning_pos.symm) complete (by decide)
    (by rw [count_axes]; decide) (asGroup 2) regular
  obtain ⟨_, real, n, attained, discrepancy⟩ := actual_period 1 (by decide)
  have hreal : IsGreatest (realScores cover 3 order) (1 : ℝ) := by
    simpa only [Nat.cast_one] using real
  rw [hs.unique hreal] at tick
  norm_num at tick
  have equal := tick.unique attained
  norm_num at equal discrepancy
  omega

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusOneExceptionPeriod
