/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionRefutation.claim; result=D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionRefutation.refutes_two_exception_odd_floor; claim=D5/S3/Combinatorics/Polycubes/GroupedRounding/OddRadiusTwoExceptionRefutation.claim
   digest: A wall-free rectangle refutes the odd-radius floor with two exceptional patterns. -/

import D5.S3.Combinatorics.Polycubes.ThresholdOddRadiusTick

/-! A wall-free rectangle refutes the odd-radius floor with two exceptional patterns. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionRefutation

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedFillTick IntervalRowFiber IntervalGroupedScore MembershipParityFill

private def rows : Fin 7 → Finset (Fin 6) :=
  ![{0,2,3,4}, {1,2,3,4}, {0,2,3,5}, {1,2,3,5}, {2,4,5}, {0,1,4,5}, {3,4,5}]

private def weights : Fin 6 → ℕ := ![1,1,2,2,3,3]

open IntervalThresholdObstruction

private instance decideMinimal (S : Finset (Fin 6)) : Decidable (minimalWinner weights 8 S) := by
  unfold minimalWinner winning
  infer_instance

private def cover : Finset (Finset (Fin 6)) := univ.image rows

private def order (i : Fin 7) : ↥cover := ⟨rows i, mem_image_of_mem _ (mem_univ i)⟩

private theorem complete : Function.Surjective order := by
  intro a
  obtain ⟨i, _, eqn⟩ := mem_image.mp a.property
  exact ⟨i, Subtype.ext eqn⟩

private def axisBit (i : Fin 7) (a : Fin 6) : Bool := decide (a ∈ rows i)

private theorem threshold_complete :
    ∀ S : Finset (Fin 6), S ∈ cover ↔ minimalWinner weights 8 S := by
  decide +kernel

private theorem change_counts :
    ∀ i : Fin 6, (changes axisBit i).card = (![5, 6, 1, 2, 2, 1] : Fin 6 → ℕ) i := by
  decide +kernel

private theorem injective_mask : Function.Injective (mask cover) := by
  decide +kernel

private def score {R : Type*} [Ring R] (S : Finset (Fin 6)) (x : Fin 6 → R) : R :=
  ∑ i, (if i ∈ S then (1 : R) else -1) * x i

private theorem grid_upper :
    ∀ x : Fin 6 → Fin 2, ∃ j : Fin 7, score (rows j) (fun i => (1 + 2 * (x i : ℤ))) ≤ 2 := by
  decide +kernel

private def extremal : Fin 6 → ℤ := ![1,1,2,2,3,3]

private theorem extremal_score : ∀ j : Fin 7, 4 ≤ score (rows j) extremal := by
  decide +kernel

private def asGroup (i : Fin 6) : ↥(groups cover) :=
  ⟨mask cover i, mem_image_of_mem _ (mem_univ i)⟩

private noncomputable def axisGroups : Fin 6 ≃ ↥(groups cover) :=
  Equiv.ofBijective asGroup
    ⟨fun _ _ h => injective_mask (congrArg Subtype.val h),
      fun g => by
        obtain ⟨i, _, hi⟩ := mem_image.mp g.property
        exact ⟨i, Subtype.ext hi⟩⟩

private theorem axesAt_eq (i : Fin 6) : axesAt cover (asGroup i).val = {i} := by
  ext a
  simp [axesAt, asGroup, injective_mask.eq_iff]

private theorem cap_eq (i : Fin 6) : groupCapacity 3 (asGroup i) = 1 := by
  simp [groupCapacity, axesAt_eq]

private theorem bit_eq (j : Fin 7) (i : Fin 6) :
    groupMember order j (asGroup i) = axisBit j i := by
  have mem : rows j ∈ cover := (order j).property
  simp [groupMember, axisBit, asGroup, mask, order, mem]


private theorem row_offset (j : Fin 7) :
    rowOffset cover 3 (fun j => (order j).val) j =
      ∑ i : Fin 6, if i ∈ rows j then (1 : ℤ) else -1 := by
  unfold rowOffset
  rw [← Finset.sum_attach]
  change (∑ g : ↥(groups cover), rowSign (fun j => (order j).val) g.val j * low cover 3 g.val) = _
  rw [← axisGroups.sum_comp]
  apply sum_congr rfl
  intro i _
  have ax := axesAt_eq i
  change (if (order j).val ∈ (asGroup i).val then (1 : ℤ) else -1) * low cover 3 (asGroup i).val = _
  have hb := bit_eq j i
  by_cases h : i ∈ rows j
  · have hm : (order j).val ∈ (asGroup i).val := by
      simpa [axisBit, groupMember, h] using hb
    simp [low, ax, h, hm]
  · have hm : (order j).val ∉ (asGroup i).val := by
      simpa [axisBit, groupMember, h] using hb
    simp [low, ax, h, hm]

private theorem exact_score_eq {R : Type*} [CommRing R]
    (x : ↥(groups cover) → R) (j : Fin 7) :
    originalRows (groupMember order) (rowOffset cover 3 (fun i => (order i).val)) x j =
      ∑ i : Fin 6, (if i ∈ rows j then (1 : R) else -1) * (1 + 2 * x (asGroup i)) := by
  unfold originalRows
  rw [row_offset, ← axisGroups.sum_comp]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_neg]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change (if i ∈ rows j then 1 else -1) +
    2 * ((coeff (groupMember order j (asGroup i)) : R) * x (asGroup i)) = _
  rw [bit_eq]
  by_cases h : i ∈ rows j <;> (simp [axisBit, coeff, h]; try ring)

private theorem exact_real : IsGreatest (realScores cover 3 order) (4 : ℝ) := by
  constructor
  · let x (g : ↥(groups cover)) := ((extremal (axisGroups.symm g) : ℝ) - 1) / 2
    refine ⟨x, ?_, fun j => ?_⟩
    · intro g
      obtain ⟨i, rfl⟩ := axisGroups.surjective g
      have hg : groupCapacity 3 (axisGroups i) = 1 := cap_eq i
      rw [hg]
      dsimp [x]
      rw [Equiv.symm_apply_apply]
      fin_cases i <;> norm_num [extremal]
    · rw [exact_score_eq]
      have term (i : Fin 6) : 1 + 2 * x (asGroup i) = (extremal i : ℝ) := by
        change 1 + 2 * (((extremal (axisGroups.symm (axisGroups i)) : ℝ) - 1) / 2) = _
        rw [Equiv.symm_apply_apply]
        ring
      simp_rw [term]
      have h := extremal_score j
      unfold score at h
      exact_mod_cast h
  · rintro s ⟨x, hx, hs⟩
    have h₄ := hs 4
    have h₆ := hs 6
    rw [exact_score_eq] at h₄ h₆
    let y (i : Fin 6) := 1 + 2 * x (asGroup i)
    have sum : (∑ i : Fin 6, (if i ∈ rows 4 then (1 : ℝ) else -1) * y i) +
        (∑ i : Fin 6, (if i ∈ rows 6 then (1 : ℝ) else -1) * y i) =
        -2*y 0 - 2*y 1 + 2*y 4 + 2*y 5 := by
      norm_num [rows, Fin.sum_univ_succ]
      ring
    have lo (i : Fin 6) : 1 ≤ y i := by dsimp [y]; linarith [(hx (asGroup i)).1]
    have hi (i : Fin 6) : y i ≤ 3 := by
      have h := (hx (asGroup i)).2
      rw [cap_eq] at h
      dsimp [y]
      norm_num at h
      linarith
    change s ≤ ∑ i : Fin 6, (if i ∈ rows 4 then (1 : ℝ) else -1) * y i at h₄
    change s ≤ ∑ i : Fin 6, (if i ∈ rows 6 then (1 : ℝ) else -1) * y i at h₆
    linarith [lo 0, lo 1, hi 4, hi 5]

private def gridInput : Fin 6 → ℤ := ![1,0,1,1,1,1]

private theorem gridInput_lower : ∀ j : Fin 7,
    2 ≤ score (rows j) (fun i => 1 + 2 * gridInput i) := by decide +kernel

private theorem group_label_score (S : Finset (Fin 6)) (hS : S ∈ cover)
    (y : Finset (Finset (Fin 6)) → ℤ) :
    (∑ W ∈ groups cover, (if S ∈ W then 1 else -1) * y W) =
      score S (fun i => y (asGroup i).val) := by
  rw [← Finset.sum_coe_sort, ← axisGroups.sum_comp]
  unfold score
  apply sum_congr rfl
  intro i _
  have eq : S ∈ (asGroup i).val ↔ i ∈ S := by simp [asGroup, mask, hS]
  change (if S ∈ (asGroup i).val then 1 else -1) * y (asGroup i).val = _
  simp only [eq]

private theorem exact_grid : groupedBest cover 3 order = some 2 := by
  classical
  let y (W : Finset (Finset (Fin 6))) : ℤ :=
    if h : W ∈ groups cover then 1 + 2 * gridInput (axisGroups.symm ⟨W,h⟩) else 0
  have value (i : Fin 6) : y (asGroup i).val = 1 + 2 * gridInput i := by
    change y (axisGroups i).val = _
    simp [y]
  have box (W : Finset (Finset (Fin 6))) (hW : W ∈ groups cover) :
      low cover 3 W ≤ y W ∧ y W ≤ high cover 3 W ∧ (y W - low cover 3 W) % 2 = 0 := by
    obtain ⟨i, hi⟩ := axisGroups.surjective ⟨W,hW⟩
    have hv : (asGroup i).val = W := congrArg Subtype.val hi
    rw [← hv, value]
    simp only [low, high, axesAt_eq, card_singleton, Nat.cast_one, one_mul]
    have b := (by decide +kernel : ∀ i, 0 ≤ gridInput i ∧ gridInput i ≤ 1) i
    norm_num
    omega
  have lower : achieves (groupedBest cover 3 order) 2 := by
    apply (groupedBest_correct cover 3 order complete 2).mpr
    refine ⟨y, box, fun S hS => ?_⟩
    rw [group_label_score S hS]
    simp_rw [value]
    obtain ⟨j, _, rfl⟩ := mem_image.mp hS
    exact gridInput_lower j
  obtain ⟨p, hp, hpge⟩ := lower
  obtain ⟨z, bz, hz⟩ := (groupedBest_correct cover 3 order complete p).mp ⟨p,hp,le_rfl⟩
  have label (i : Fin 6) : 1 ≤ z (asGroup i).val ∧ z (asGroup i).val ≤ 3 ∧
      (z (asGroup i).val - 1) % 2 = 0 := by
    have h := bz (asGroup i).val (asGroup i).property
    simpa [low, high, axesAt_eq] using h
  let count (i : Fin 6) : Fin 2 := ⟨((z (asGroup i).val - 1) / 2).toNat, by
    have h := label i
    omega⟩
  have z_eq (i : Fin 6) : 1 + 2 * (count i : ℤ) = z (asGroup i).val := by
    change 1 + 2 * (((z (asGroup i).val - 1) / 2).toNat : ℤ) = _
    have h := label i
    omega
  obtain ⟨j, bound⟩ := grid_upper count
  simp_rw [z_eq] at bound
  have read := hz (rows j) (mem_image_of_mem _ (mem_univ j))
  rw [group_label_score (rows j) (mem_image_of_mem _ (mem_univ j))] at read
  have le : p ≤ 2 := read.trans bound
  simpa [le_antisymm le hpge] using hp

open CooperativeFillTime ConvexFillRate OrderedFillProbe FillTimePeriodicity OddBoundaryCapacity

private def L : Fin 6 → ℕ := fun _ => 1
private def R : Fin 6 → ℕ := ![2,2,3,3,4,4]

private theorem all_axes (i : Fin 6) : i ∈ bilateralAxes L R := by
  fin_cases i <;> decide +kernel

private def e : Fin 6 ≃ Axis L R where
  toFun i := ⟨i, all_axes i⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem weight_eq (i : Fin 6) : marginGap L R (e i) = (weights i : ℤ) := by
  fin_cases i <;> decide +kernel

private theorem base_eq : baseCapacity L R = 24 := by
  decide +kernel

private theorem sign_nonempty : (signFamily L R 14).Nonempty := by
  refine ⟨reversedSign L R (fun _ => true), mem_signFamily.mpr ⟨fun _ => true, ?_, rfl⟩⟩
  unfold feasible
  decide +kernel

private theorem count_axes : (bilateralAxes L R).card = 6 := by
  decide +kernel

private theorem winning_pos {S : Finset (Fin 6)} :
    S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (14 : ℤ) - baseCapacity L R)).image posSet
      ↔ winning weights 8 S := by
  have eq : marginGap L R ∘ e = fun i => (weights i : ℤ) := funext weight_eq
  rw [eq, base_eq]
  have cases_bool (b : Fin 6 → Bool) :
      (4 : ℤ) ≤ weighted (fun i => (weights i : ℤ)) (fun i => if b i then 1 else -1) ↔
      winning weights 8 (posSet (fun i => if b i then 1 else -1)) := by
    have result : ∀ b : Fin 6 → Bool,
        (4 : ℤ) ≤ weighted (fun i => (weights i : ℤ)) (fun i => if b i then 1 else -1) ↔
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
    let b : Fin 6 → Bool := fun i => decide (i ∈ S)
    have same : posSet (fun i => if b i then 1 else -1) = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [posSet, b, hi]
    refine mem_image.mpr ⟨_, mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩, same⟩
    have wt := (cases_bool b).mpr (same.symm ▸ win)
    simpa using wt

private theorem rectangle_least_at_three :
    IsLeast {n | AttainableBy L R 4 14 n} 48 := by
  have hk : (bilateralAxes L R).card ≤ 14 := by rw [count_axes]; decide
  have subset : cover ⊆
      (thresholdSigns (marginGap L R ∘ e) (2 * (14 : ℤ) - baseCapacity L R)).image posSet := by
    intro S hs
    exact winning_pos.mpr ((threshold_complete S).mp hs).1
  have cov : ∀ S ∈ (thresholdSigns (marginGap L R ∘ e)
      (2 * (14 : ℤ) - baseCapacity L R)).image posSet, ∃ U ∈ cover, U ⊆ S := by
    intro S hs
    obtain ⟨U, hU, win⟩ := minimal_inside (winning_pos.mp hs)
    exact ⟨U, (threshold_complete U).mpr win, hU⟩
  have thresholds (z : ℤ) :
      z ≤ gridLevel (signFamily L R 14) sign_nonempty 3 ↔ z ≤ 2 := by
    rw [compressed_rectangle_scores L R 14 3 e sign_nonempty hk cover z subset cov,
      ← groupedBest_correct cover 3 order complete, exact_grid]
    simp [achieves]
  have level : gridLevel (signFamily L R 14) sign_nonempty 3 = 2 :=
    le_antisymm ((thresholds _).mp le_rfl) ((thresholds _).mpr le_rfl)
  constructor
  · apply (exact_timing_inequality L R 14 3 48 hk sign_nonempty).mpr
    rw [level, count_axes]
    norm_num
  · intro n hn
    have bound := (exact_timing_inequality L R 14 3 n hk sign_nonempty).mp hn
    rw [level, count_axes] at bound
    norm_num at bound
    omega

/-- The claim extends the odd-radius floor formula to a natural-threshold
winner cover of a physical rectangle, with two exceptional columns. -/
def claim : Prop :=
  ∀ {d k m r : ℕ} (L R : Fin d → ℕ) (D : ℕ) (e : Fin k ≃ Axis L R)
    (w : Fin k → ℕ) (q : ℕ)
    (M : Finset (Finset (Fin k))) (rows : Fin (m + 1) → ↥M),
    (∀ S, S ∈ M ↔ minimalWinner w q S) →
    (∀ S, winning w q S ↔
      S ∈ (thresholdSigns (marginGap L R ∘ e) (2 * (D : ℤ) - baseCapacity L R)).image posSet) →
    Function.Surjective rows → r % 2 = 1 → (bilateralAxes L R).card ≤ D →
    ∀ (a b : ↥(groups M)), a ≠ b →
      (∀ g, g ≠ a → g ≠ b → (changes (groupMember rows) g).card ≤ 2) →
      ∃ s : ℝ, IsGreatest (realScores M r rows) s ∧
        IsLeast {n | AttainableBy L R (r + 1) D n}
          (⌊(2 * ((r : ℝ) + 1) * D - (k : ℝ) * r + s) / 2⌋.toNat)

/-- A six-axis wall-free rectangle at width four has least tick 48,
where the floored real-score formula gives 49. -/
theorem refutes_two_exception_odd_floor : ¬ claim := by
  intro law
  have distinct : asGroup 0 ≠ asGroup 1 := fun h =>
    (by decide : (0 : Fin 6) ≠ 1) (axisGroups.injective h)
  have regular (g : ↥(groups cover)) (ga : g ≠ asGroup 0) (gb : g ≠ asGroup 1) :
      (changes (groupMember order) g).card ≤ 2 := by
    obtain ⟨i, rfl⟩ := axisGroups.surjective g
    have grouped : changes (groupMember order) (asGroup i) = changes axisBit i := by
      unfold changes
      congr 1
      funext j
      rw [bit_eq, bit_eq]
    change (changes (groupMember order) (asGroup i)).card ≤ 2
    rw [grouped, change_counts]
    have na : i ≠ 0 := fun eq => ga (congrArg asGroup eq)
    have nb : i ≠ 1 := fun eq => gb (congrArg asGroup eq)
    fin_cases i <;> first | contradiction | decide +kernel
  obtain ⟨s, hs, tick⟩ := law (r := 3) L R 14 e weights 8 cover order
    threshold_complete (fun _ => winning_pos.symm) complete (by decide) (by rw [count_axes]; decide)
    (asGroup 0) (asGroup 1) distinct regular
  rw [hs.unique exact_real] at tick
  have eq := tick.unique rectangle_least_at_three
  norm_num at eq

namespace RectangleData
export D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionRefutation
  (rows cover order complete axisGroups asGroup axesAt_eq bit_eq axisBit L R e count_axes
    sign_nonempty threshold_complete winning_pos score group_label_score rectangle_least_at_three)
end RectangleData

end D5.S3.Combinatorics.Polycubes.GroupedRounding.OddRadiusTwoExceptionRefutation
